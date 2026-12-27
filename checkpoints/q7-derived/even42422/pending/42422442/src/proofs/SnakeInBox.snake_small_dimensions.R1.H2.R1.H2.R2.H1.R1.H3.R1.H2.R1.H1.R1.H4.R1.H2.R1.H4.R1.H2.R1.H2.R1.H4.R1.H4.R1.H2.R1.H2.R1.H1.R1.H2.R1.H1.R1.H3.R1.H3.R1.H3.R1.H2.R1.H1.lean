import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s42468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 8560181054193896308774) (lf 57349)) (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 9297969755648862617644) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 8707800026287440527368) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11208351879) (lf 3293509) (lf 9076861041537218084932) (lf 11208351879)) (node (lf 26941055131685) (lf 117658348077086) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 140754333794312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 9076842997451894620174) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95668115988618) (lf 3441021) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 138004547862560) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 8707908120375079010326) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 900803493190197272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 7527136356769936703512) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1130531063778312272) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815033) (lf 140753863868448) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597573) (lf 3227941) (lf 1044942872669356080) (lf 1597573)) (node (lf 8412526040113757855906) (lf 109964249645128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 900815588220796974) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 7305649320498383061004) (lf 1876069) (lf 1876069))) (node (node (lf 92919001325701) (lf 3244369) (lf 9076843033735778336848) (lf 92919001325701)) (node (lf 103915460010125) (lf 95669054717996) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028805) (lf 1130485979371716622) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 738671705970737172) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243022086067363844) (lf 13087522846) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 103916265447573) (lf 138553498501216) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 140754334023716) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 1098968476816801824) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2214797333) (lf 900806791725080606) (lf 2214797333) (lf 2214797333)) (node (lf 106115288703145) (lf 9298239960631389061144) (lf 106115288703145) (lf 106115288703145)) (node (lf 1549291054145536024) (lf 1130537662861443182) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 141304224719085) (lf 1044925280483147812) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 140753461166128) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 117660831105102) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 9298167919530025418806) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 891790796242812942) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3162467) (lf 1153056760375722092) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 11677581358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 81367081902100) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 828744798566613014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 900812294651969560) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353741) (lf 138004279394352) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880275) (lf 17180262432) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165338624136) (lf 783720904101576748) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564861) (lf 94569274916908) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 6789077433839769534472) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569216) (lf 8560172045895129923620) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1105927) (lf 3391803) (lf 8707908139066776682552) (lf 1105927)) (node (lf 1044936279962468516) (lf 109961363914776) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15369609413) (lf 1130481580922486792) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 1153012773601722382) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3309935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446957) (lf 112162400469046) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928820162629) (lf 1130512368188047382) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1153011674626949142) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 16107462768) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 7895990173451506008088) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443285653) (lf 140754334187576) (lf 16443285653) (lf 16443285653)) (node (lf 974935) (lf 1044949469739221024) (lf 974935) (lf 974935))) (node (node (lf 104464276177038) (lf 900815593925050414) (lf 104464276177038) (lf 104464276177038)) (node (lf 8389107765) (lf 900825489865244736) (lf 8389107765) (lf 8389107765)) (node (lf 6510223393) (lf 936823494652854280) (lf 6510223393) (lf 6510223393)) (node (lf 3383707) (lf 9076734923155465437220) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 3162391) (lf 9076861025044543668262) (lf 548869)) (node (lf 1351717) (lf 1135007172595253302) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 900814488709169196) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 8781713103371979554824) (lf 1876163) (lf 1876163))) (node (node (lf 13356032135) (lf 3227975) (lf 8781587036667273412678) (lf 13356032135)) (node (lf 26941055082509) (lf 11544100908) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 1130494775330652172) (lf 4899528773) (lf 4899528773)) (node (lf 128108474212521) (lf 9076870019049658892302) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 117661435084876) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062963875027697804) (lf 17181925408) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856913489) (lf 1153052356557783062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619768341) (lf 963853888912908312) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543159) (lf 900803493592891416) (lf 4362543159) (lf 4362543159)) (node (lf 1108003719927611542) (lf 1130538760359821392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958521) (lf 7231871364596804927524) (lf 958521) (lf 958521)))) (node (node (node (lf 1597575) (lf 3162407) (lf 1062958370958917680) (lf 1597575)) (node (lf 1368103) (lf 1080973872671359048) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779502624) (lf 8265105211006091182126) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7047258149) (lf 8707691942095406694412) (lf 7047258149) (lf 7047258149))) (node (node (lf 756688309476966532) (lf 3359067) (lf 1153051260938453072) (lf 756688309476966532)) (node (lf 1062952877763674276) (lf 109962706092076) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436416009) (lf 137998239137806) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478797) (lf 828743699055116308) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147925139) (lf 13087637548) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 6715326495137909162008) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750412361) (lf 1130512369261789222) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363537) (lf 936839987327189024) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31338296188937) (lf 86866653634590) (lf 31338296188937) (lf 31338296188937)) (node (lf 7084382990303170461848) (lf 6420241643651337650206) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778267) (lf 140754334679156) (lf 778267) (lf 778267)) (node (lf 1153060609606910140) (lf 1107975676205858852) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 7674728341350577111096) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 9298059838636526469184) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 140747018076174) (lf 15369543845) (lf 15369543845))) (node (node (lf 909820592747806859) (lf 3211625) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015105872015) (lf 138550143057966) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 1130512368053829652) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 140747554947094) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447000599) (lf 13690830883) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 1080956279747117080) (lf 34638307581975) (lf 34638307581975)) (node (lf 131956429430988) (lf 135247849455643) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007157) (lf 891820483057057824) (lf 2007157) (lf 2007157))) (node (node (lf 1212556) (lf 900814488306475052) (lf 1212556) (lf 1212556)) (node (lf 1564851) (lf 819750800967778350) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 74770012176392) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 1153029267752779812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1153056756886061112) (lf 4764803079)) (node (lf 1044936279962452104) (lf 123155503644696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 47834058006599) (lf 1130493675550572552) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 140747018207246) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863536651) (lf 3457393) (lf 43433863536651) (lf 43433863536651)) (node (lf 1369155863667154990) (lf 131953610063926) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 100344827939109294114947140) (lf 1130534358420930582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 936831191234248726) (lf 7584210991) (lf 7584210991))) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418983) (lf 7084360455804573614104) (lf 135801968418983) (lf 135801968418983)) (node (lf 16376168596) (lf 1130533261996294212) (lf 16376168596) (lf 16376168596)) (node (lf 135805995245751) (lf 1107999865461932064) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581552427150) (lf 1080959579020197934) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581245) (lf 1080973873006903368) (lf 1581245) (lf 1581245)) (node (lf 15101313232) (lf 9076626821371245559816) (lf 15101313232) (lf 15101313232)) (node (lf 3260681) (lf 9076843009546522525732) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3440927) (lf 891813885987192880) (lf 286731)) (node (lf 10773348927598900822020) (lf 963875879145463872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 810743595673223214) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1153056753664835592) (lf 1892547) (lf 1892547))) (node (node (lf 9740205143286557491204) (lf 3375437) (lf 1153049061244076102) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 12886278208) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 1130512367516958732) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855486620552901755048) (lf 6789077440436839301140) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 14362001486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523106831) (lf 1130511269615927332) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695729) (lf 90163174998048) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 18143619768329) (lf 1134990677303123992) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639449) (lf 8265060162915189489688) (lf 3825639449) (lf 3825639449)) (node (lf 794711) (lf 1130537662458789992) (lf 794711) (lf 794711)) (node (lf 2056435) (lf 8707610890496253411364) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1071971067906097200) (lf 1335443)) (node (lf 10847144912192639614982) (lf 112163272900684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197728441) (lf 7527172400960118521908) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 9076861010750892507148) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812294652502150) (lf 3539291) (lf 9003074085033454960744) (lf 900812294652502150)) (node (lf 1062952877763625100) (lf 123156845821996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147973) (lf 1130517865209397262) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 7674737328758622568468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147957909) (lf 12080930868) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 711652309242986520) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461298487368) (lf 1130534359494672422) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419314385) (lf 101158828245024) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84122774184073) (lf 1134993975838007326) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 7527172388865490616350) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827019) (lf 8707502788712033533960) (lf 1827019) (lf 1827019)) (node (lf 210014640521278) (lf 7674674287159932289060) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 8560181064089500958776) (lf 11074084997)) (node (lf 101716168335497) (lf 1135039058432458864) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940561512800755778) (lf 1008916274136858696) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274567) (lf 7231862345302922264590) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 3178861) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 112162266251316) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302231115) (lf 1130537656821645332) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 7231862349700968775702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84022336846697872777953286) (lf 639043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104703966975552176150) (lf 7527046284777389129752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 1130512370469748792) (lf 1990867) (lf 1990867)) (node (lf 16443662517) (lf 1107993268392067104) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 1008900885470511148) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 1080959579355742254) (lf 2056371) (lf 2056371)) (node (lf 778319) (lf 1107960283042938888) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 8781541981979301953572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 8781541999571487998020) (lf 2617434119)) (node (lf 11745468587) (lf 94568603549726) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 1130511267736879112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9076626824669780443150) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593105863866925062) (lf 3375481) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 92487031301390908245950482) (lf 12885540928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114897932) (lf 137999715434528) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 8560117995003019984918) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 878288798956634136) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 7084369463003828371480) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 140754334285892) (lf 7986667543) (lf 7986667543)) (node (lf 135805928128694) (lf 140753058463776) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 53330676293657) (lf 900818886352986164) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091061) (lf 123156577386574) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 1153056755543883812) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3244321) (lf 1107986671322202160) (lf 1106053)) (node (lf 125905692598437) (lf 1135012667535679552) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 936825693675978764) (lf 1925283) (lf 1925283))) (node (node (lf 1188989885655097348) (lf 3359055) (lf 1153052359779008582) (lf 1188989885655097348)) (node (lf 90673421238057828838834188) (lf 14362673238) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259986953) (lf 1130534357749841932) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 936830091722489876) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 123159664394326) (lf 134702591025331) (lf 134702591025331)) (node (lf 100948774286038799349235726) (lf 1130533259848810532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488510795824) (lf 936838887815544864) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910025) (lf 783715955963707422) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974313) (lf 1134990677303214104) (lf 101717107974313) (lf 101717107974313)) (node (lf 712729) (lf 1130537662727225452) (lf 712729) (lf 712729)) (node (lf 1711436585663037500) (lf 828752495148138532) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 872488965) (lf 3457325) (lf 1071986461069115440) (lf 872488965)) (node (lf 127005338443943) (lf 1080976073842098252) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922748) (lf 7527136373262611120182) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 9076473702282449567758) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3473761) (lf 1153056760107286632) (lf 2885804043)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 1130538755930636302) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824868412175078228012) (lf 9076861015148939018260) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147925125) (lf 12214362166) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 783718704340123672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078771784) (lf 138001057775664) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986913395) (lf 129749620228128) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122707067016) (lf 100066833752118) (lf 84122707067016) (lf 84122707067016)) (node (lf 499755) (lf 783720904437121068) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 6789068426640514777096) (lf 2056395) (lf 2056395)) (node (lf 141304224686273) (lf 9076626836764408348708) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 8707800052675719594040) (lf 13221601413)) (node (lf 128105521160357) (lf 95667712540696) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940561512599404548) (lf 8265105227498765598796) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 8707601871202370748430) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 3162479) (lf 11610988677) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 131953475846196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 1130494776001740822) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 8707601875600417259542) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669491) (lf 7084333434206809341976) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 1130534360702631992) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 1062958370958917664) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86441664369572614550798350) (lf 810743601377476654) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362575925) (lf 1008905283852566580) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 7674584199774221926408) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 8560226089090658467876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 8781587035567761784900) (lf 10134560903)) (node (lf 15772016811) (lf 105563719991326) (lf 15772016811) (lf 15772016811)) (node (lf 127007083520135) (lf 1130533257969762312) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584161895) (lf 8781541969884674048014) (lf 7584161895) (lf 7584161895))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 138551351017536) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 138001863180320) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 7674737329858134196246) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145159) (lf 774708756306296856) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 7896026202248525037592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 1130534361642156102) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 140753326932000) (lf 7986913385) (lf 7986913385))) (node (node (lf 1297089473536073752) (lf 1080962874132160564) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1564735) (lf 7379481350381815316524) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 8560181037701221892104) (lf 827427) (lf 827427)) (node (lf 3293453) (lf 1153022670817132582) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3326223) (lf 1153030367398641702) (lf 90117)) (node (lf 1368227) (lf 963877534855512118) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 7379517379178834346028) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1153035862943596552) (lf 1892581) (lf 1892581))) (node (node (lf 13355835527) (lf 3342661) (lf 1153051260133146692) (lf 13355835527)) (node (lf 26941055131661) (lf 123155906297886) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035945575395639430) (lf 1130484879725854732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 1153049057485979662) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95668115988614) (lf 3473789) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339638579237) (lf 131954818023496) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 138004682096672) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 1153049058022850582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551489900678) (lf 900827138058944536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 864774696573861912) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 1130533262801600592) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974905) (lf 140753998102560) (lf 974905) (lf 974905)))) (node (node (node (lf 1138823) (lf 3260709) (lf 140750642249776) (lf 1138823)) (node (lf 8412490009117514285188) (lf 963880282359513160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953509409) (lf 8855337970971087274030) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315726437) (lf 7674584201973245181964) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370117) (lf 3342673) (lf 1153049061915164752) (lf 110511187370117)) (node (lf 130304812884133) (lf 98967589650476) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899512329) (lf 137998239006734) (lf 4899512329) (lf 4899512329)) (node (lf 15772246187) (lf 7305649324896429572116) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876947) (lf 1376419) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523156041) (lf 137999849750566) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107217) (lf 1107975676205760544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 900827138461597726) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 783718704742776862) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 1130538762373087342) (lf 778333) (lf 778333)) (node (lf 141304224653501) (lf 1062939679261065252) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 1108019656671526960) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 131954482479182) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 7527172407557188288576) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 936826793187606542) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3195235) (lf 9076897093423981297774) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 117659421818926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249747652) (lf 137998641790996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 891795194289324054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17044108140563) (lf 13423108168) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508503) (lf 92369177919512) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 138004547862576) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 936849882931986464) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 963864889532268588) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 8707538817509052563464) (lf 1826911) (lf 1826911)) (node (lf 141304157438144) (lf 8707745998485074772004) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1153049060304551992) (lf 1006706695)) (node (lf 1044928033423917192) (lf 112160387203096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758931077) (lf 1130484879457419272) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 828740400520232974) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430828) (lf 12214452278) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535388872717) (lf 1130517865746268182) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211051) (lf 9076545764274534137878) (lf 7584211051) (lf 7584211051))) (node (node (lf 100615985504407) (lf 16107044931) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 8264925054926368129048) (lf 135802102669479) (lf 135802102669479)) (node (lf 16376283332) (lf 1130512371275055172) (lf 16376283332) (lf 16376283332)) (node (lf 974903) (lf 1062963868517138464) (lf 974903) (lf 974903))) (node (node (lf 122056462221454) (lf 900827139535339566) (lf 122056462221454) (lf 122056462221454)) (node (lf 8389107757) (lf 1008911880922333248) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600452128) (lf 7231952413996934955016) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 1153035864822644772) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3277079) (lf 1153052357631524902) (lf 90119)) (node (lf 10773132750418740527108) (lf 900827140743299136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516143) (lf 7896107278036934131756) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 9003074032256896827400) (lf 1876131) (lf 1876131))) (node (node (lf 7305658333200028598407) (lf 3260743) (lf 9076734941847163109446) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 11678318638) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 137998104920076) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 1153052356020912142) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864357) (lf 123158993305676) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062962225558880396) (lf 1130494776941264932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 1153055655092715542) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 7896107267041817853976) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553853078) (lf 140754334384208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 860217) (lf 7305658340891777351716) (lf 860217) (lf 860217)))) (node (node (node (lf 1204363) (lf 3211559) (lf 140750776483888) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1080973869248479299) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806208975238511067168) (lf 8855401021365870575662) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852630117) (lf 8560181039900245147660) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803497552822404) (lf 3391835) (lf 9076870055333542608976) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 112161729380396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729796874249) (lf 1130504671069667342) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564993069) (lf 140747420860436) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1220755) (lf 11678277678) (lf 1220755) (lf 1220755)) (node (lf 134702859460773) (lf 7084261376612771282968) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843434569) (lf 1130517866820010022) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347177) (lf 1071947978161569824) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214797321) (lf 1008895937332641822) (lf 2214797321) (lf 2214797321)) (node (lf 864792845495992488) (lf 7379472335485979164702) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 140754334695542) (lf 680011) (lf 680011)) (node (lf 1139548161054703804) (lf 140748494602276) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630814725) (lf 3326257) (lf 8560172056890246201400) (lf 4630814725)) (node (lf 101716168335525) (lf 1080981565829988419) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 918844280381472840) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 6125057700878335901710) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 100067638165556) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044949476249747592) (lf 1130531059751780372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091597) (lf 6125057705276382412822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832446984211) (lf 13691543628) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 6420241640352802766872) (lf 65424633159703) (lf 65424633159703)) (node (lf 131956429430984) (lf 138005219033136) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389566517) (lf 936856480001851424) (lf 8389566517) (lf 8389566517))) (node (node (lf 1540244) (lf 918828892922937388) (lf 1540244) (lf 1540244)) (node (lf 1564843) (lf 900815594260594734) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 828737101985218568) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 7674737355146901635140) (lf 1543626759)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848834) (lf 1130494775062216712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 8560117990604973473806) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794823) (lf 3482023) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369155863667154988) (lf 138550679928886) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 100344237589254090412032012) (lf 1130537656955863062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856700463) (lf 1107967979624464406) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782161559) (lf 16913031292) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418967) (lf 7379508360984463310872) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 140751447654432) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 35736342749209) (lf 1080971124630487086) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980123837) (lf 963882481718313036) (lf 16980123837) (lf 16980123837)) (node (lf 17181712606) (lf 1153022668803866632) (lf 17181712606) (lf 17181712606)) (node (lf 3293449) (lf 9076861023945032040484) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3473695) (lf 936849882931986480) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1008913531800387648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 7084369475098456277038) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 6051207673089068548108) (lf 1892515) (lf 1892515))) (node (node (lf 1188989884648439812) (lf 3391821) (lf 8781713137456840015942) (lf 1188989884648439812)) (node (lf 90671650296583557193433100) (lf 13423149128) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 1130517865075179532) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 1153003977911222292) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 15033172046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028331806735) (lf 1130512369127571492) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722499121) (lf 828752495148040224) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31338296188951) (lf 92369916772382) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362543129) (lf 963853888912998424) (lf 4362543129) (lf 4362543129)) (node (lf 6510272537) (lf 1130538761970434152) (lf 6510272537) (lf 6510272537)) (node (lf 2056427) (lf 8781397866791225835556) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3326247) (lf 140751447654448) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 9298059832039456702516) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 6051198666989325418510) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294652502148) (lf 3318163) (lf 9076861061328427384936) (lf 900812294652502148)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 1130531059349127182) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 1153030366190682132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253525) (lf 12080144436) (lf 1253525) (lf 1253525)) (node (lf 9002857885867424759956) (lf 8264852997332330070040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632502292552) (lf 1130537658029604902) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1085498367919587536) (lf 107756703318048) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715094462613) (lf 94569275613228) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845361676440) (lf 900806792127774750) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056415) (lf 5534689829625983565832) (lf 2056415) (lf 2056415)) (node (lf 210014103650366) (lf 8560118002699601379364) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 9076689898154307928120) (lf 13221568645)) (node (lf 128105521160359) (lf 86871619387416) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953832472922519257092) (lf 1080973869248528456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 7305649321597894688782) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988683) (lf 3195245) (lf 11610988683) (lf 11610988683)) (node (lf 1071952929991475342) (lf 12080234548) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7181295691) (lf 1130538756333289492) (lf 7181295691) (lf 7181295691)) (node (lf 139104127393965) (lf 7305649325995941199894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517438318590189256710) (lf 1597518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407757334) (lf 774702704026288152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 1130517868027969592) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 140750642249760) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022421519) (lf 1080958479508570156) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056363) (lf 819754099502661684) (lf 2056363) (lf 2056363)) (node (lf 6375989279) (lf 140746615422984) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 9002902910864219226148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 1153030369411907652) (lf 4764917767)) (node (lf 11611234443) (lf 95668115193886) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768159698950) (lf 1130512367248523272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1153022669206519822) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105864873598986) (lf 3424633) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12282405043) (lf 117660629778496) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 137999849668640) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 9076626829067826954262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488007) (lf 92369177567256) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7379517368183718068248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130517868967493702) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1071986461069115424) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1297071879269629976) (lf 918833290969448500) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1548461) (lf 131952670539854) (lf 1548461) (lf 1548461)) (node (lf 876645) (lf 8707745983091911983112) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 1107976775717486630) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 140749836845104) (lf 1138821)) (node (lf 99517413499013) (lf 918844280247222339) (lf 99517413499013) (lf 99517413499013)) (node (lf 864796144030826654) (lf 8855256906177794457646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990851) (lf 1107962482066194444) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325703) (lf 3457359) (lf 1153056757825585222) (lf 92919001325703)) (node (lf 95119232770189) (lf 15033761888) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416069) (lf 1130537656284774412) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 1062930883167911956) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182836929063844724740) (lf 13087473688) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573477) (lf 131955757547606) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364644900102929465358) (lf 1130534359360454692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 1044925280483049504) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410071) (lf 810737553727979550) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719529) (lf 8855401009271242670104) (lf 106115288719529) (lf 106115288719529)) (node (lf 794697) (lf 1108015258624950299) (lf 794697) (lf 794697)) (node (lf 1711436585662906428) (lf 882795691481890852) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1108015258624950320) (lf 1409359877)) (node (lf 100616656707719) (lf 1135019267223158860) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922744) (lf 900819986267308086) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 738668406630514702) (lf 15638241477) (lf 15638241477))) (node (node (lf 80396297311661228071944203) (lf 3490145) (lf 9076870070726705397868) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 105564793733166) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 140754333843470) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091627) (lf 1153051256911921172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220741) (lf 13087719478) (lf 1220741) (lf 1220741)) (node (lf 1499191) (lf 810740302104395800) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078755400) (lf 138001863180336) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13651122103080490516530) (lf 130849266073632) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 101165338640532) (lf 109962438402120) (lf 101165338640532) (lf 101165338640532)) (node (lf 516147) (lf 810742502201393196) (lf 516147) (lf 516147)) (node (lf 137453853360330) (lf 8707529810309797806088) (lf 137453853360330) (lf 137453853360330)) (node (lf 141304224555201) (lf 1153022670682914852) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3227961) (lf 8781587028970692018232) (lf 11074183301)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758963909) (lf 1080981565829988430) (lf 13758963909) (lf 13758963909)) (node (lf 7986798663) (lf 8781388847497343172622) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472325) (lf 3211631) (lf 13758472325) (lf 13758472325)) (node (lf 35737416622125) (lf 138550545711156) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 137998776008726) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368015970476) (lf 8781388851895389683734) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421443301523) (lf 15033720928) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 7379481339386699038744) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443400389) (lf 1130537659237564472) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 1071965570347876384) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 819750800632234030) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 864791195288076342) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 8707610875103090622472) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 8707800041680603316260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 1153035866970128452) (lf 11208302727)) (node (lf 15771984011) (lf 109961766567966) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 1130534357481406472) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161893) (lf 9076689875064563744782) (lf 7584161893) (lf 7584161893))) (node (node (lf 783713206178758790) (lf 3375485) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 112163608428616) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 138001997414432) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436268718) (lf 1153030366324899862) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 6715326495144419672198) (lf 783715955561054232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 8855256894083166552088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1130537660177088582) (lf 135804116164759) (lf 135804116164759)) (node (lf 974965) (lf 1108016358136594464) (lf 974965) (lf 974965))) (node (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 8855220876281263800364) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 8707754990291166740488) (lf 876647) (lf 876647)) (node (lf 3162383) (lf 7674728331454972461094) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 8781587019075087368230) (lf 155653)) (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 7379562415175108132908) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349))) (node (node (lf 11208417415) (lf 3162439) (lf 8560226107782356140102) (lf 11208417415)) (node (lf 59926403964965) (lf 131951999451166) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 137998104789004) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 8781713106670514438158) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 783713206178758790) (lf 3506557) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062963875027697860) (lf 135247849324571) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856946257) (lf 9076861016248450646038) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551422750854) (lf 918817891968114712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 8855301930079440338968) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 1130534362313244752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 958569) (lf 747687701318516772) (lf 958569) (lf 958569)))) (node (node (node (lf 1204359) (lf 3309861) (lf 936857579513495600) (lf 1204359)) (node (lf 8412526037914533249156) (lf 963880277192015939) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 963865983540903982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 828739301008605196) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 3424599) (lf 8781713142954398154832) (lf 110512261111941)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1130493675953225742) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 7674584206371291693076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 11544059948) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 756691609017630744) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412365) (lf 1130504672680280102) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363561) (lf 140748494503968) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 918823944785068062) (lf 1677893641) (lf 1677893641)) (node (lf 101716973658265) (lf 900812295054622750) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 140754334629998) (lf 761939) (lf 761939)) (node (lf 139104664527037) (lf 1071946878650023972) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 140753863868464) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 138549404860494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 7896107289032050409536) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1071934784021987342) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3342691) (lf 1153056760509939822) (lf 13624270987)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 936859236700815496) (lf 1130504671472320532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091621) (lf 936831191234117654) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 963862689435271192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 138004682096688) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16309182643) (lf 1107986671322202144) (lf 16309182643) (lf 16309182643))) (node (node (lf 12684796045) (lf 819749701120606252) (lf 12684796045) (lf 12684796045)) (node (lf 1548459) (lf 1080958479844114476) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 9076473698983914684424) (lf 6510338127) (lf 6510338127)) (node (lf 141303352131776) (lf 9002893903664964468772) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 9076861034940148318264) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 10201186328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1071934784022118414) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750411) (lf 3375473) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124835161333678124) (lf 117659958689846) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 59928820162573) (lf 1130531059885998102) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211047) (lf 1153012774138593302) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171548823) (lf 16107724912) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 8855220865286147522584) (lf 135802102669463) (lf 135802102669463)) (node (lf 14094467220) (lf 1130517868833275972) (lf 14094467220) (lf 14094467220)) (node (lf 7986667575) (lf 1071971067906097184) (lf 7986667575) (lf 7986667575))) (node (node (lf 122058542669974) (lf 918829992434565166) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953559221) (lf 109962437705800) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 7674674271766769500168) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 9076897053841562697766) (lf 155655)) (node (lf 10773348927599370608674) (lf 918839882200670272) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516127) (lf 8855337969871575646252) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 9076861008551869251592) (lf 1925351) (lf 1925351))) (node (node (lf 1122313) (lf 3293511) (lf 1153035867104346182) (lf 1122313)) (node (lf 33538393350157) (lf 12080971828) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 1130504670935449612) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 675621310113693716) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 131955086458956) (lf 64325255864341) (lf 64325255864341)) (node (lf 1062963875027648652) (lf 137999715532836) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856716849) (lf 1153056754604359702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759301653) (lf 1080947480969371672) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 918817892102406168) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 1130533264412213352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862825528) (lf 7674593222366639472676) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1044949469739221040) (lf 1335435)) (node (lf 10847144912193109418018) (lf 1135017065582231619) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208974138999439392) (lf 7084369478396991160372) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7315693637) (lf 8707754992490189996044) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812293645844612) (lf 3473755) (lf 1153055658985029712) (lf 900812293645844612)) (node (lf 1062952877763674252) (lf 11543363628) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7047028745) (lf 1130511268139532302) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930637) (lf 1153022669609173012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147925139) (lf 11677491246) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 7379409281792660979736) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192783) (lf 1130531060959739942) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 1107976775717404704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825475609) (lf 1080950779504255006) (lf 3825475609) (lf 3825475609)) (node (lf 864792845495992472) (lf 783713201815928862) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12765570287955020955674) (lf 8707493781512778776584) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640652382) (lf 7231952429390097743908) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 1153029269094957112) (lf 9463472261)) (node (lf 92919941079177) (lf 1080981571400237142) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 8855355999663247949896) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 738668407435853838) (lf 7449944167) (lf 7449944167))) (node (node (lf 1206988890263601156) (lf 3309929) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403384938639) (lf 105565196386356) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 1130533258775068692) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091565) (lf 738672805482364950) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650327047) (lf 13690830915) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 7084324427007554584600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 17181925424) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16980549875) (lf 1044942872669356064) (lf 16980549875) (lf 16980549875))) (node (node (lf 1540236) (lf 918841537910636588) (lf 1540236) (lf 1540236)) (node (lf 2056383) (lf 95668786544686) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 936823494652723208) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 8560181070686570725444) (lf 2617368583)) (node (lf 3154485291) (lf 138548666662936) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 137997836484616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 8781478919489890746382) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3391859) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 1130538756467507222) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 140747555078166) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615985488019) (lf 734173610880778264) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 810731501045317656) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667591) (lf 1130537660042870852) (lf 7986667591) (lf 7986667591)) (node (lf 135805928259798) (lf 1071984262045827104) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 53328528793625) (lf 1135002774548742190) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058221) (lf 1135019267558703180) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 7305793433487435923464) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326217) (lf 9076870031144286797860) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 1062950674377408560) (lf 548883)) (node (lf 99517413531813) (lf 1080969471201927232) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 738667307118886924) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9076861042636729712710) (lf 9740205143286557491204)) (node (lf 90673421238059478307651620) (lf 13691584588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 1130531059214909452) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110232232) (lf 738671705165398036) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 16107044942) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028197523471) (lf 1130517866685792292) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129454063665) (lf 882795691481792544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 774708756708950046) (lf 2214797335) (lf 2214797335)) (node (lf 11511056563710617616408) (lf 1008889885857792024) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 712777) (lf 140754334580840) (lf 712777) (lf 712777)) (node (lf 2072701) (lf 9002758795676143108132) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 1062977062656868400) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 1080976071694614604) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 9298167918430513791028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 6051207674188580175886) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3375457) (lf 1153052362060709992) (lf 1138699)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 1130533258372415502) (lf 128107132035271) (lf 128107132035271)) (node (lf 110016824881924623630630956) (lf 8707908119275567382548) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268876933) (lf 13087703092) (lf 10268876933) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 8855148807692109463576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716465226540220488) (lf 1130538757541249062) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1153054011597586640) (lf 108856349163552) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101715094462601) (lf 95668787241006) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 8855337962174994251806) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 666607513789169672) (lf 1728715) (lf 1728715)) (node (lf 1720439936224313406) (lf 8707691955289546227748) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 1153030368606601272) (lf 10000375941)) (node (lf 128104447402121) (lf 11275534360) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 9298122893429356281928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 7674584203072756809742) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758472331) (lf 3244397) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176664260750) (lf 117659824472116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5302214667) (lf 137998775877654) (lf 5302214667) (lf 5302214667)) (node (lf 9298240007368016167116) (lf 7674584207470803320854) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84023517546404981246148614) (lf 14362001443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 8855211858086892765208) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 1130531062167699512) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 936857579513495584) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 34636696838159) (lf 1080971124496269356) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126004373065187498) (lf 864790095776448564) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778271) (lf 6789140484234552836104) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 9076689887159191650340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 8560226106682844512324) (lf 4765048839)) (node (lf 15772000427) (lf 98966650126366) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 1130517864806744072) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 7674737325460087685134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105864873598982) (lf 3449251) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 16844718112) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957436268774) (lf 1153022669743390742) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118208171532423) (lf 92369916723224) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 7527091320773662916632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 1130531063107223622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805122822326) (lf 1099008059235991584) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1297089471455674392) (lf 1008905283517022260) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 16980091053) (lf 1080981569588297814) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 1153029265873731592) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 140748628820006) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 891820483057057840) (lf 1204357)) (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 140746883858444) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3178833) (lf 8707908152260916215888) (lf 110511187370119)) (node (lf 130303739125925) (lf 16107503728) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 1130538755796418572) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1107966880112705556) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243006692703223812) (lf 10940039198) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702322573461) (lf 138552827412566) (lf 134702322573461) (lf 134702322573461)) (node (lf 100949364644900102929432590) (lf 1130537657895387172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312604388730732592) (lf 1062939679260966944) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 18143619751945) (lf 819744752982736926) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 8855446045267516456984) (lf 106115288719513) (lf 106115288719513)) (node (lf 794649) (lf 1130538762238869612) (lf 794649) (lf 794649)) (node (lf 1711436585126035516) (lf 891802890870849572) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 140753326932016) (lf 2483101701)) (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 7896107283534492270646) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 747675606019473422) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3514795) (lf 1153052362329145452) (lf 9597722763)) (node (lf 61026049777679) (lf 109962840309806) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 1130493676355878932) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873101) (lf 1153052356423565332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1482901) (lf 12886237248) (lf 1482901) (lf 1482901)) (node (lf 31339772796951) (lf 819747501359153176) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709085556937) (lf 138001997414448) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 134148203610144) (lf 16577896691) (lf 16577896691))) (node (node (lf 828746454143238280) (lf 11275624526) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 900814494748966956) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 675614713043927048) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 7305793448880598712356) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 9076734934150581715000) (lf 13221666949)) (node (lf 128105521160329) (lf 100065759117336) (lf 128105521160329) (lf 128105521160329)) (node (lf 15369576645) (lf 16844718107) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 9002749776382260445198) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 3244399) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688749) (lf 105565330604086) (lf 62125695688749) (lf 62125695688749)) (node (lf 1053954476615417994) (lf 1130504671606538262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 9002749780780306956310) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 7527055291976643887128) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161584277) (lf 1107986671322202139) (lf 14161584277) (lf 14161584277)) (node (lf 974963) (lf 1107994367903711264) (lf 974963) (lf 974963))) (node (node (lf 105014031999119) (lf 878301994572759086) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389140541) (lf 900819992307105846) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 828737101985349640) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 8781587017975575740452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 112160789856286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 1130537656016338952) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584161865) (lf 8560226076996030562318) (lf 7584161865) (lf 7584161865))) (node (node (lf 86871016292486) (lf 3391869) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308920467) (lf 13422411848) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323589) (lf 138002668584992) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436235950) (lf 9076734915458884042774) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7895918115861830975622) (lf 783709902542848024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 9297978751853001097240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1130538759688732742) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 140753461166112) (lf 7986913337) (lf 7986913337))) (node (node (lf 319523) (lf 1135006070465912884) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 1153030365385375752) (lf 843843) (lf 843843)) (node (lf 3244303) (lf 1153029267886997542) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 8707908129171172032550) (lf 286725)) (node (lf 1466531) (lf 1080963977066709046) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 7527172396562072010796) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1153049057083326472) (lf 1990885) (lf 1990885))) (node (node (lf 13355901063) (lf 3211591) (lf 8707800060372300988486) (lf 13355901063)) (node (lf 33538393350181) (lf 138549069316126) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 1130493675819008012) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388457) (lf 9076861011850404134926) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 13690847308) (lf 64324987412517) (lf 64324987412517)) (node (lf 936861435992506508) (lf 138005219033120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856946225) (lf 1153051257046138902) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1253401) (lf 83568118751256) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 1130537660848177232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852597305) (lf 6789149506826970382372) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1335431) (lf 3326245) (lf 1044943972181000240) (lf 1335431)) (node (lf 8412526040113556504708) (lf 963880284506996808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568160) (lf 1080959575597367342) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 891789696731316236) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3277145) (lf 9076861048134287851600) (lf 110512261243017)) (node (lf 846771849111306380) (lf 105564659515436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047094345) (lf 1130494775464869902) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 8560027921910960783380) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 11543273516) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025301) (lf 6346391613663047041048) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843434573) (lf 1130511269750145062) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 91262686642208) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 89620801503262) (lf 3825410069) (lf 3825410069)) (node (lf 106115288604825) (lf 92369580572702) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 1130538762775740532) (lf 761931) (lf 761931)) (node (lf 1153060609606975676) (lf 1098968476816900132) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483200005) (lf 3260721) (lf 7305793459875714990136) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1008923975214694486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 8855337980866691924032) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1107963581577822222) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3178857) (lf 1153056760912593012) (lf 13624500363)) (node (lf 131403384971431) (lf 131953073193006) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 1130511268542185492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823949) (lf 1107967979624333334) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258023) (lf 1008898685709058072) (lf 65424633258023) (lf 65424633258023)) (node (lf 131955422757064) (lf 138005084799024) (lf 131955422757064) (lf 131955422757064)) (node (lf 9224480056519836713138) (lf 140749836845088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12617678988) (lf 900814494413422636) (lf 12617678988) (lf 12617678988)) (node (lf 2056381) (lf 1135001675372658732) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 1153003977105915912) (lf 794719) (lf 794719)) (node (lf 1157563658807279808) (lf 9076680879959936892964) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 9076897063737167347768) (lf 2617319431)) (node (lf 1044936279962468488) (lf 117657945423896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1630279) (lf 137997836353544) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1107963581577953294) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794827) (lf 3408241) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369155862660497452) (lf 123157516910646) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 59928551661581) (lf 1130533258909286422) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 828744798566744086) (lf 7584211023) (lf 7584211023))) (node (node (lf 100615582834823) (lf 16912769148) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 6715425574329711493144) (lf 100617327796375) (lf 100617327796375)) (node (lf 16376283284) (lf 1130531062973005892) (lf 16376283284) (lf 16376283284)) (node (lf 7986667575) (lf 1098992666072973344) (lf 7986667575) (lf 7986667575))) (node (node (lf 122058542669966) (lf 1008901984982138926) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953559213) (lf 963880282695057480) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 8560117987306438590472) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227913) (lf 8781695104366632828964) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 882806686598234160) (lf 155659)) (node (lf 10773348923200854310916) (lf 105564055650368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 9298059827641410191404) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1153051256106614792) (lf 1990887) (lf 1990887))) (node (node (lf 1188963496369373188) (lf 3342663) (lf 8707908146763358076998) (lf 1188963496369373188)) (node (lf 59926672416781) (lf 12215189558) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416071) (lf 1130511268005314572) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 6051207677487115059220) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 138552156323916) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806791) (lf 1130504672546062372) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 747687700647411744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910037) (lf 1134996726496591896) (lf 1677910037) (lf 1677910037)) (node (lf 4362543157) (lf 7896125281440327368728) (lf 4362543157) (lf 4362543157)) (node (lf 6510272585) (lf 1130534363923857512) (lf 6510272585) (lf 6510272585)) (node (lf 2072827) (lf 8560036937906308562980) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1062963868517138480) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1135017070347386952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744825) (lf 7379562419573154644020) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 1153030365653811212) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 3490139) (lf 8781713156148537688168) (lf 7379454317793297612932)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 1130512367651176462) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 1153029266679037972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876933) (lf 13087653934) (lf 10268876933) (lf 10268876933)) (node (lf 6936804533563976614036) (lf 7526983234382605828120) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 1130533259983028262) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 140748628738080) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410057) (lf 1134996726899245086) (lf 3825410057) (lf 3825410057)) (node (lf 833265998702641304) (lf 819741998834958366) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827027) (lf 7305550239107557474312) (lf 1827027) (lf 1827027)) (node (lf 210014640652350) (lf 7305739405685070168100) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 7674737348549831868472) (lf 10000343173)) (node (lf 128104447402149) (lf 1135024762163740739) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 963880277192065096) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 6789140487533087719438) (lf 7986815079) (lf 7986815079))) (node (node (lf 1207006482449645572) (lf 3342697) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 855780147877691534) (lf 109963242962996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663051) (lf 1130534358286712852) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 6789140491931134230550) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 13691805772) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 7379472332187444281368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761491) (lf 1130511270958104632) (lf 1761491) (lf 1761491)) (node (lf 139104664576181) (lf 1071964470836232224) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12617678988) (lf 94563235029036) (lf 12617678988) (lf 12617678988)) (node (lf 1466539) (lf 963865989043896366) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1062924286098145288) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 8707755005684329529380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 8707755023276515573828) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 11275583518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 1130504670667014152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 9002839848374808018958) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879698046982) (lf 3252619) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 112163071557696) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 140754333909014) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 7305739397988488773654) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118208171532435) (lf 711652308504789016) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322647) (lf 8855247886883911794712) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839052823) (lf 1130538759554515012) (lf 5839052823) (lf 5839052823)) (node (lf 135805928259766) (lf 1108013059601661984) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 53330676293663) (lf 819754099167117364) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548469) (lf 117659019165774) (lf 1548469) (lf 1548469)) (node (lf 17181712592) (lf 7674728314962298044424) (lf 17181712592) (lf 17181712592)) (node (lf 3457291) (lf 9076897052742051069988) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 1098979471933243440) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 1135012670153392192) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 819750794927980590) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 76969035431948) (lf 1925315) (lf 1925315))) (node (node (lf 1188989885655097350) (lf 3490125) (lf 1153051260267364422) (lf 1188989885655097350)) (node (lf 90673421238059478307651596) (lf 1376334) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528713) (lf 1130533258238197772) (lf 4899528713) (lf 4899528713)) (node (lf 1080992018976014504) (lf 828743699054985236) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 945853788350218387) (lf 10939990040) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973740181) (lf 16912449614) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929465414) (lf 1130531060825522212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992464) (lf 891802890870751264) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759301641) (lf 774706001822973982) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 1080947480969461784) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839069209) (lf 1130534364192292972) (lf 5839069209) (lf 5839069209)) (node (lf 1711436585663037532) (lf 9076545771971115532324) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1071984262045827120) (lf 1089541)) (node (lf 96218610196615) (lf 1080976068271767619) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 7379562420672666271798) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 7305586271203111387150) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3408225) (lf 1153055660595642472) (lf 1006739467)) (node (lf 61026184060967) (lf 98967723868206) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 1130534357884059662) (lf 114912455614601) (lf 114912455614601)) (node (lf 110016382146554406048989228) (lf 1153049057888632852) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147957909) (lf 12215148598) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 9297870665461944008728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078771788) (lf 140754334040102) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1990771) (lf 114354578391072) (lf 1990771) (lf 1990771))) (node (node (lf 101715094446217) (lf 98967322124340) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 1080950779504345118) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 666607514862911496) (lf 2056403) (lf 2056403)) (node (lf 141304224686305) (lf 8781478931584518651940) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 8560226100085774745656) (lf 11074117765)) (node (lf 101716168319113) (lf 94568200896536) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940559313576148996) (lf 9298167929425630068808) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 8560027918612425900046) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3309933) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 123157382692916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772262603) (lf 1130493676490096662) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167084) (lf 8560027923010472411158) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517546408279848181766) (lf 14362001475) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 6715398552731947221016) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 1130533261190987832) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 1044943972181000224) (lf 16980549813) (lf 16980549813))) (node (node (lf 86441664369572614550798358) (lf 1135001675037114412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 900818892795478068) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 7305649318299359805448) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 1153030367264423972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 8707800059272789360708) (lf 9597689991)) (node (lf 11745452171) (lf 100066161770526) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 1130531058946473992) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 8560181040999756775438) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 131954281152576) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 138001057775648) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317913796782) (lf 1153029266813255702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 92369177829400) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 819738700300075032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1130533262130511942) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 1108015258624950304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10625756967207516225560) (lf 1080962877555081268) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 2072765) (lf 7084333445201925619756) (lf 2072765) (lf 2072765)) (node (lf 827459) (lf 7674737322161552801800) (lf 827459) (lf 827459)) (node (lf 3260685) (lf 9076626837863919976486) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 936856480001851440) (lf 1335429)) (node (lf 6641602578041397330052) (lf 109962102161480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356228145) (lf 7527172397661583638574) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 6789140486433576091660) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111943) (lf 3211601) (lf 8781695128555888640080) (lf 110512261111943)) (node (lf 130303739125901) (lf 16912810108) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 140754333827084) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 140747420729364) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836929063844724740) (lf 10603749406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 131956428636256) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644899552838074382) (lf 1130538757407031332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107241) (lf 1071946878649925664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31338296188949) (lf 864780749256523806) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107875993) (lf 9298167903037351002136) (lf 101717107875993) (lf 101717107875993)) (node (lf 598041) (lf 140754334613612) (lf 598041) (lf 598041)) (node (lf 14020088509751603462204) (lf 936838887815643172) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 1108016358136594480) (lf 4630585349)) (node (lf 127005875364007) (lf 117653516173379) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 8855337975369133785142) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 78068547059726) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3539297) (lf 9076897092324469669996) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 112161863598126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 1130494775867523092) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 738672804677025814) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147925125) (lf 12885450816) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 864783497632940056) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 138002668585008) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662515) (lf 135247849455648) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165338640520) (lf 138549740724348) (lf 101165338640520) (lf 101165338640520)) (node (lf 11584834534455200006170) (lf 918828893258481708) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389402717) (lf 6051207670890045292552) (lf 8389402717) (lf 8389402717)) (node (lf 141304157569248) (lf 7674728330355460833316) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 1153035866164822072) (lf 13221798021)) (node (lf 828755251310133384) (lf 105563317338136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490495621) (lf 1130480481410842632) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 9076536752677232869390) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758734477) (lf 3285391) (lf 13758734477) (lf 13758734477)) (node (lf 62126769446959) (lf 109963377180726) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 1130511268676403222) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 9076536757075279380502) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505339063) (lf 783709903281045528) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443400341) (lf 1130538758749208632) (lf 16443400341) (lf 16443400341)) (node (lf 974951) (lf 140750776483872) (lf 974951) (lf 974951))) (node (node (lf 122606218043535) (lf 864786796906020910) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074925) (lf 963870387090407478) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 891787497708060680) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 9002947946860493013028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 1153049061109858372) (lf 10134610055)) (node (lf 1417261) (lf 10603839518) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 1130538755527983112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040712) (lf 9003056021156922195982) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95667109314694) (lf 3416479) (lf 95667109314694) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 117661166649416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 138004279394336) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1153035863883120662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900690) (lf 864774695835664408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515577) (lf 7379562404179991855128) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 140754334302278) (lf 122609976533143) (lf 122609976533143)) (node (lf 974953) (lf 1108019656671526944) (lf 974953) (lf 974953))) (node (node (lf 352291) (lf 900819985864613942) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 7379508371979579588652) (lf 4362592287) (lf 4362592287)) (node (lf 843811) (lf 8560226073697495678984) (lf 843811) (lf 843811)) (node (lf 3260687) (lf 7674737338654227218470) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p42468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc3d086d70f821efc1f391c70bd20a7c2d9810322ae43cc8a5875906320f528e5c43f0c4e127422a51c98fea20828e3c7c107ce040c8ab90f3229609c43ac8325054d471613880c301f5470e3ab87a6a38313442de84eaa20b105c88251bf88b6141a8dec1c3080a05140eb51bb8386102407681d8a3731d4c3a6861ea36f0f8c359879c8f53178c21484f1917622f443944ed89da169c278443d8f1e1e9c3d4873d0c7e187a21dc20100a2191c1928257044902ce21e83c1087502c6059801901611f3e00b87cf0f9946d635084dca367030427b80e0a36315ec2dd51ab810e46aa8d7c5e30f6646b687188b4a35711242c0866f090546a631e824f0d21469e101836104a6091a8d2c629041d468e2ad85baa343030c16280faa33f19bc39e83650ee5467617d83d4a143428482b877f20b942863c5878321413a0608681809ce34674740878b1ce146763c1877f1cd5217646f885ca337111c100805f00690cae2a785ba86370c6c19583d4a33312c48c3519784e20a9a8cac8f91009236647b88d8a32732dc2dd51918c92017c2324881916622028c7c8f9103d463639e8772a3170e0459d5189896a461e3329182904f043c1ea47d58faa209a453c8df114d461606280fc88fb112423e5183889211fa8bec66b0ce60b428b7c44922f920368b7880ca3031b8416a48138fb6204a884c02b02f5226e884889aa2ff1a6c37a517d8ce611fa8bdc671048d45e61018248a2ef044c0bd5175821a05ea8b9c53d0bd145c61f9842aa2df242c45a516d827604ac01a4135824e04d401a516b8c2a1d628b4c27105a9459e33791158892120a886c7cb0bc5441e22489098ce6120a476c2030ce6092246ac3e908711fd647787f491a30fac21c48999216226243fc11f10fe201e46f8806918323bc46a48a58f1e1ea241ec8f910f51f8633982468fbb2354477887c8fb71f6c44d47d791fe20da3e5c8fd116d1cee3ec88a48e370fa40e646b9910222cc412467b87ce44f22d5c87b11f22322161c5410a7a179429087dd221a2c0c16187bb0b562af420586e915fa2c142e887b312121f8447287190d5e441a2d5cabd05ba441a161c7c105862bb428ec2df15790b0e26f82c315f9134e1fb81cc85870b0c071911515790b0e161840108163072161c6e70ba21ecc48487e111ca1c6438d867b0cf224443ed889b107a24343eb88ed0f2a147428d85ab09a62af422082c3058207f403a83bd04da1ae446887cb1052230411886010ec61e1439d51658e960f843cd516387ca1a5a8afc3e90865443629e87dd221a1eec8af51618d361b5a8a7d14f0e31457e1f4843306fe2a4c870839b15fa2c145678adf0ba2072c3a583e1080e1d8c17781190f620c4c484890b109d457613882d0a2b7198c34651598c061dba34bc13d03951a5634a86030d2d455e30786150de9455630186050de9454e2e890f4a2a319a43b7514f9212242c47248e98fb623a28a6d0e311f5452e1f38432a2930e9c21951438746437a886c7dd0a8214f42f287c122922bb458191430f1e449c86a83f7039a072c8a0913f09ee03542dd8111006a44b457e8aa914f6174437383db080207ac3d98a61121204c43f0910d159d45262a0853d15da2c0c8a190d515fa2aa41ed90daa28f0df48a2c3cf05b1450e86a911aa283036c0e6513f840a081c1ea513ba276109a89ec271055944ee86b87b2a1b71b9c86d511ba2362c0a89cc3c505a144de03f80fca26b0fec8875133a22e1092898c21507da0a9a897c3dd07b6303a896c0f903cd44ae08a81e4a25321b4428c8ff10a1449e225844d0b75250e4a3894300694496043847ea2470f741ff82e122431abc88c511f85e6447613883ed07a9446e1708aa8a2330e3c3a584250f32445e47e886ca22b079c8884b6b87260e3c5b5511387de04c40e5511195fa03b453d510f85de0d3a882c16303c9440631c868c969f207440ac8f710511f762a0853d0a42440457e8b0307f20f0437385d10f66242448987e10fba21ac40a91050822106420a8aed14f62b7c0e181d7071205141da842705c22d3a882cafd16060fe455e910515da104c53d80ed21d1441616f86e70ba21ecc48487e110d623941da878b0e351bf63d886fba1ae0ed2081c6fb0c1a1bf2080c1010046040a880c5410a7a17942909101220944361c7886b084921d648a84250fbf1f7c43a510b8dd21d8c3d747ad8dce17443b187aca21323ac4884b4f87b22d3a882c3f916062bb457e910514f6105c20c8adf157a0e243b186eb05be17443da89090fc221ac21283db220f43545545105878207ac2158a60a207026c0b381bea2030fe41e68413081e10445818afd14f62b7c55e85d30dce070c07687b31222244c3ed87dd1136205428d81db099e053c2dd854f15fd43fe3d990fd8582244487dc8eb107943e637490f78baa1eca87ac6e70f652d3e86a81cb169e04c45ff50f388221f0241dc90b107543c60868034a1df153c2b348fd91fe23f2876c86b21d7242c40650e98ba6070c373840d0f660764873c91321cb22f440a50e392162422870c3a121bf0f9421950dd87da0aa286dc4010ba21ecc86cc42921af2424485886aa1ab037c869c3f30399434629685c50bc510b61fb842b8266072a1dac42d076a10aa867c1c30b920ffc0eb50cd814e0702865c4d70a0943261c383fb0855) (q (ReplayFast.packedGroup 6 0x4ba631b866725bb094c34792d98e563f8a910c77306e23b52009cfd92442004c7c6806708aa1f9447c887b230e469e25880151f7d1aae7ee858b856e3e7a00ac43f0029115633284491a2a025c0498199006e00fc94a8ed51f7e12c431d84650902153c27d857f0b75005601f845680273f6c33282030b163ec48d382531daa091c122806503320cec1b182b3012e3f843f287eb0fc615c447c88b311ee230c43d88491012055400a8013000a094c332877b1fbe3f8c31c92850d1e12c47cf87010e4a3efc1738fdd08aa1aac32a92d88b173f6c10192dd0fc23e7c0d78665011a460c25886891f7e00fc04c87e50fd623e4459884910f610fc2c552e784f20f52972c665089212043b984b10e7a3efc96f8fdea5c73efc970c4b108fd4806900887aa5bf00fc95052dd867606bc3c18fe106e23b5403280970fca1f8c47c88f710f6202433291150ad6055400280150cca460c22b84b11f7d4b6e0fe865d069608c296cc75d0c0148869108fd8a5af15ac3b652d58e7a1db2969c2e90e021a3a968c1fd0cbe08c2967c667234d162e967866704063e7c12482b305d20b8c38086b10d1a162c22a8fbea59f108c78c52bda57211c2905c1fd032e0cfc9058096a4433f2c0348fdb258a3ec49108f8d0406199c12991a7048e3b541b181991fc2025c8fa92baa4433f2c03484410cbe4aa49108f9f258a3ec41b286630cbe07f403492a7012e1fac95e88b3106208bc966c2b725973f74964c7251fc54b1e15a822ea58b01a422081af0f061e2404b8fe31fc23f7c3f687eb0cc618e439e88691166223c41892c31f1a4b141b88ed50ade11c432b8fdd0e4a1a3c11a8102a58b11043b991510ad63f7432b8470a58711040fe865f046211c419d856b0ee5488676a856f0332488423852bd8cbe07f422087e50fda1fac47c88691166230c447883108e208bc2b582b325794aa67e580691fc24aec44288f70fc64aa2960c65f03fa11048a887710c2a15ac37b847105664afe44692b5045d4af63b986150e6e1be430086991fb94aee220865b0ada11c295cc56b0ee14ade41e8886a56b22cc41852b38cd2454430a86f6a56307f432f84970882395478c81ab012e1fb43f588691166223c418846f08e208bc28a856d05663f747f092af8cd21ddc30a86fe8013476c4634007810a3e340438fcb0cbe01fc72a80030002001c00482b5250208bc0e8883310d2223c238856b0ada05fc956c3651fc14aae24292a9812e4a9e0d58f18a54b0adc11752a38db6137c22952a1887e18c422b529f847208d426284cb0b1712142588fcb1bb206bc03480970fda21a44478dd900d2110494f84710cb6162a94fc56d0b173f843b7873d0f123f7a2c4c5890b5e162a94ec08922dd4a6e2a78586a5234a2c9488154a533064478c529786964a0a94ac03d0072388a949c44108e2054c948d26d11154a3e0cc928d8ade2e2a945c65b0ae611c21bdc8b30fd50de61bc83c906f54a260269240a50f01ac0e98152a50b18e4349528383fa49d2940c1fd056a08bc077927f905a49f647787fca4f7007400c817aa4f300640be527783fa08bc9048094a4eb194c0388230a4e7112423d527182aa49be417926d91be202a19cc08308fd0cd619c83c3066949ae0e185c7081a1ec487381d6a4d3175c2f447e181121f82933c1650bb6161a932c1330acd498e25d863b0d1930061ee83d907b630020c1c1af034a3a5a0bfc183004a05fa36fc20100ae087a36dc6df0c0a1b6a41cc8eb107149863e085eea4bf1924113525d86e20d94130525b822e00d292cc55d0b75495e34d86f6a4ab1cf43ac52538e7a19143ac52518782493e2ec81e6a49b489c912524b86be0d641ea5249882e10641244e7f882a0dca735ce7f1cd539be086817c9cd739ac3c28e6e9cff1e2c3c48e7ea47f21a44674837a47e20da107c1fb00860a4410752478e7a4542922c0bd01fd490e05e80faa48302f40705031821a40be05e80348eeb1e3c3e147718ee2183c3ba502da05e40c4381902ca47f23fc486512ba25616ea91ec12b039548ee1018671049148e6208916890ef0fcc1544867922a0efc43b8866a46f0d3c487885991ea216291ac5590256159a919c561039548c630186f6a45f04ac8cd522d8ede1db41b88584a4570d942c2522988221bda913c5d90bd1489605e80fca44708141398034a44347d404b51f980d247e290fc6610de948761a08230a4370ad455d5219882210ca90bc0270c3d485632f846f888211ba909c7850f16419a908c66b0de9483e220807508e14836101866d0c3d482e1189209902a1f8a8f2c49323c9481e128866d00f609128f3c66d23cd48161598102a407024c40fc81f240323e43f2484591de21128ffc67f045e47f640a88c6a3e723dc42051e5a3ca47cc04951fba3b622728fcc44108de47de04991f5910a47ce47b87e2a3e3009401580fca3df1de46c451ed8956124463951eb84e20b3a8f4c51115f933466ad830919a1479e39086f48e83187c3c887410b75479622081fd10522214118876508e1478e330868e91e70ff421247d98fb223ca8f0c3dd0f31477e21f845488d7110423551dd903a476e47b8884a3b307ec10751d780f202aa8eac19d032206a474851d383a629ba8e8c2cf0df1473e5338a5d029e294a8e6c3e10f31471e330868ca1e7127458143198e42) (ReplayFast.packedGroup 6 0x4aec9994321862e3e340308ed51bb23f2c32f84410ade11c444288f70fc6061c04b43179bb20924013808501024bf40428ed50102395412482530cce3f2c03080270ade066468a93110f9a000c75286ab075e0ec412183170642104415983d5058e3f7428a932510111aae19d83630d563f82988c4411a2a02443f68869111e4a2c4048fe11fba0d8c1d783b104860f9420882c707aa0c5c17b8ea50ee615ac3e652fd84a6199c7e592fd1daa376472a818704a6199c78c93470676090c159931126614d1e76a8e551e32074c3558fe106c6090c53b92c5883207823e6c03b02121f3404842499f964b1403d8f8d0cbe3ec403c8ed50882018412453298ade4ca2962cfcb1bb24b147d853458c6e1a6c38f86d89013195c28a846e8f9b1f8c47b88090fda21a444787e511f21f34220847102a611b42ff80e7002d4ca62209328a687104c0f0534183a64cfe21181f2a653197c994933d867e4b4299dc04f0155201639e876e8027004c6ec8fd9100a4ce62248665097211fa997c2030fc14c060d880aea523013c0544fe380ea4c02402c0131bb23f647f1825d100a061c054804f1d4a068478c47fd8ffa2222402cfd9002637647f1825d1f964cbc25f8fbf100a06d4054801d009e4a4453392ad8a9e1592948c56b0ada4ab40c048059fb2004c6ec825d1f96110476a80730ade4a4432f8471110e23e44029339015200dc027933b1d494ce62b7844100e611c444388f9100a06dc752810900920472948cfcb1daa15bc0398fd90026376412e84411f1a4ce41018667048e06dc19d83631d4a3f840849290a677042408e53399f963b542b78fd90026376412e8f8d0406199c12383630b122d1299bc5db0826079a99ac66323194cce3b88fe0a66301bc220856f03a611c49498889001e1ff647787fd01dd4cbe12e80ad265b013c02681c8a65723e4402811c9fc73f8c7d881ad1e314ca695a8470a64f39bc0c08417249d4c960789323a4fa2222990c6390cc61a3a971c66325c54c6e1e782cea6271a3c30f82790de20b527f1cfe31f954b5e02680ac9fc73ec49898f8d03fa01d432f931b1daa4b5c78c87830f123f847f18fdf0cc618e434787010e4a3e7c7ee8423056e4c7e11782e923e747cc41452d79f1a197c03a81fd1f623e7c98f86850f061e247f08fdf0e7a4b5c968822f06760adc8a88fdca5af1cf432f8075088220cc434888f25ad4c7e7d88a610f061e247f08fdf0cc61cf43b7816b0ed94c761e282cea6373e3432f80751f621104124c33f04924b4298cc56f08e14c5e34986070ed94c562078373078610ca989c20304aa199c12393131daa0dc497153138cce09541018245056601cc78c856f0f123f7c31c868f1f3e108c220870105d2212c434888f08e24c4632b92caa61f199c12a92f3897e4bca986c0490212115c0aa8879261723dc40445f98bf217c4984c33f04614b0e223805925854c1e19083b2a60b0c9c1d9530386420c5c1ea5301a5764ad490ec1fd24394bfe34c86b6a5fb1a3c34a863b09894bc60848154a5af4b5c23852ef80aa43c296ec2b301fd4b66220834b25164b4495ad2b511194b0e2818464a55718ec97845778aee16ea954c65f08820cec1b292d11daa0926419856f10d2223c23840139fb209240094455a3ea025a1b6c069257509262fc85f12586092422a836d1fc24b0c124866525ba1e0c7d852a38e7e0f523d2c7a10f810db62f892c3049217e41b684559f1a019c22a436d8492199410192ef258606bc04b92d90fca23e443d82030c424b0c12486650892345434684b11f7e00fc3188fdf0e7a187c34f87a50ede0da61b4836d07a91e9631085f70f4a1d641f692a284934bf412492a8a44345fc7ee42499f964b0c31082491f1a48847df844700d218847cf92ff012600dc94a85032556119297fc5f90be21fac4598831045e0acc15b8fdd25c31c7c92b522180d200fc318809324423f7a124c20325de080c7e58069011a0922961cfdb0c5a3efc22392c30cca4b82961cfcb25864bf633192a8a58701a47ed862b1fbe4b0c3f68869111e4aec7f092218e7a4882961d2a7012d48862fb85f10fda1fac43488b3111e20c423892c30ad615bc9108f8c8d57066432d86aaa5f723e44618600a5f3080c12352f78cca12c4979c63b0d254a7e44686ef11662382355c069088215bc2388885111623dc46f87e310161aaa8d3c0bf00691aae048800502a9004e7ec8013253e19948d38fe125e63ec496e8f8d03fa019c32e845588aa1fac4598831045e1aac15986651f3e0adc92b8fdca5bb18dc96e52f583fa019c90ec65d24394bce8d392e38f063f8204cc69b0db1025e04b80010131469e3328449234e3e3403384550fca23e443d801525c54bc6258868ca34f199410191a725df3ec412992e586c6091a8d3c1af234e000403280991daa1f942c0837111f221ec97251a788aa1f9447c887b0cca18dc7f1872b234e1a32355c71f0d554bb62b5856f1daa4bae0d98e80a5d31c7c960c6610df14a7e7ec92c1002509260d780970fda21a444792e9048e092494f92d90d194ba695d8fe10cce110431b83711daa15bc23886571fba1c7c34d91e3046a1be2960cfcb00d24b147d892e91f1a07f432f92eb25a208bc19d92a90cc63f8c39592c10d554bae0348441106620a443488f7111e1f8c2388599012d))) (q (ReplayFast.packedGroup 6 0x3b547c6807125520cec1a58fe10cde2422937c07103fa001c9379274a6c3128422b535f8cde460a958c0712552120c03e9183000a19bc958535d8092115a9adc07d26af19ac8c1516f80fa45ba983c69b0da94b0e241800525863ec494192b0a5871e2c00252078c824b0a88fc415223d091e128807b0406481c33682c70596091a218c431260d4c2613f80cca5533f2c2418005092a1e2c3bf87851f623f847ef92830e7a3e349549308a50701ec1289282a6ab074c592535390d220ca998c33b0ad60602123c24726330d541ea5309800a45447ee8f9f257b07f43288441056e08bc4198869111e4af27edc6690ed9233e4678fdaa3ff07f415b870b23fd4bb68fe867ea35f171c8d752e5803603fa8bdc20306e245ea95fc20324920782953c0090cfd3f6e7ed867ea507080c97252478f421d62910c301023d115e21f862708ad3a9622093189bb3022488348e3887e115a118c1fd046120a60fe865326111fae1b287708fc307f440482bd257d120e7cf8dd909064d6447187e11daa00142b588291f96160495847e1800a15ac4148fcb0fc23e349aa84ad0332025c002865303fa1fac4598831250608bc94b833b056e3f847ee8785248e3f7a471d3591bb2120c002867711c6098a5add2b10009238e00292b10ad620a47e588e30ce624260028785100a3f7a471d2ed000920a600284ad088219440348471254e2d6a241c0051bb212b4910935912124d544718ed5010e39547c68483105223dc3f193491d4a4bac1b292b09cab080c9a948e3a6aa001425681990fc23e3424188e31051120e0028653089239549ab84828fc3001410187e125db0d8c958c77f1fc124269108449000a19dc1318089121148860028dd9095a19dc7e584cb0ca201a49ac93311f1a098c0fe8be70ade15b476a8fe106ca4ac4752803b034a02543f687eb10d222cc4678831045e0adc7ee866924414ac600284ad17ce15b47f0856f1daa0d949988f8d00d24bb403f92b0a66301a40028651095a4d6c752803b034a02545ad87ed257621a47f088cf26614d6e00284ad26b64a3c76a808506c23a029adc069000a194422084ad030e06cc5ad93191da94d66002878b1f614d5e339866b1f1a3f74952c1fd25493956002808901063e349a88e54a6ab019c9aa82031f194d5603380651f1a3b549a9c3610fc14d4632987cca69f03042dd534d810644529a5c6270c9a1c2c33f53498076024a9a3c03f01254cce47b882925054b9633892e4a66319c41b192219fb6463433f86251fbd3f6e00287010e221c2c9108fdaa52b1cf491fc6710ed9449634e85ba9fb3233445987eb0125388e3f6923f0cfd345691f87ec96b7001424c845491c723dc3f180968b171c4433f447fa4020252003c109031e0552002cfd90b1619942248007090a001423f8dd890f706dc5ad40059fb2162c3328449000e1214002912489f348240474005800a21ec0338fd90b1619942248007090a34541a58fe1094606647df863b0d561c047cf88e30032020c2328e55056a13e493985778afa15da27cc4fb09f2388c94a8fdb011e0a3c98fc7eb05ce22cc42453119066180443488c4a5c7199423dc485230500167cf8fd90b1619942248007090a11ec7f08005224b449476a400590f607f4033865d046220bc46f880b105223dc3f1857103320554002808e88f7001c2428fd90b16199443d806703fa236c76a88e30106395415a822b105220bc47b88df0fc6202c23d48db8892021c2c0848088f7001c43d80671fb2162c3328449090a0664047800502aa15ac23d487b9fb2162c3328449000e121443d8f8c91871a64377860111b623e446152cb8cca3c66224847f80fa11fa471c58b000e12148c38fd891bb112443dc08908fd162e2c580611f9611047ec92e31bb201e403d80771daa3e3472a81fd0cbe237433086631fba3f8415e85150ae60d2c43d48dd9f3e4b8c6ec8f191fb2001c7e5825d090a1a4c31b8fdb0d2a162c03b8e5500f63e3403c8ed500c24b2c15a865f03fa110428a92fd11ba238c4778869111220b440184730466053c07a52fd8a2a1a6438386eea5c73f2c24b800691a723e4469487b84664ad4239458b9f96001c2428fd91e32125c244887b1bb23efc7c6825d00a64bcc0fe80750cbe02bc3308663030e06d40db8fdd1fc23b54752856d02120d2c0aa880b11be20bc2c582328ff723dc3fd52cd91de2372964c28f0c5a139c97f52c7a3e60b9a955c02b020949c61a5857324e24b4278ccfcb1f623f649718007090a3f642448fbf0c761a3443d8f8d0cbe01d47d88f9f1e32108c38092cd253307f498f4b5b809e02ba442c00f02a121ee0038fd9092e12246ec930f1f7d217e485885f077d004e2a98116800f3f6400980070106395403e8dd9010e3b540448f8d00c23e7c0cc80970fca1fac47c88b310f620c43e685f10cb200547ee8fbf25921aae33292aa864307f415a8097241208aa003c0131f96001c03d8f8d00ee39547cf82b50cbe01e476a8f19062f06549984249965a4b145ad40079fb2004c1248dd9062e3e347e5865f06421aac7cf807f1caa01843e6882911ee1f8c00380928f9b07f496346ab9bb23b5494c83171daa3f2c7c6865f088201842b78471110a23dc3f180971bb10c860c38fcb1bb20924030832102d2059c0d98ea5007602443f68869111e) (q (ReplayFast.packedGroup 6 0x141a9d0c1d327424e9c53d53b18b6217a29d7c5110ade313a709ce131d7e3b5c7698ed10bc214442718045239614cc9d6c86510f93f06940807d245a3f029d5c56f15fd4ea623286450acd436e17090daa74f17640f153a58ade3afa9d1c78b1f5d4e8658091e9273f178478b4fd18a2614447e8539d80fa11f295ed2bd1f721dfc7d9539b891e394a9ccc07d24594bce33092f2a72f001453f852b0a52144c2888a8515063f4439285eea72b123c7d75393891e3b4a9c8c4d901914e3e68985baa28f10548a3538d879e0df29c5ced703a63c6a9c4cecf03a63c4a9bdc4e323bd4cb68ef85f108dd1fde99687f6a5b302dc27191cb10fa1fd406745ab8b564dc28fed1fd26e13f06253849b1f811fde03c80050fee11f496c937b015e06d47278faf1e261784247851118a217bc9868fb710124df634a888926e71c049b9537b84aa09747cc8f871c9e3ebc32f806d056a1444117936324fe20b4243927d10ca3eb4078863b016e119470f84df0a063ed4789871326f64a6296cc079000a1fdc23e92d926fa02aa9c3c0c109f645ea9c2d3710c4e01249c1c8c9270320f447152759f9a394c7c58f9d24ea194c9a88815118e19fc9b886231f7a481c7e7537f9f9a394c7c58f9d24ea194c03682b51f3e49fc0f79298a6fb06d472791e91f5d4dee0f78536a6f30cec9754f9f9f3e395c7298e4b0e2a49c69b691909f3f49c429c889d102a476c7cf8fcd23223e3a7cfd3511f163e7c9bbc65108dd4d460369350a6eb194c1175271a4ea1c547c7865f24fe49c49b4537390ca14e29b8c6270cfd4dbe328871508de4db68fd8538a6d7129c72b527f80da0ad4117927f01e94da68c8933da56a46d23fbc0050fee4cf29b3d27f04554cf699e807908fa38ec9938f170a222f949b2c25526c9472e27191caa6cb38ec78b8f0f1e2201bc9b1c65f056a4d769479190a6b3190423252bd8f064af27f2c7150e263f9299ec78b1e354ca620a8374a64f123c78b47f780f21fdc056530d8e4a1a5297ed2b11ca6144c7e852bd8f163fa23fbc07908fa00143fb8255257a1fdc12a92d980f211f49248004a553485432f91c7856a4a3a423d155238d1fde3fb837f04c2001403c847d15fa2bfc95488470a2239342f0856d08462c0472f8aed259e4b468ab8fda908f19841bf8f9d084617845768b01259e211a3fbc00500f211f43fb52cf8f7a02ca964c10d264d211e8aa868c8fef0dfc13080790156061c0d892810c76119426f848f1f3a3e2c7298ea308460ad42f087f71c42481c7e7871305d2211c40d81f88fef02dc02080cf03f2206c3fb52c387de073295ed2bd15fa14443c58e56a57b1e2c7e652a9a5524ac6288850f1cb54aa67298fd10a262bf2949c0f124fe08ba947c88f26a608ba945c66d04894a0624d848f1f7949de02488e2a4eb3e7438a8fcca4e3074492fc33b02fd005e4038016a493129c2478fcc890319cc240522d8cca1202072c0e50f9d47fe0c7930ca3cb19748f251c380ea4af28e0c6712459469603b9182a26b01cc949512d80da4a027c6c06724ed242e32991fe8b17188c2c547e18cae1f8247fc65725f923e603a927091ef125c94748f580ea4ca218cc69b063123be2238f8c91d7018c9a848df8e0e4b22462c0670f9917e603885f8917b01d496c48bb88824a2a459c075267922c60fd91a4915f1e3c8e148ad8a4a47020ecc1c303b108360fd820c842707ec109420b83f6082a108c1fb0421114621f845088a710fc2294459887e1162455c3812269076e0e181da83af070c0eb423383fa08ca115c1fd045511c62208470845f07f4117422d83fa08b2454c419225911b6220846c88e7110423948a189424d72426c8bd1099225e45e88ba90d322f444b484b90d2212a401c86910051fb643487ec911b22cc4464801916620023fcc8b30ff102ee47580ba912b23ac44a485391ea214a41ac8ff10691f4e47f87d2912723fc44948619216218242ac90b10a9206e46f881a90cb23bc450481991de2062178c8f905e11fce47c87f28f9323dc3e44601918a18022d6c8b10b59218e45685ac90c322a42d6484d915e16b241ac8ab0b590efe43183be8fdf21941df47d390c20efa178c84d05e109be41a826e81771fbc05d40178fa6005a3e8c7d1002d1f263e48016a42b197c03a91bb8a2211ba404c06f101146d603a92d086db125c1b6433988920ce28d4c20324914686100925e841f18bc107519180ea48528bdc44b2369452e2e991baa19f10448a54fe18cce46a27efc08123411d1e3c8874684fb081413e424584060912121c2030485137622584dc9fbb07bc86742278402089a112c20104490886100822084470804111424184060902352c7930d491e9e3c787a68903112424042ff840e0bfa10fc201043d1eae3c787aa88cb111c2324fcb810a45ea46dc66f11b53efe04292ce91db02244764fb1888e46427cfc06f00ea392a7c6c4ff08c93b561e783cb06e900160028fcb255201d49618f8c96b70b3408149098a9e160a241c15b00690ac61288e54800b0ac4002878b0efe1e147d88fe11fbe16048cf42b189064d62155c2ab078a0ac2419c1190375120e241883325062d6a405c80b11be1ffa467c4b3230520ce76a8f8d00e24aa4002865303fa120c958848509663efc31389091f3e47fc93a8fdd106619ac43488ce9213) (ReplayFast.packedGroup 6 0x38842718e6f25924bac1ae836503ce3f542d885070ec2316276ecedd1dbd228e03e88a2a3f747ec7c75317a7463f327f6c0050492113c261807d11461fac54b48a38a26228c88a877f0cde19ac7f653158ade06545c952a9800a49262888a96a48f164458851fb8f163e1a8e1cf1b0f163c4a8cfc249000a12cc7e68f171da61dfc3c281d31faa3f4c2b08b7f1fa24f02299d19123f614ca8c6d2c917293f1e0cd8a669f8b219429d4f9f800a3c5c76981d327253b7676d8b7f1db920a603888289cbb104421b4bef9dae4e2c5f78f1a97e319ac88a4bef832a17849934593a5922fc45a1859317dd1fae1248485000a1fac25c868b0d0a097472e8e4b1f0e3e147c587890f0614447ca8f9716fe3e4c3868b149cbb00145b98e4f1ca61e243c18e5d1cbe1cf45bf877325624f725b9c0050fc23f0c7d787890f063f4c9cb92d88fc33e747cc8fe30f121f8496c47eb8492027c0538485000a09847cf8e571f1e3e8415a8fc31f9a12cc45187eb16e619747f487711cae01b419d938b24912dce7c78fc31f9a228c9c5927e8fd72dcc32e87eb1fd12dce93f81d116e605f27e1c06d25513e7e12480a7090a3e7c7e18e4b1c9a01c47e28e53117a397c72980050f0a15bc2618e5d0ac22dfc71992b1031e2e4a7e2c485096639443bf87850c4e397c72e890b16fe396a7e1c005049209847cf80a7090a01ac7e18fc51f0a3e2c38a85110ca211bc44488650a7215bc2ce8a669f8b09240538485000a1dfc3c284c325b21f849a88831111a48547e9856116fe3a8c7e8818f14c93f0e24284b31f861dfc3c28f971f2a19bc96a4fc38ca61dfc3c2928d1f824d4440a88c726e219fc7e38fc51f921884311866f231a1cf47e18399248d3f063298f9b1f523e9c9b8866f231a231c19d93329f3f09841248485000a467c7cf8e351c963934729877f0f0a397c72e836516fe470c72d4f9f800a0924130919f014e12149d78fc11f0a3e2c2888f9f24bb16742c88a669f83029c24280050ca61dfc3c2925d02fe074496c87e124fe14447e047e180da3e747d387e116fe3e9296cc06d1faa4aa47d4525d867649747ea851126d1467e04f8485096649d47508e350efe1e1472f919f1cb949d6765877f0f0a3e5c8cf8f94a3fb4d4438a91fc9d43194c036877f0f0a49d4313928d0cfe2324463883d102a22849a882311d424de4766528d8e121c547d28fa916fe3e9a93aced11f8e467c7e251cb83360d0c2b88b789fcf2dfc72e4fc18ee23f52709d1ab25792e9619d8e8096e7043408a8564965b144c88a866b1f25228e28991150cd63f9a3fbc33b030109263fb8fc1114609245968e35016201ec2408e5304a2393c71d819325192cb61248fc127aa092403d848111463f043fb800516e62cb4057803700a6013493a8fcd1f7a4b647104b2d800a1fdc7e088a304922dcc03d848104a24dac596412d825a045a596cf9d165a3eba5c5c04523952e267e98b7f8e7a3f6a596cf1703a6064c2118b2d26862dfa5b9c07b09022dcc0578053009a384a5b9c251279109264518fc10fee00145d293990492394c5c492b116e638d471d9315032a2e2a98ac6610ae64c5c72f4b7384ba392c71a8e4f067e393471d819308462dcc98a8b7e971309243fb8e3511463f0471d8195171109269b280051f821fdc4518ba504924df49b5c00524eb144493a8b88a6cb3f0400287f711462e94124939926d62e943fb8fc1000a228c5f28249a7320974124851127424f0c12e8f8726ca064c5c453c380de4d8c9e18f98849309749cc8f8b1f3a3ebc15a8ed31e2e074c0c98248a4eb313c0a4814718764f145d94ba591463f043fb92751c6a2e9493a8e4b27b209829efc231256a11c29ecc7f711463f049ce93d91ca54f6e0a48470a7b338d445e8e5f14c22bfc9ec814706be078453d4ba5a7b64f145d25275a73a228c3fb9274a79714d433f84df279549d600293af15fa14447e68f8b1e2e49d47ce865303a6388405b912ca75f3b4c28893aea7bb0cec9b44ba596822f9c0a38ba4a7b72d045f3814917b94f6657f814915bd4f5e12a80aea7ab095405853d387820df29dec053272b18ec232536b9fa24c347eb536783262d0a993cb25274e2d1a924d36701e914de3898536914700149b58fc1264e00149ce924910070974058453781ea14dc40188a2a7274e7c0ca8b95274e2cc2993c0050fee3f049ce939527264c9c0e99393264e064c52981e1277a104c2118a5ea7a3078420b8419048147a61f481ca9f834e748f48e530fee38d42b78fc115fd4f3e31d86391da23b749e6c04925414df62888ebf1d9617849be9214a74301bc9d08ecaa797188423253c99d9e1e2c76b53c78ada3b7a8f4d39d1f821fdc8f453af9d9601b476993a1a6c63b328f4c00523d24e849d78f16a3d347a476953c5882e07829e1c33f26d14e969d28f16a5e72b7c0a78afe9f8300149798fc0a78329fc0f093bf8782072a9cdc7250d194bce00292f326d74e6c03e922d26d54ef62478f9ca77730940a78c16a773095403d80aca72f198c96a52f3800a4e7497981b7272a04dc00287f727264c9c0e99249272e07849d3841708261dc49db85290a222b9c1a18fd4a76f2b4c1c78af0a5e74e743fb8005264e06ec924939303a609749db92f31fa14ede53f81e1276b0f0421552b7a56e11c29d9c5650b6a)))) (q (q (ReplayFast.packedGroup 6 0x94472b878b1c9d1a7e0fb869f1c6a092405388a31ca615bc54c480b873a10ca34fc1f70492029c11981b51f96393c3c18e5e853f0f5414f869f16fd1fae02284e30a6a227c44e883d23b64cb229bc06f10120ae499244318ade3f1a07ac2790c3d03ce07a800b01e507de119807b049212140028b3308ce144403781f704a24a0c29b8cf11e46196c237888911164b3493687eb0cce3efc12292f9274a3afc3bd82b30676001c7908f251d2a18e40db84310d1e091c788872b1e3e23fc78e4537846607dc9418251166601bc002851100f6092424285370cce3efc12282b31036202c444846d0ade4f1a405c07b04a2199c12282b31f7e49f443280f50bc22d1c29c4537800a08cc0fb9283166601bc2888249090a17845238fe90ada2c420fbcb33000a1444233823300f6080c0fb8f130a6e0954333824525f21e243c184151e423c8c31c873d1f964c4c9d28a408a6f3c4c78d87810f0e3c8c94a8f2083ef0014599823300f609242428b8903ee199c25f824525f20acc19d8c290eb63f2c5d286e1266601bc28885e110163e647d68fb52712138429b480b80de1e240d68edd03a615bc596880b02ad2e9615980050a2217845f78ba50c6e22249b9868e98530924242823316662e240fb84bf0cce00140378c292666178462c8fb91f323eb47da92bb09c21c4c7e2888898b31e243c18fef1fe218e4392868e985309241198b33171207dc03d866725f2091420a800500de144416a83c5086612142f08c291f723e647db92bb0e1a4db2614c7831f52108c5784bef8a2217845d2888924fa219459685391db61c1476c4ba580de2024236856f1db507de5c48b33046601ec12480050a22121495e85e10ce23f2c12282b3174a3ecc7d0842303ed2e96328878b062e3b3a5c4c249014e08cc599806f000a1444242925d1712291e9b78a46903701bc7d48ecd165a4c8c45d47ff85721bba0fbced72716064c59681f710361ffa5cac2b915812e2612a8251014e3c6c7d981ad14c92dfe05f827c966708cc59988a31f9a09545bf87890f063f4c9cb8fd496ff3ebc7df92a8966708cc33b88a3262e1dfc9418fd4965b01ac92347eb8fd63c6a523c78b0efe3e649418fa8914708cc03d91068fd7470c3bf92831e45164e20984388467001412484850fd608cc7258e4d0b26394c4518e3b0bc249c49588a471cae12fc72893331cb213845ca4a478efe1e147f348a38e2a1c4c3868e571cb24ccc72d45939c9a121425c807d0966395c72886530e2a4dc446488c7107a20544508e33222a19bc3358e5f1cb64a5c15b8e35045a06c45d242338b2601bc00285110fd6092424282331f0a3c3c4518f8f097e3e242f08a470a72227c44e883d23b611bc40485f11f264ccc22884e11f21291e00287130e1a3e449998f9291473c3c0378511090a194438a846f111221943f0c5e10a7108ce002859300de14443f087eb0492121432f92151112223c93e9353114612fc59682b501ea291c599806f242a223c9a9865f056a08cc19d8511111249f452380f501e2000c4328887107a4a845a385390bc22e2475f4b478e261c345a38b7f2666074c78e4b8986963b7a5bfd3331db12d1e78f81d31db52cce78a81d31da12cb690a888f26a62224432927d0a223c447cd85e10a6614e427087011f462cb498a8ecc965b197c0378a4705660af47d2866124ad228e12484850b2600147e188a2948f384c07a48a39f423c4412484850b26001490a888910ca144423385e1098614cc29c84df0e021c3c3848fa31f4a3eac320869b0daa1e843c28fa68b27092424280050b263e147878f8b0bc212e403e8b2d1f1e1c5429c889d0ff647ec3bf878524ea3e5c7ca806b03a62dfc07a82b91f25164e3f087eb049200142c984b9273e3c5c7ce82b511463b4c7cf819503a63f4459993330bde4e9c7e787250e262cd2451c2490fd61f842c984b911463e7415a8f17000a4e7c25f8079171216640d08ea3009e31649648e6f021a291c5248c2908322d1a5c4cfbd000a4e7c2428b891fa24ccc7e784e10e262e56316853b113e20f42284b89800a4e7c8c68005273e2e542f48b738b5e1592599cb33258a2d8a5a3d1a7059d228e7ce8f17000a4e7c7d781ad08462d1c5a18b3f0bde1ef47e8915523c5164e00287e10fd609242428b730b26467c261807d11462fbc329877f0f0a3a849468fc126a249fc40a81d3118e4dc478a459396e600143f08249090a164c78b8fcd26fe1dfc3c28fd117124b622c9c079000a1f843f58249090a12cc4518141000a3a842c94e1383a2497c11945939e36164c75381a116852dce00287e10fd6470c2f093171146384c5b993891d9e06549934b738f164d9c76b47e1849200143f08b7309723e2c2888b110ade15b47658f97036a3e1c3c493971f292dce00287eb24921f841248f8b09663fb47c447e184921fac24287e1036a06dc5b984b92552001490a888910ca221c41e85111d1d4aa60028ed3273e4aa478b53338cc218dc38f868ea553474c9d38a9a96e71fac95487e1036a001412487eb233e130c4518a968fc309243f584850fc212e45b947e180da1214002933308ce14449b187e0a667001454b88a3262d491e0e980f49fcf3f9c72f4e8f800a491c29c8701162215bc9e38e8f0cc64f3c347528782124a1a76fcf23266a3c8262cc0051f7a) (q (ReplayFast.packedGroup 6 0x5c718804d023e1ff4804807b277202b434f90b28ffb15bc035804d20760ad432f87fd2166471c47f4b939eee4a1c75c48ff8ade11c4752848910ef429c840863b11dd1ff632f8495251e11c208fcf050ade3a1c035903b090a047c859865108e2223c9a987fd0f9a40223fecf051d0e047c859807b0d3e4f44419469f84a22dfa08fcf051d0e130472790a6823b005c718804d1e0a01dc08e80ad015212140c3811f201201c434f90950ade197c238888f26a622cc83281b71d72042489a81d124860acc117469f890a01dc25984b9096e42048598ba5214d047e03b80171c62013408e80a9017a080c08f9095089219cc9978035048a105417c8377036e004a08fc077023a092485d80171c6201340568485017a3c146ce846700e615bc32b84710b12221c446883d119a047c85984bf1716199c8408feb048a18d402591df058a137c43b80e0823f42ec03b903b0cee1c2c5fa93710e663a8c840411d802e38c4782811d023e402412882551cb1047e242811f1fd61a7c84a84b3097242048598b930ca630a234fc071017a01dc2b7865f08e2223c9a9869e823b3c1400b8e31023e3fac03b804d20760474832825104ba402485980710c521ff484a8589092a4eaa3fec7fd1216397a3fec7fd094e420485388ef0c060ce208ec077009a02ac0c380bd1e0a1e2c3c490b3217e430412a8639201201c419f811d105e20c4936888d028642ec32c88ff0d1a1cc48538ea523064252752c56f091e11c247fc6110c26199401a9095020e15bc0aa41438cc24e6a08ed2dd0455005e78280171d0e050c47f811d023f095c12d8e58823b23fc03b80cb20763fac155804305122aa43fe908100a602ac0c3811f20ca09740db90b31d7222c40848823100e047208fc187023e15843c490be823f3fac75c81090612082c4118807023d393631a91d90d72238a47fc077019640ec056805300a242047f582ab05122aa43fec49b094212248538e4d2165050e06581430ffa425425984b72102429c28684e315291ff6782814308ce15bc2c48a988287005c74380a7090a01dc782903b028640243fe906504ae09747f590b300860a243148653116220748c788ff1192425433f84b70e2a429a3fec37f03360cfc1bc8a5c8287032c765903a802f032c782903b016e005c242814303a23a943fe8ea7014e3afc8048ecb84a209348328feb0556066c1448a569d7f40ec896865f0ca6425425c90b29d4f013c75380a88ffb01ac81d807d00f64254804856f0cbe0ad43fe84709d4f038c81d809d036e3ddc9e881e120ca108c80484190826486a752c0e3019607841e081c68287005c7828143014e20ca5c5c6670c7a252697c8245044a447c1114833a3a63dda0a1c017016e3c140358143212a16242b78a670f9306547bb44318c9208920a1c0cb096612e425b90812166429c286843f008a138c5c5894914fa298c43c81430f91005e81d80cb1e0a005c21888330b1201f40558051009e3fac1558eb90512063c52b48339e0a1f442cf859514cd1f4657f8a61028e29ea218c28308622bfc2c7c59914c110c60588f05273a425424a843121660a3612e90648507176c94d4017a076038c0658f05002e3ae402781b71eee419421181d30b1e29ec53c828307ce10cc1e582ac850740ec7828f7703a6108c53c88331fd6038c6cd87d1051a0a0c7529143043e468412d9081094242ca752c3f90822103c5398a7705720cf443387ae8b1f07840f193a70826176c5768af50b1e2bca419c0e30196082414482ab0fa32a9c9a18a70802f061c81d80b71e0a01ac0658109008220cc00b8feb055607ec1448927019a1fd43e840179e0a042412b8051015a01f484a8589023a11042b78955002d3a8e02984bd01593a8632482229d2b074c7bb4e8f80f206d40544b89896612dc5c44e5fa6ae42ea72dc78720c939665bf90b29caf01f425c80ac9ca701f499c4e51a20e4022727c14108ce14442b7858916212fbe5f78eb89c9b462484a4e4b89be151a71dc053097e02b271ac78b216538ce1bf8379067e2f7a709c787217d31661f781ca9853012c314867f119220f48c791df23b2137c13f928897df1e2c0db9064972712dc5c990a6974b194c5d280a917de2e4c9b84bef9192231c41e881511423ae40db81b120ca20a47824ba5809a38c41198b938e2a40ea5c4d0a721023a1c5a2903a96ff1e2c8324b478096238a5a2c65323f92cce3c290be860b1f943f1918f102a08448ec822f04620f7c182826d08061f4c42b834e948f019c9a447f7902a222c8da802b0fed23fe32f807503fa110440a91db111646d423880b502961f22451c65f00ea0adc287935c913b0124229488b8cbe01d440dc8150d3f4b74117465b8d9e1cca2d5c651092211bc44491db10ca231c9e5446b859a19b48bc4249859a4a2a119c5ab17150546084818d02a107de0398ea4800f07dc1198249090a00144518e530d3e11ac71a8073103615bc32d92831cbe22ec445926d000e4ac45c981951c75001e03d866d25f20cec00392911c65196e0fb88a31ca611ac71a856f04661a7c40d8e4f03362d12235c1f70492001411988a31ca61a7c44e8fcb1cbe38ec242846b1cae3efc3c18e4e88d73f2c72f856d0bc2196c03d846b0cda4be41b08e4f035a2d12235ce5b25621c249b6846a913b07dc119881b84aa) (ReplayFast.packedGroup 6 0x383481d80630fc61fc4049808f067a38c405b8bef1e1f3e1475c4bef867a38c424280171c1a1b943f0c4a321011b962fa863b00ba177c2328feb09be0a24068433d890a005c7068f851d7201543729081095218ec19e46e5802e128c70645f5802e383401b803d00763fac75c85df84b218f4178c3230449004600b8e0d207642ec7cd8e31002200dc01e803f1fd6420431e81af05e21f8c04b848509520cf647790a685e3005c706881523b60a641789009212a0c0e044919880233e6c71880171c1a42ec0318faf0fc6476c178801121290bc643b88088533196446240f386163e9a008d03b2176366c15c80171c1a3e6c0318faf0fca1f8c3f388451f5a1fec07980f10022003c05c82990bbe205437287cd1e1e402214cd18f05ce0ba41ed8423083e17543d8890d12261f5c3e990e505320c0c0eb8211067a17d417845df802e3834031903b1f5e1f8c3fd90bb05723eb407880b901e619943f38865108a0dfc6cd8485096a429c3868f8f0a720b9c17487e1201217742ef83db083a107c04490c124d61ec43e28141121a1a2c3e992f9048a0bb45f74fada176144c7d684b5214d3e6e00b8e0d207642ec15c8063007202dc7d787e30ff603c428985151f5a3e6c8534faf802e38340d7808e9f5b005c706903b00c642ec28a8fad212a3c148c381970112023c80487e30cb220544624fad8a2a42547d5c087230d3ea631a91de9f0f19947c34fa78c6608427d2c63526f53e8e32b80391f43143c8fc44d789ae1a927cfc4850d293e6e25a90949f2f402432c822e9f2b06ac7bb4877802e383443b848d00b242027c9c0171c1a00dc01e82231fd53e4631d90809f1f196403382bd1f17024c7c4d209045d3c7631e86929da7005c7068ed31e3a42527c3c4b506713e1600b81a51c193c768c490a709c6227278dc0171c1a3efc78ac1af20c93c4e33386929e1f02248c34edf802e38340cb818b20ca0c8c75c4edd8962119276dc67304893b4e32b80690072143c769846e90ef005c70684850926123443b4ed780c63b5a76cc1911eed3b5e4048ed3a3ea0242150c31f05413b4603d80a89d9b4b940554ecb8e2a124433f4ebf8cc21c9c3464ea7a54e11ba752c077017a222a596cb2d1eed3a56021828923b13a3e0a190c09cbf012472cc3090421206e40d881c9ca301c419f82309c9f191c1124e3585e62fbe20a8376974b057c08b4b9380f206d40574b8984b6014403d8b8a910b18f4111483388224382411d18f119219fa403c5e11eed1a7e33988ce856301ac3fd930b110a03ba146c5212102082481d8e310556143414484e316a1055e025863511c60c2444187d50421048602586352701047621181ad03f1005e81d811d212a055c7f58017006e014c02690811c6212241448e4c802f005c08e909502ae1a7c85980790242121424784890156429c84081b10c7623bc0e44121802e047484a81570d3e42cc7f5807920760a3431086350c66420485f84bf1712158405593b91d72061c80480470562082c411880702410ac67bb82891c6223bc8538fc30bc23a1c9268b00851b1a7c8598feb00f20ac45d28b93210204340258eb911c6220c3ea821110660c2414680a885631a7c8598feb20760c0415881b1036a3ae419a80470c72084440e8825102a220486088e3210212fc9878143201242ec03a865f25490ac603c903b015202ac12a84c1097e4024853908100ea197c7e1804b1d0e0844158881c972701e45c9882b110e2e94840804b168e220c3ea8211106602a412a900900ea197c8da933108e120ce0d881b510652e9625f8b89159d2e4e03c883d231e2d1c84084bf171202ac10881b1008e3ae25c4c079097e38ec055825d036220ce83283091d711a7e7f588330d3e2dfa419d03b006e014c02690811c620a24123469f836a18a424a865100f240ec74780ab04a2402403a87fd210212f485387151f861a7c33f47fd809618a412388e310f220f440a88c9045e0b7433f4157802e01440ab90b30f16419412b8e8e8d3f3a1c46382b1a3b61fdc2b5847082af014400b811d212a01e481d8d9d04b62e2c31e80ad1d1e402424284c11eee419485384231146178485d8a9b152219842f787bd0d1d047600b80792076047401b805300a201348408feb1c620a240ab82890562091e2508e4c82af1214726411d802e055c743844900f240ec1239009023a121425984b9096e420485990a70c4e194c38a867f04662324718883d017a30a44508feb1d72080487842b1a30e42ca123c0790ce6460c1589065097238d20abc01701c6047425c90b30ffa40241588b7e823b01e405581b520ca047471a411f8e16397a08ec079230d005e81d8f05002e38c4026811d1d0e01ac08f909500fa091c85984b9277248b405580ad201215ac0c3825d056a419419f822b105e49b474a8156848f047434f86532012193485d8b7f1d0e3c146ce8251048e0f040f0883285430a8410f469f823e425403e811d0d3e15ac728856b0ffa4e7234fc11f212a01f4782811d1d0e01ac00b8e31009a40ec34f9009056a08bc415882f107a49b43fe80ab030e2e248408b93036e15849094b8991422fba3fec48517111a7e08f909500fa3c1408e8e8700d61ff424284b3210210fc313869f265e0cec8ff8eb91d4e20ca47fc52514c91ff608f916f2129047e782811d1d0e))) (q (ReplayFast.packedGroup 6 0x16c71890811d7202dc21f84a50c4e042404987e506f61f3c46685ff0cfd075601b80171c1a18a414d9095222a460c2b5848501261f943f187e7231e4c2c4228e9504220ba47188301083a01541d98eb9030e4bc2085c3d720ca005c70680631b363e8484a9115230615ac24282a11fd600f431480930fca1f8c3f3918f2616211410891d905d20c04140841d0766061c158815503aa074c08587d310da109a150c0171c1a0a8418f8e31043e3f4413f931e9f43005c706806305363fac1508fa11c610a6e3288499053509f61b08f0506aa0d6c008866d002e383403182450046006404490950932194413e8feb053700f431487fe84fb367413e8fa11c620a8414d4fa18ca2005c70684991fa21f8c8ed81f684fb087c111831f0c0a09f41ea4f91a376429a46ec0171c1a12142468f910d2117ce242849911ba42520acc103002342ec00890b302b238c42f98fa11fd640ec7eac6290c9a1c2c4118e949fa300e47e2c06301253e867d087e3102a42ec00b8e0d1f8a4024033833d20753f167e28fa106f623342f990bb002242cc32693710cfe420431086250f16017c85f9065064a092c1124fad849639527d0c5f31f2b005c7068f95012d388e76c80948fff388c04945f3802e383400884ad2165056600890b3002e383425690bb002242cc32680171c1a05647f586290be640ec385867f119a0dec04b45f3802e3e547064539802e024c70641598a72005c70681591d0e018c04981591d0e3e8484a90bb002242cc32687e306f62364466903b0e164dc433f90810be618843ff88070a26429a0acc1591d72015c10085391f42425422480112166005c70680bd010600d4083922503a23e147e880950fc620549858fad0ad605bc0a98f049fa3005c706806500ce3c14804816f220d3f2e12590649f2f4dc433f8f972101056600b8e0d00ae3e8484a844904023f2c7438083017a00d40868f0500ca14e404987e32616205408380112166489407f8fad03a20acc2b5815326ea05640cb900906764194125932e9f5b020c07f9115056619cc7d64fcb80ae14e481d80171c1a018c85d80112166193438582b901261f9c1bd8845119a0b9c9b8867f04fe420431291a1065a42fa7e3c1af012d3e5e31288658ac242fa14dc29b07a914e685d801121663e8484a80171c1a00fc840803d1fd6192440390a70e1200ec75c864d0ac242fc31285390cfe144c4668e8706f602f404180971eee466c0c88f96900f12bc4774539802242cc00b8e0d007e420401d8eb90ac242fc31290bb0c9a1c2433f88cb10ca201c29c4fa1a1760044859864d1f42016402a90811d724e147e2c01121663f2c85d4fada6ea40227d0c0171c1a42ec00890b30c9a3e8474385151f8a47e27d0d0bb002242cc32680171c1a02f47e38fa1007a00fc01d8feb21023ae4917807f1f593e8600b8e0d00d200448598f771f42429c7e88eb9033a02543f2883d08ae420427f92411fa70fcc0e54fd19eee3f1c05e80171c1a01a485d8011216619340d581f7012a3c143f1837b00fe0434466888b2012080c01a903b088e1c2c9b890809f971c2c81d4fc7802e3834034888f0fda024c7e2c0112166005c706803f0076420475c8fbd8ac22cca7d0c0171c1a01a485d801121663a9c7d086270c4a00ec8408fb79f6e42fa7d0c0171c1a42ec00890b30c9a3e82753c64d0e12143c7534ed38c6a477c8ec84df04fe490214cc63b097623ba008c0171c1a0a6484a849721760a6484a8657002e3834034903b1da6420431d801120120adc451822f214e20c425d837b11de024c01c8e3080233b4c84090bb0532425432b80171c1a01a40088d9d01023f047f58fbd007a3e848534fc180be2e2a7dec63b097623bc718903b002e38347f5803d01261f948c782ab05123a541058bbd0c66094c85f906506123ede2b08eb891df01644774ed3a1760a6484a8657002e38340348011207600fc04987e50fc61f9c41e881523b6211419e90091da63ecc7f54ed39da63eb60fb8f049da7199c040824f048a0acc31e8fbf20ca3ddc21192d28533004485d80171c1a36740418f87214e0a64000806500ce3c148048f1b0952025c3f28fad107a42047db8feb1716015c02d8e311da63ae27dbcf87214e005c70684a90406020c2248fa51f6e38c475c80bd25dd0a66008808325c642ec81d80171c1a0a6475c803b1f0a023c3f18815067a40243f2883d00223e1c85380831b3a3eb48408ed31c623edc7f5805717153ede00b8e0d00763ece31a88e29f5b020c8cc4fa78c663a5214cc0111f0e429c04180171c1a2fbc14c803f1f3746648404bef802e12a47064299a07642ec0088f87214e020c22480171c1a024c3f287e30fce20f440a8845067a40241018bef1c6202f402a8299006a3e5e0868f0497df2fbc02d805d1fd63e948404bef9b3a461c25890811f4a3fac5c5c24f17152cb631d8edc8533050485d903b067a402410180110106199422480bd00aa0a648bc8245006a0be412983772352041219ec65925490a6681d90bb00223e1c853870d1b3a0acc174841d1eee108c832829905923e5a14cc1c500aa02f40418449227e00d4087812302520f54162837d0759004681d90bb002e383474382b90022419419e88150ff60a648048fbf1e0a2cb42898515214e42540449188867b004483285f5002e) (q (ReplayFast.packedGroup 6 0x40ec0079009002e383401d8e8700c64d44418837b034a023a073cf8501cd2196249848d214e4204085c72724c5039e00b8e0d00763a1c031808f001e402400b8e0d01ce3fac008866100763a1c03187e50fc620f440a903b0f9a1fec2f8865f217e425431c810b090a12a434685f38e4e429a085c0171c1a00ec00888e3210203be2588e8e81cf40ec7c28e87001e402400b8e0d04b218f401d8063011e1f943f1883d102a1f342f885fd0cbe425407381091e0a021c8c38485096217ca073d195002e383401d800f201207f474380630f9e02dc718805724420892007c0171c1a3a1c03180110216003c85980ef20ca17d47df825310ca3c1485f80e71d72062c3fd88f71fd51fee319830f011e0b2e40f821081cf003c85980ef20ca0b1c0738fea858f016c2ef40e7801e42cc077906504a617d408580171c1a3a1c03180e7104a0dec7cf809281cf0044085800f216603bc8328865217e18cc7df8f050bea005c70691d91db2003c85980ef20ca094c073810b207600445a482dd16720b2c00790b301de41947df8f0504a6039c7438f7703c24d52077c0171c1a06bc00790b3002e383481d80ef1fd600f474380631f5e1f948c780f3217e18e441e810b002219b416383091d721a3424285610bff4204174c635168d03be00790b302160ba400840e7801e42cc08580171c1a3a1c81d80110cda018c0c380ef1e0a17fc84087fb20ca039c7f58fe1090a12c425d8097212a429c3f1856f0a22476c23640e781ce0b1a3fdc63b0ff600422ffc187002e38347438063007e17fc85f8973811e1f9441e84a3254123de31e91e28bff005c706803f1d0e018c81d8187002219b4085800f216617fc04880ef10ca41943f388191e0a4d047bb48658c721fee12991e28bff18e4242868c86531cfc17f42c7802e383401e8063011e1f948c780f3217e18e43f191db0422082c2f88635051242047188299214e1a3400b8e0d00c6121425891bb212903be00790b3030e042c74380110cda03bc1638feb05d318f417442c7802e3834031803d011e1f943f1918f23b608442f886210c6a420434684b1097612147c8909481df005c706800f2166061c0858e8700c603bc840803f011e1f9441e82c685d3093c8f142c7802e383401f80110946238c310863523c6093c7f540ef801e42cc7df9065010a36747e08feb01cf0c2c1848fb6801f005c7068e872076003c17480e7030e025c3f2883d1eee0ca407785ff063e0044336824505660ba400b8e0d030e025c3f2918f1b3a115c7f583151c620b1c3228b328bff042c007903b214e1c5454e42c785d200443368807212a19443c5831720ca0b1c78244578c92017c4a440ef802219b400b8e0d1b3a00dc01e803f1fd642043248f9301de0892194c2e9002e38340738187012e1f8c8ed8089010a4254782865103ed0c7e22b908081df091488f92f881d318842ff40e7801e005c70680110cda03bc75c80e7058e41940d18a5481cf0ba400b8e0d1d0e018c0778eb90076024c3f2800f00223c140c5810912e625dc3e78b4301ce03a45928b3905960782163c08506c24be2077c2e9001e005c7068e87002219b40318d9d01de021412292f905960b1c1b0836707aa41940c88feb007a18a404987e5107a463c5a380f310ca42020c8c05b06520fcc10f40ef85d2003c00b8e0d1d0e018c78280ef063e064401b803d007e3fac21890808323005c7068e8700c640ec085800f05d23c1404987e50fce463c40c87fb1fd622c47bb819103a62d2417081f28ff70ba400b8e0d1d0e018c04987e5107a003c78280ef063e42fc312805b044a17fe32485f391c6420218fd0bf0c4a0c0418f87e5231e17fc10885f28bff42fc00b8e0d007a17ce7f583231cb50c7e00b8e0d0126025c01e8edf1fd50ba6008866d002e17cc70640ef9e0a19dc00b8e0d01de158404490950b12132447b424380b6191c196822481df3c1400780171c1a00443368e871eee4afc0c89354801f03bc8408627002219b40079095011211ec00b8e0d007e3a1c03182b081df003c84a80171c1a3a1c81d8063002219b4044847b002e383407780930fca463c3c5878520ca42fc1258feb062a38c402c85611d7206942ad932b002219b40448449040636747e5411f823e1c5425790a681df005c706803d063d003e00b8e0d0932194474380631f421f8c8ed81f71e0a0214238856b0ff61f94008866d0f16419412583611fd645e4975803d05663ae40d2932b020e003c07781d10309042e00b8e0d1d0e018c380810b04860ba484a829b063d0ba617485ff1c620164008866d011211ec2238203002e38346ce8fa10fca1e2c3c29065217e092c7f5803d0ab6158475c81a526563f2e0838109006a3c1406085bb0afe44527d0c0171c1a024c04b803d035e3f2c7f545ff802219b4044847b2076005c706803901261f948c78315063f3fac1258b7e862b18a474a42e9802e383484084a5007e189c158c09305434e043f2427d818245ea121c2430021042e743903b0022042c121d0b303ab1c94860410b8f16005c7068701002219b40318d9d20ca042c121932f25f20b2c1639095004a0064042829b1e0a3fac7d083d5062a0bfc30382248217419400b8e0d0e02004433680631b3a0cec1b0835b06aa3c1413e82b3058e08f41ea810b006e07547f5805700be) (ReplayFast.packedGroup 6 0xec84081511d7107ce00b8e0d2166126432885390fc6476c0fb81f288d7020423541f39eee003c8598651002e383424c85390fc6476c238856b1e0a20540f99009236a0cec9ba82b311ee07443f388190fc221724bbc249210123de03f92ab030921762c881f483e7003c03f811d1fd6005c70690b3093214e43f188150ca2476c23887e10fd221743f388190fca1fcc074801108d60b34125903b20ca04747f590b30f0e42fc323833b001e01fc7bb8423072a0c040f992451c6107ce21181f303a2041400d80b52612089a3f0c56b023a3fac07480171c1a1f8447b8f0512ee092c78a4977802e03a48048267236a0cec9758f0e91ef03a400b8e0d032e052483291b5049640223f0c00f010201fc8048f05029246d208ec0e9001e005c104811d0102098a08ed0b3023a42543f08e31002e383403484992076237601e920306291f8600b820901d2003c00880bd04c61f2616680fe823b0824074800f0022005c3358083222a047471880bd04d2098c23582cd0bbe0d6c08285f38bb607922efc46b059a05dc082411da1660044335800f010611ec00b8e0d007a0824074903b062a09a4131882508d60dec1b0809300ca3c12077c017035e3832074d03b023a005c7068011001e039c804806701d23fac01e80930fca463c077847f0bbe38c474a83150c6a42cc25890808bbf177c00780ef010649122efc11d002e3834008800f01ce402403380e91fd600f404987e3102a1f948c7883d01de11fc1599375045e40ec85985f11d2a12c48ec8e31210209fc05e85fd23be3ae426f83bf80aa0382077d09501de004400780e72012197c08e80171c1a03a47f5803d00ce366c04987e50fc6463c40a91db23b208448da822f03ee0f7c177840304da0efc42c8385069d03be0748feb0c5242cc008862101dd04760078011002e3834242847f212a126408e90b288ff020c9ab411d8022198400b8e0d092617cc46e40e98022005c706811d01d212149ab90950932124c85990a7063f198431e81918e4e1a42074c1911d72090c85f80171c1a004400780e72012019c0749095023a4d5c18f878521650c7e02d80171c1a12c42ef908120ca0c6e01f81af08fe4a820c8c0e9212a0044335819121020c6c85990c10e4a18f4347431b802e3834008800f01ce4024033824980764d24900936083230474074909500224d5c02f8649096208948598785217e0c945bf40e9802203a4859863d01dd046e2b5833b27bd03a600b8e0d0022003c073900900ce064408d80e91d72016c1218323217e089431287e081d3046c0c88011001e039c804865f002e3834033803b012a1f943f1837b102a233411782b301d20c9485f862511ed03a600b8e0d007620f4074822500be0c7a08dc1910022003c07390090cbe047400b8e0d00ce367483282490f923ae401d80950fca1f8c41e9195102a476c07491b508e20cec2b58787217e25dc313908100be0894180811b00560c6c0ee81848237005c706803b2336041c08d49778022003c07390090cbe419400b8e0d0322019c3e48eb9007602541bd88cd1f1a0acc47bc67f11d71c04081431b8036030c18d82248f93090c7094191802e383478a80171c1a064419181a51d7106463e48f051e1e0474100800f00b604340c88225043e182401a9223017a0ab208ec0171c1a003c03f8f051db2003c03f8083212a005c706811d21661264124801101ce402478288eb06463ae408480171c1a126403383231d7200ec04a87e5232a4882475c0171c1a003c0419095023a42cc24c80190022039c8048067044a18843f0c64921021b9601f82a185420252124c011001e039c804865f1e0a005c70680672416419208ec63d002203be0ea91e281cf020412440cf909e0c4a007c0ef002e38347438063019e420401f80930fc62054007900912ee047407780171c1a3a1c03180cf210200fc04987e5107a039c00790090ca642cc16382e91fd50476372906501de005c7068e8700c6033c840803f01261f9c40c8f770fc2047481d47e1802217742f090a721821ca43e246e5a0ca03bc00b8e0d1d0e018c0679081007e024c3f38819002210747bb81a922be10440fc85e1214e4304394810281df005c70687e1019f033c71886e521660a648538bef01dd1b9600b8e0d095a03be7ca800f2012005c7068e870fc6205407790b311d640ea077c7e323b6033c718800f20123a1c008863b0532429c5f7921501de4252067c0e7019e05467de90b2819f3a1c00b8e0d0072003c8048151212a197c24b80cf0976429c28891f8819f039c00b8e0d02a2425424b863b1d0e02dc01c805d08ca137c7e887e50fe6033a0a8c0e700221984258855d02a216c48c39273010e161a0a8c0e70c7601742588edd00223a1c00b8e0d016e00e406580630a121c9c8c380871e0a040c0cc82b3011e40ec3f287e30fe6205437288f720c9039e0079009002e383474380631d7200ec07390650346023c3f280e5107a3c140a885f10cbe194c84a90b3010e3e6c2fec03b0946238a0a8ce87002e3834031800f20123ae401d80e720ca068c59240e58fc64c2c40a87e503fa394419f81090bfa08ac072815096670de419f8ade964b023c3f1881512ef1f3481d420b8612082a47bc00f2012005c7068e8700c608bc115865f067e425478284b51f55039e75c80e72166))))) (q (q (q (ReplayFast.packedGroup 6 0xb7414b50df8196134a860c52121011e7e35985c10f3d42fe1fb88a4a17717048db50b3877a0a0418850a789a213ba84ac133039142062eb85eca0cb100437385d11d1d1afe36486bf0c3d40ee2008f9b8b9a3e6a817c4010f61202e207880aa0131d2c7d647cf8f9e29ea7f8c39b08653fbe8718fed8b8e21727f5c40d1f353b761fa8edc9fd3438c7f3c5d3081a43d27f0c215065d3f4637487b29f9716c42844fbd909a24127dbd1330f353ece2ea885c9f5f445c3ce4fad85de3e427d0c22906993e461f08f90902310142e7814f0eca076c1a7885910213e7e32284648f9f1f3c57691711d0d3b763db8edc9f371d843d84f9791f645927cac5d301da076a7c9c2a70c8608927c8c31310a624043cd4f8587ce23aa7bbc54f0b093c6e3b087631879146e268851a9e2b4ec428447cf8f9e0f9c2154f0f810200d2782c6e91d1d3b7e2a385ee8f9f1f3c5304edd8d9a229276cc08722e93a3e8a787b28f9f07b458090d307e6032c86a8afb03d62bb4747840d0baa1f3c5818afb15fa151c26886e70a4e17b43dd87b3160a24342e086ad112613ba3e7c5d5081a1ef42f6843915fa1484208840f09a22af456f91110dda05143e74eb99026146a747c5d70b322bfa743ca7b03d6298272dc5d9220938c61f588ea9c4710343d88e13a1ce0762706c66f24e5226e44d85169b3b17442688b7e9b371bb43d947cf8f9e146a5f7c90d11fa45925bfc7b31136146a5adc3cf05512ce63b190c4964b45343cd486990d2244a4bbc84d122523ae208843890ef1d9c3d848658ba2217620387630f6121262d785628fdf175c2f547cf9026076a2ffc66f1e3117de43489048beb191c11045df881e235229cc63f0eb2185436a44d5881e0e5c86f447b80b6087a1a4c40d03b61ec41a2c1410eb60dda158c235059d0a361cd8694850f021c23e41f3881e0e7421b41d5882a4c6416c415980ce125c32f809523ea11c20a5c6351d2904760d88e6e81df299452c80ed14a503a603084b902d602ba030c4b9273100de031808e802f068c72f8011903e025a007c011001e03a408e80ef08fe425400b865f2012094c0ea401785620a340f980370022003c077847f212a018408e80e901c6005c7068d9b02b23c1481d810703aa094c8048e23017707ec22087e50fc6463c40a91db23b246d42378471050e0a041a4834502961fbc3e784d501750756007801703e6082408e80e90022097c0ea8b5a82b340ec008800f01de11fc84a85390fc620540ac87e5107a11ec75c807f05620a340f9803700c2005c7068d9d020e38c405e810503be17fc9c392588a730a347ca42b1856203bc008811d0cc21884346447b802204740ea80171c1a0694008800f01de11fc84a811d051a00dc0308661002e383404a87e3102a056437c86050d190ac608e81d500210a36008800f01de11fc84a811d0cc2005c4328e0c83e73fac00880ef023a18f474740378022003c077847f212a047407480171c1a00dc01e803f007600e42fa8feb21023ae471890650402093c22380bd10ee402447a8f05023f01fc87840ef890a01840778539023a121400b8e0d0bea3f1c83240ef823a03bc25890950fc6205408f815980c2003c00882b3059a40240a8c65f045d047e08e80e90d160562077c0ef2075041e9018e9481df03bc7f59081002e383401f8635090a018415840efa10203bc84a80171c1a00fc08e80e9090a0184007824f04b214e480490650fc61f9c32f881523b62064728822f046211c478282b3067615ac47b81d11eee06a499f40ef802e383401f811d01d2121403080110cc2003c2248083096a14e488a90a70fca1f8c2b5883d102a4c2c08f8feb04b2419407781071e0a0544718815389c6114a0a8c11d01d2093c8048201002e383401f8061001e015c05e803502de041447182b30be208ba083c11d01d20964832824f2012080400b8e0d007e10fc030800f0bf20cfc8ff91df02aa3ae4271810700b640bc718411f802e383401f84851f650186008811d0cc203a400780171c1a0184032806700d23c1480490951e360b3412788ed08fe12d42588feb222a177c853816b017a0a3208ec0171c1a42cc08e8feb023e019403380691e0a402484a8fad16fd047e81d90b303e6425408f8eb902a2429c38a811d1fd60044335800f010611ec00b8e0d007614e41bd88cd0fce21143f1930b102a1f9488a856b08fe03a426681a50f0a1e2c02f90bf20ca092c1929009234207f43299375046209fc33f82b306760bac2fb841d075a2124782810902a61f3c0e880b5020921260b2810082a30044335800f010611ec23f80171c1a12bc4bb411fa1662dfc0a8811d1fd6016c85981f3212a0044335800f010611ec07480171c1a092c19190092076194c08f88c71196233440a884506f64dd411882b306760eb420e885d0a7200fc475411fa16603a408e8feb04964024329903b03e64254008866b001e020c23d80171c1a21241bd8b25023e4d1c8404b25a1660044335800f010611ec7cb4849a16603a408e8feb04964024329903b0646054402d81f3212a0044335800f010611ec418884926ea08c4159833b075a107442e937111d742048d0827f05d5217647580108fc3043c17f4151a16607cc84a80110cd6003c041847b002e38340c38151210200fc31382a083e7005c70681f3007e) (q (ReplayFast.packedGroup 6 0x238a1a8c35307760d42194c10f06514dd60339374a7d712dc96b53e9897e4b2a9f3c079021a06c40c053e5861e08429f1c0751d4d4f8600c9182a5db4bb411753df89fa1b529eec6270942242a5d1c1d317451ae631a86b8a223444455e535d80ea4d7235cc04b0d714f66025863523b14f561278222a42f00a490b53d1846e0b3a35cd1df0d7247628fcc65723f14d8e2879362a6bb197c9ae52e185664b8200bc635002d397e31a8e5ea79f199431b872d096a1a329e5c62723bd4f2632f88c4a78f1a6c39086f6a3f314548fc53c5895e4f0a37cc69b0cd61c8c37c510da21a1e729e1c4fd1f6145fe336917e8447015c11153698c6e4da29e0c16b03754eee0d880a88447190c1528222975b0af428a93bb175948069009348a75f0ad40cb833f006e482411553ab969e47629d2c4b102854e8e31a804b2407480c8ec53a18cb21c24119c49d04654e7e1918566a5270af432c851325254e6e2ea81d8a7334eb48ef53938c4619fa9c5d14b271343b42134edb81123b6a9c3c83910e14e062ea8fb321ce46f29bfc31526fb4b8c173537b856a2ee27d1c4931f454b1e15b92c706794de60e9856f15014dce3938102a6df06642b78158a6db1cb4347536b809618d49b5814aa64f190402984bd264d4dae35c91de90470c5431488228017143c271800aa6d31cac34752e9896611fa44fc69b25d11fae1448aa08a6b197c8fc400b890e011429a87eb113e002c3f980d0a6cf199c3475365854e1b6a27cc06709f20cf29b0c66726c145ae8b59365154e0b7457b536585b60b7c559516b95424d9456350d1a2d61b5a7f4d0d11fd222d29b2c2e115754d8e32b91f8a6c3094c34751c9a39203429aacb4f045d4d1e03491f706d945fe391917ea6870d84134429b80d20a6a9a0c07512154cfe05b85378a2a14da99ac66b22fd4cc60348470a65b1a6c906532b86c61dba993c4fd08c94c8e034931f835e025298bc60d0db918063ea8600a62b0d045e940118022083a989c0650316023a984c0b701a11ffe03487110c46126432887fea5e7198408552f1a3be4bbe9008092a5cb235c44091dea5c7463c42152dd911a238296cc06503164bc2969c2b905cd4b263338244a58b0adc32c806705ce47cc1175193856e464a95fd20901254af61ff8426915f208c45846c787e222ba22bc6730112115a110c32504411af635e86c70c3d4ac6320863f0ac54aae42c886ea5531e4c35085baa54f081410182cea54b031405e85bb25430f1c0e6527d89a60154623417582de05d401a50cb8a7e1b2c2a7845b24fa158c86591b8a52b09dc16a4755888e112c28246c58b7a429a35dc6c50d76187a3a7c74f0eaa187a948c4170bb64a3e0bb81e4a51b105c0b181e0a517176c0b281e2a50f176c0b281e4a4ff102c37690fea4fb1a0423a84c29d0f16d42d88586985f41d46ff848d210902663918098850b30bc1428e86a4eb08d4169519fa41208c27f5c3f70f4d1a5e1f786968fa310348cf42858fa229ec1428aed03de2c021e5c3db05b63faa16bc39f0476097a169c2d707960b4a92bc0cb21293fae13682969f7b173c7f542858fa20a145764ed5846a0de2622cfbd0f39310e09985649287105411a88119daa0b423e7c6af18890a163e78a7b03861f4440883ff0baa495c1ec838f22262aa4215813307820f141fb81c103760724582804d00f202b4142894301aa02f457d8c430d66446416d82b115790a16554855302be05742b28aff0ee22b7c90391a10ec23ee48e18285001d49c617086b120cb149c8325257a2262b3a2d6c7df0b5920468898810a24304c46234811885a2042623c3f7039531161709064985f1f44576481190220e7c5494c05a1ae1ec2408c7d114f61f3c92b881107fe3004602911b159e2aa48908b04980b1f3c53d87d124ae2c0a408d257180a30bc61b82ef080a311c62486af07c60dfc0e1874b239a23ec480890310be214c474826b04da42cc1899261183a046429081cb0e320f0437082d501c62044622926b8bae1f042f5525fa29a454a92bc37f24ae150493485e90b862bb41ff8acf15be4bcc177885d0ec648da92bc37f1887070c62183ff18022b3c5548adf160a2bec177879f8e961acc3cf911911f6240442f88532165310e6028c2f189230dc62183e30e96175442e914d0f3d43f637690fd0f6949262df9164a48f155c08b524588224522917c3eb1149486e1f592138f7610e28dbc5d5081a1d9c8db47d1a3c61f428fec3e9101509060408240a1ef103487b51e387d210aa87cc40921f1463620891428fa329ec3e787d114c207b4580918d23c547ee3dd88a4a31b0fa455486af231a1eec58251e38f9e29ec3e88a6103da2c0438d83e9155247ec8fe8b0507c6478c3cc874b0d2e2b3a8fec7bb114a14042f751fb95521c0457d91fb160a1eec76f51fb87c617043ce91e391f6438c7f38afca38f17043ce51c38ec60bbc43387b0a37708dc11e83ae9e0b0b7478251b7829e46a63da919fa1ce076a3e8ca7b233e0fa458187bd11d62bf455e85d301da102437687b3122643940ed87ef0fa1469e3b18f0ca33f2c040f68a60a303038c8c0483f907e0b028c6c6a70d5e2294582483fa1ca20fa8b7c6e12259453e207915ea26b1ef43f7512d846a0b42883c74b239944163dc80b2a1eb191c32187aaa1e30e8c05950e184da) (ReplayFast.packedGroup 6 0x546c158551d90b222aaa8dc3cf27fd54661c78426aa2f0be49ff5515880e1d9c91b8876a1a318fc868436786ce0b3aa89c63d04495446875939a868b43ac8718345079e4602a87c3fb084d46062069180aa1b0bbc486890f10a22164189818f069d542e30187588863017c21855098c721d62a83c2ad0552541602b8e4eaa0712dc2c2443787e24eb421b550188222342a7fc185037153f62009152a9f70f6c14a547ba9ea51ec07054f987b60a5a37ec3fb0ec6174437e54f785aa0b440409224a9eb008c00c80e0a9e7175420681d6a9e30fc43ab87aaa73710349cd413f88c604fc2b254ef89da17dc85d54eda2ea072aa75c42721da51aa90cc3e5243153a613b80d52721539e07081cea9cb140436d54e38dc2538607182d2a9bf116c2b254dd8c7e1b5a3b9c6710ee5536e04282d29f33081410182d09c4b40547cc82911c49384e87b840d0baa384aa6cc0fd254d535e03b9224a9ab1b5c28554d38c861b5aa68c7670f694b9e3c992e6a99f0b1473f54cd8a9e532e22d8562a993183436b54aba9560b4a0b9c17302da00d2a1ac7912869531e16a82cf0cda4be2a62c01901fd529e00d80a8a75b529c7f54531a75a14c21e5c3cb29870f6c21443458baa103487590e306893ce636d8f38a983046462350fd8ba243f2a5fc9130f6952f648990e527e552c6a58879c857f102c41d82bea977100421454b980fe05ea15dc40321c6215415d885ea96f445c21454b589c23ea2a59c40b05831ba416054b18b461ecaa57c5db02ee07a2a56c66f0edd52ae338876ea95316dc2b254a7864e311aa52c7c50d8d528e62383270f552dfe2e88b7ea94301dc03d82cea5670a940e74f3b9e7e4acc79d510b8806442a10dc3ed043651caa4fc6110c2e1bd2a29c75b0282514aa4ec7b90d9a42faa4dc5b101a60322a4cc7611c45525e130872b01654fee20685d527f643daa4ac48b1bed51d62069474a9270bcc1b9549183ca01fc0f3548f8152522c02781c69e4f23ec87188769c7f3c9c71f82bd1e75523615b8f7aa9170134054548980f205eaa43c6830c3d52163768f7aa907013405554818cc61dbaa3fd0e512264faaa3ec5cf081a21dc0a793fa830301e40c0547584e20b3c8ae80e30dc251d49cd547b803a0602a3cc07b25f151de1348261247701ec91d5475a1ce43da88ec419223950463649410a8e703641535471828a0d3aa37c14103c951b63ad814106f951ae2ea91bca8d30fec1c38426a8cf0f743cd546581c649d2a31c5a90f6151863ad93eaa8bf040c79d42bb85761eba9c3c75b0dc21ed21e5d387079510f6893843ca8bb1b2c4524d9b8ba2366aa2dc7c31e814d560389354a8b301642b25457a8422452a2ac16908ee1622a29d3eb27f7439c0eb4345a7d60d140eb5181a1ee46049cd43478f2609d41ea42bf868e0afa241d3fb284105860b08482a8a301dc0564b5b842a1a9c3a48b5a877b153c93242bb877a0aec1a6544991fa1e7207cc0f92891513e22d92ac8fbb079c05e942e82731f7435b4129825204e401a54258d165092a26c02f01f9512e0ba81e4a89303dc01a5447824a00d2a22c1e522560602a21c3ed027a073c1528334a827116ca098562907f452c204883ea7f301ec9fc544184460cdaa1fc2d128760b52a1ec1cb077e073207ad13f01ea0f52a1dc08125f150e60e681cb00aa4902a1bc21504c550d617b83d4a867111c22484c2a8634e248de542f83ca079ca16c07f01fd50ae0158180a853116c282542788b615a2a12c235014e099aa11c5510ac550863ef8426a83f173c0ec541d87e6037c156541b87e6037c89e541990720f2aa0bc2750d4950561c98426a82716d428251c78d5a471a2f9c4190be550461f6821d280309c415453e58de21bcc30f40e580e20392782c40b1e091fee02387fa8543122c15053e389224f8a949c06d25254ebe03393aea727194c9c9531f80ce4c7a991c49726454d1e24b9346a1670f7c859424989420922123c04b048d3a9e2488ea69d9719447654b45893a2d12190c0670641482e033920a9fa3102c7e853a58c664f9216bc63b2749026e04d82d6a627153c62146c58a4a1b127d2c03b2625388e2ea8e22948f12b4523420b808e082a726c0431f491f360258e4c84df01b43e641ff83fe09ba9f5c5d5280121de2038876a78f01f49f54fa980963ea296fc669278d054603a81508443191c11052b789464b7a08ec079023922ee03988baa39b104c927511987ba4462899d13323991bbe28a87070cae0ae434c86ee8653190c95b431d863a0ca2750c05f1d4147ee1f591faa77b12fc9de4481811212028d0c05f2341503620690eb21c65032a07c413250d50362ea940103ae1d6c0a08586a81716f429785e2a81317642f55407839a49f407054058396073405e916c847708ec03b8262a80704ec0e75401881a1ec29ffc2351cfd21de2e68876980b17342008761180a4fd29fec5410bcd4fee2ea90eb21c6075c1a187b0a7f301dc16953f784721bcc8ae53f587260ed21a3d0e30f661ebc2d4834710bd4fce2e7814703ad4fc616f88f291a31ee446851ada35a1ec2158c41505613a3e20086e905be3a3a0b1c163082e0dca9f7c1e705093c3e16882d5017a3c3a5adc3ed16b60cc29f6c6cf05594ade02b82a5044d0d4e31f932c854300fc31382a10ca200fc3138599256e))) (q (ReplayFast.packedGroup 6 0x98a976c65325d952fe2ea840b22961bb487294be86cf0f3c1b356238dd246ba3d4c3ff0b921ea2886c3e30d5e4432b10c1e50509543e1c4950eac3f176420981e4ac2b00fc31688e28427011c3198212ab3b567454d481f8516207aa82c3252a094c0603c804f2601584eb0996151bf9587638692c6ac3715f4706561984de4c243fa882ca0f741ec846849b20e5585e8158489204558562519072ac27122424b8df4a3e701d415b833d23e60b9283dc467091e41eab08c33b102a46d2b07c0770155583601c8092ac1700f4049560980ce024a907c65f241d581e12d8222a5cb139c02292e511bd4b7696e86eeac0b4154244904cac07413c2449048a0f741ec244908cac03420c2449096abff0acc0a85003832a37027fed00309123ff2afec5b50ac557ee2eb8f76a35b171c8d64bc78d622f1aafcc5630b5e17aa7e4cfd709123f22a25c413289544ce1ec82e10d5e44caafbc7bb0f4d449695886d50f264492a9bc2ef2a6d5446a8883b4abeb0b84a61480b87ce202aaf9c2e1084957c61f587b928b957be1c08424abdb199493955eb871e21d226bc6c109ad54661ec9518abd303b475c486784da219c7e855e781024b220edc40d03b557963ef83b4a84b0e7ca1242a180d20a82991c03d2645576e0f595da8b9f10142e75517873e545a6cdc40b1b354e9602393a4a6c318e49b040bb80ea02ea182c04706091e7e1f1879e869317541a447fd8ca61ff23fbc07f0fed3b4e0258ed29e1f3e647874c4587ba31128e1c407238538ce0a08e32a3ff10fc8ff51e580ea4792886c5bf2219578e1918c58ab83112410195c0abc3167459355df8662158419755dd87c61e6aa24c3c106ed2e961ee9448824b04945d255db87fe4fcaaecc41b07a9203640685e2abaf19cc30f46a5a9ea073213dc27b0d494ace1f68323256546b68d685e2abab171c81755d38056007407055c38402570aae8c401235d573e06183d4ab9b12ac7ea55cb8b36572a096c5530259572e2ce8a60ab931b34a7855c7889a186c308876f0b05571609481caab730adcadc55c3840a0aa2a5dc3dd29752e962ab8ba4ab8319cc35e559bab3629c2adfc4d3017a501aadec6390c7a0cc2addc1410b0956e632c929887e30fc43a787aaab6f29540f68a6eab6b24ac16d8924825b0bd409655b38c16186436e4ba585ea2e9298bc603262d56c62df85bd161d511e02a9446ab5f0dfc213525b836e06d492d55ad80fa0144056480d901a075aad5c05128a156a659e8389167d5686ad08a78ab4f2afc16d8aaaab2b565454855a5aac61592795c2b9056a3caaa5bc3dd296e519aad1c8fd2175568653882db14e5567e2f1880d03b1567654881ef14dd566e85d8a86ab3356640f681f114f1566652981ef14bd565e1c38a8eab2b563c545559387122972ac8c38b15b950ae011942aab1f0b6c54445cf8b9e053c0ed4875880221d47cd4837a1c220dc7e854eb83d653aaac6d1b90f4d562e7e8914d238d56262a7940c8dbf45343ce447b8dbe11ec0e3558787aa0d5416755858c8e1d6240fc095103e4762ac1c39b07420bfaabec07f02f951ce8d082270c8614121b5d57d2971085e10b9472825f036409781c682270dac08954a780ee529c07e54c580365312ac0c1b503c955fe00d801901f9009611280250c0e0bfaabec02b004a03eaabdc26104be029c3464113822655ce3a182fea983311c09194c125195586071928c9f2f55847cb4163a51a55cc0b1557991162072ab5c12f2ad5545e0ae9516aaef21d443b5573840e55caabad11711e555ce1e182f9228203e2a8ac14f2a29512e2ed944aa8070fcc06c9402868b10541a254718d5e51c27fac2bd1fe955c61ec8312aadf1abc88c556d80b60a9aab5c0db0391530693e80f8a62307f4988822ca8c7530418942bba1c6518c15d556987ba1e72ab3c4e118995596269927d280e490494a556380b24902ab0c3e12a67438ca9985a910b9557e402873d2a155576a7a94828e8319bc3a047d384da0f7c3e954bd8b824592a38c74b0f31514e367941ca7ff0bbc1c19470a15b1034a5e8f9a860f105411a840d0baa4ffca298374852b1f5c3e98307052942a68b0869b246114e685485392159556e8aa93068b270fa42c9555984960a9a955c2ef07f6543c955834ca9b300b401394d8aaaf0fd41ea4163846a0e7c0b1555584320aaaa43c687290d554e153869b2aa3190c36a554f805a009c07d554d8056009407f554b87060d3aaa4c56524a6159a39fc73f0eb11d163a2855705fd53ae20694eaaa8f08d420a9474aa8b08d4aa1c41522b944ee200913aa9a312dc0555237880e53443b38149246d0bf63c882fd07a9460687590e3230155061ec95309fe3103c7f854d18b9a5342a99c2ef2a6554fe06182acaa7b0f848e3553b8402080c1305539842e0374155514988264522a9bc1492a2954d63298230aa671d8c15d5511aa2221aaa98c4012a3154be1a593eaaa5b21ac8718f9a9f431d8c7d0552ba1d6438c9cd90f701c61b8416c4fa1880e0e1417781c30baa4fac71191c3121e038c13588591f420b3aa94c4111fe1549e207839b086954962b781d6aa47199430f4cc199821f4aa57c0e3082e52ba468c41311a1548611a9146aa3f105411a839b2a3e439448993eb21ee1d6c3708810aa3f0e6c20685d52736075c07181412a37) (q (ReplayFast.packedGroup 6 0x58dc6a84735acce1cd2b1bc7871af558d62c3939ca55f12842538d64a5330adc60c52119ac21e046d551cb884633e260acc1508a2121412b88db2c7e1cd260ac25708a2305439a51aba356124424e8d62a35735cc2458d6499cf12542508d62982b1254b1d4c1391de0ab239ac45104ae093412d83d3079a35546968d410e6a35d460983411b26339c33482d11b1e0adcb2e8d4098270f1c2d983cd0f1e30542198d950f821f0c6098ceb8e5217a2609cd411a5a0f4c1e682d11b1e0adc6094c159a5a35d432f8075079a0f441ba8ce70cd2363c6a08d55078e0f342198cff08463052673d6530912359a60ac78f056e4a6438087c11b291cd612d8d41049a34b4228848504ae1cd460a82b7056a363c23f8cb2982b34b46aa8ce5067e0f441e68373090a0f4c60a847f05a2304a60acd2d1aaa339419f83d1079a0dcc1e98ce68e6b096c1268d2d04ae3554228848507a60f341e888db1b260dd41a08c150e6a339e1678c139a8235541e383cd18251cd660a825b049a34b412b8d5508a2121446d8d9306820f441e683751a820f4c1e3873505a2304e2198cff0846304a60ac25b1a82093469682b7056a363c39a8cb288a3096c2288c1519d635d260ac45104b6305440a82571aaa09346968d4119ce33948ed80750cbe05448da920f067a09bc159833b2cb615ac9578d8e99d7114412d8c15102a095c6aa824d1a5a35046738ce50f2233ac65982b500da09bc115921d0c960cecb388d9299d7096c126825708a23504b1b8449182a20546aa8d2d0f2616e42d982010e6a363c32c82b7045a33ac1a087411b2533ae2db964e99cf1e4c0388e51067e0cf4325822b2c96363a228cc15102a095c1268793079a0f44b309211119220f48d583732396194c9a896350f2216cc2db8cdd194201dcb218ced08a233842c280750eee0cf43348ce888a31e4c2dc85b30402112433787412ca6190c3238cdf19ce33ac2288ce3096e0ce2b21c5b30b6e1d6c1a08fe30b0e08b467082b717e233a2b1ac0711ca24a5c117833d1ab2357c1599654a39709341e883cd04ae46ac1b98c152cc2476c1e987910b6633648e596471a5201cc45d84711a6a15ac3bb866905a258d465381e50201472e8d5824d19b2095c69283d1079a0dcc2d985b72c8619bc69a85870ae20d0c8e580a71879590e22487930f22080430f86472c9146ae12691ab0c9659bcb2351ab84ae3054b3088150f2246acb21935104620cecb2d966b0cde59c62c08776acd7476c40a833d04620cec11782b30ee21e4c2b584712cd5596e19d8c15102a0cf48ed82572cb6357c6558d590e6a3544b34c767241d596e60a8815067a476c1e3921d1972368c39a8d7d241e15ac9f381caac8746ac1268257182a59848ed96691a5211c42b596712cb6590ab38c3d3078e16cc1e682d12c6a329c08087dd0399590e12682572c8559a612682571a4a598490888c9107a59a4b20566f88921e4c3c885b70402594cb27861eacd311243c985b90b66080433788db0e82594c25b86430c8e349c6958d2f08a234ca8d5d667235659a2b35d6551af159a612682572cc259a41e383cd086659ac21181ad14be029c576566d8f0235f2b35ccfb00ea33cab34cd5100ea3492b33c2572c7d1cd61e682570892096c3c98791078e16cc100866b08fe1bd430f84b70c861cd421996658bd21dd2b31c66b0dfd305612b825b182a3504b30c78b1a71597e6a287091a7d595e3848d3d0cd6351260ac8c704ae093412d92111aaa34b460a8d751fc6096c1268257118e48446968c151aea197c03a8d932cae08bc418888d241e15acb2f965b8cd2596ab2fc3d3079a0b44b2ecd55078e0f342198cff08462aeab2dc7910ed95966301876cacaf096c6c9824d1a5a1e4c15982b71b1e595633486feaca71e4c3c88201088e192430f44518c5613842284c1584b6093412b87930b7216cc2db8201089258dc60a8d930e82593e3238562982b096c1268257089235543c98791079a0f44100875b06ea305430f86470efa3642b25c2b30dfd4c4615b869926213056696834107a60f3433582d11b1e0adc60a8475014e30645ab8571034e33949f38ccaac6f11246968d550f260f4c2dc87910b660f341e882010c9212cc3a0861f1b260dd4335834105a2363c15b8c14a4231e4c2dc85b3040258dc22492110c921d04b1f52118f26592c6928d4f0ca64d2c9b88d590e024842b25c4490f2616e43c885b30402592c3a0861f0cd6593cb28c7811add593e9a587811b4559366cb934b1ad1592e32186472c8a194cb24c7871a6559162c587871b3158deb1b96450f16591c3c9878f1aa2353c31393711d961c0438891551aa635846ab87bf05861b52b23c6510ca634a2b22c7930f22080422386490c3e19a4b1f56439a4a59063c08d34ac7f1e2cb1ec77f1abd58deb1b963b8f163542b1bd6370f163562b1bc6510e164d2c33f86232c6e1e2c6a75637ac6e228c3c596399aae4c9c6a956378f1634929aec2b726b958d68ed881526a234c44048d28a733189c3128d6c8a77138431693990a752d3e32f826f169e4f62298d4b509c214c2afbc3eb2bed58ce03d82510159206e40d93d8ac6301d497652e3a5c60b92b17c28b23b158b603682b525d958ae03d8051049a02b2b14c64521dd589eb138b230d662c32b13c6b10d5e2c3ab12c6610cda) (ReplayFast.packedGroup 6 0x1e3c19282151b32326c28186dc99db22f4190865300ce08c49a888c52ca619a495f9375056650b466988c723b659a2669c0672c1a0cec65c8d89193a1c5404980970076061c66983230652003c9c988c723b6483c2b5814919da01fc740542d8ca61e443c787e306f6476c466920f02061c0433f87650c4a40c46d352bfaca619a433587910f1e35f43bc8d7b20630c94ac248c580ce0cf445e93512ca64dd41598653118a231c466837b2c1a40c43358669257e32bc6be8c91252e02f4a168ce0a57f594c45e865326a2019c19e88c5118e23341bd960d206219a48ed823106760c84907856b0ca607dc523836d19da334c65c807f25d540c68ed8649196e326440380bd1af2222c0fb807f19d12316033833d2ca6192445e832104b211443c987910f1e278c46286691b2e13f436e8785286e280eac28da0918b278c033833d2ca6280c33588c49407594c33a93c51b2d278e3889392918b594c9ba82b30cea040c38087290e464e4c6cf48bd8642096422882011a8231dc69689e31406527c223805f2ca6192c33586691aea364c45e8ce52c9e20c44628cb320624afab27c88d06d9527e190825908a231dc6b3803f1406278c69692bf10620decb0452bf80ce1e4c95f8d930cba08bc11882b30dfe19ac6ba9669267b223c3f69608a57f1e4c3c8866922a21bfc19d82b30455280e50189e3064209642288c771a5a019c6a08d8f067a20c41bd89831ace4ad601f9608930734b40338d411b1e0cf4418837b2c1a325402b888d0cb208042238649100e35d48c8851503ee32cc67290311305280e4f1832104b2114463b8d2d00ce35046c08a031b1e0cf43868831258e0dec13f8093007e00ec6b38ccb1f1b0c8c8d04a03864209642288d8113c634b45018f8d0cd611fcb2984cc9f1b09642288d75256a594c08d8f8d1b254ad612c8d7508a231dc6c082010c2219a46c988bd19ca3e3402f91e5206301fc01c803b192a40c46654f8d9aea31dc6c08d67007e4792501cd2d1a821e4c1e983cd059e32cc37f8fc30cd635d24f1c32104b2114463b89e30946359a500c79307a60f34335847f059e1bfa4f1c32104b2114463b89e313d7125c6ba49e3aca60c8412c8d2d08a231dc6a084730cd646846c78323199600ec27c819d19fd260e69680671a82363c95f833c88e709fcb2980671a8219ac6c78473192a0a946c689718e0e4b1a239d6530cd6363c13f80671a820f4c1e380cb055a4b1c9e2870d1b010c86190845104cd0c8623989e30b660f341e885b7040218f4a9183210d06198c342866106ea25c42c1964b130630f44eec7611b55260e3b18daa92e30f441e68375040218f4a9185b30b6e125c6be85832c9d0c86100863d2a4611cc4f18a0308a21e4c3c896530c3e260c6b1803f0642121424f8d730d1a1cc46bf43219a5234f40a0879113ba1d6c3b6876f02ee05ac19d81af064225c49f587d18baa1f424eecd2900ce35f495f92f493070f341e889dd007e12344c1837513d60f441e683751fc63e34345876314013e36b258d3693d70f4c1e68d4b1a6a197c7c6868b293e0b446d182b726ba1b9c4f54f8d8d1a28041c58f8d1b560adc3928da2930727742468791078e0f343c7876d0ede15ac0b5833b183606bc4c1868b2c9234da60dd33d241d27763c88d270cbe27746b7876d0ede15ac19d8c15236a4ad499849dd9a4e197c97a8831111a01a43b08d7108e2592c24987311ac911ceb3089e308a2080463b863d2a4631cc239965313ba31c2239cc6b0cbe01d463683d3079a0f4434186630cc20dd463f82d118f648741a082b71062306cb23888d0ad61b9c23949dd889e548c6398c6b0f261e4430f89dd18fe305408dc65f00ea1e443b6811b0edd27766368c6b0f260f341e8875b06820dd4b3b8a0113ba1a2cb2d567798e612142438c750d1a1cc464055238f261e442249522990700e401d8c82aceb1e1c63e56738cd231eab38c78118fd59beb298649088e1e4c2dc85b304021d0433587811b461c0c00749e393c6353cb2996611aaa1a0cb33d64b1ac1278e228826708a231bcb338d51091a34941e983cd040218f469c89e30d061a1433082d11ab20adc9ae966b8dce308a4f1cd391a4a1e4c1e98791079a187cb3582d11ab20adc9ae89e30dce1a2c4f5566ba93e1c946b049dd87a60f3437082b705a21d8c4ee56678f261e4410084492cc2355431e9522acc3114433b8266acbb139c8ef565b8dea31ea94cc499094a358a501c3d1079a0dcc22885b30b6e099c39a8a030d061984332858d2532592c6d552998f064a62b27c3d3079a0b4469e8d291af20d0415b96478ec2306294cc3d3079a0b441e883731a72349466e8d511ab20d2c2b99298ac8735c42468c80940708041e883cd06e61144133863d0e6a1e4c3c896530c3e099c2d985b7089216341e883cd06e6591cb21964f140631fc6be848d1add280e501834106963372b27cc6b1a521234693564788920f441e68373090a1a2cb23964b1a6e16cc2db84490b1a36ac1a08a038ec2280ab25c3c7079a1e3cb24c4330f81591e6928cdd1aa222f46af56438b6616dc224858d07a20f341b98a01144e1d9c6af8d35067e33b260acc1518e2125c6b14c158912128c63947358f225202228c24d04ae11442428c150e6a17fc1e883cd06e616cc2db85850ee158ee24a8d50ac6f)))) (q (q (ReplayFast.packedGroup 6 0x31f291fc0151d4219241e983c7278a304a2c5c4a10b150cb663d8c6b07a60f34168832d18d935b600a95ac989b0ae45fd458b802a11442518c77090a56b2228c2010c7a548a196c2b717910c860e98cfe802b00541968485253a0cb41908015049e114463984ad1ae90cb66b68015049e0c846268d750b1635cc69e824b1aa20cb491f8d7925d64d2a91fc7930cda1bd43948d7e989b005410091f50c8e313474051efac4233fa818c78b1ab71e146ad4d6d989a0c8400a824b049e08046b18d4f1ace47d43238d6c989b0c8400a824b049e0804324965323ea28763388d512cda35d22c5c321002a092c12782012062191c8fa8d511aea162c6b196530ce259b22c5c201002a40c432391f50642162c6bb824f1aea0cb41258d510f261e3c50e84df09c61b741528c90943b189c01f91df11061fb495f458b802a093c19082012062191c8fa8d751a7a1c5429084510f2616e43c886a70b1614142638d6309c22874626920d0e65162e196801506420804818864723ea34f41278d7504963544b29864b25d6162a818c015049e114481886732ca614843398089099a460a818d1ef0d4e40c41968321002a092c1278d511aea34f49759644a3df0c8400a824b040247bc95a8649247d4bae466837b257f025c0d48cfaa56b47bc818832d002a092c95a86431aae35a46a196451176232295ad1ef064200541258201247f58dc8fac7930f221124aeb51ef8642005412787930f2208046ba8d8d089219cc321861ea063192cb298e809adb1e1c6b64f8d8f16356a740c5b70ac50cb619080150496093c22887930f22080463b8c6f18e6112433990310c3d0c8619084511f1a31c47408015049e31dc328824b18de1e443c7878718fa3204ac2832d2c96318c3809384a063191cb3a4fd98cda1e4c28886ff059a31827c6c015049e11441908c77049631bcb2986712ce13a0600a824f08a20c8424a8c768643125c1904453a3ea11b2190c015049e092c1908d5508a6191c699c7891b21114e00a824f04960c846aa806908ce1e442d985b71a66359c2298d910efa47046c94453807e0054127824b1aaa1e4c3c8878f2b0a08541968ccb034602543f2883d2c2a114c6c684df0db934ce00a824f04963554b298d158ce21e0c6c943218f160c8222ac7150e123512190c0150642594c338824b2c790c8624c865100d2005412584551a9e345419093709a2b00fc7ec44558542115245dc83d23dd11560d784990ca2115445d933086530cb419448bb8ad6005424c88bb19be594465fc7910ce20dc43bb48bb8ad61e4445d923f1add22f63c8923e86431c04b33401588a222f400a8c6b0642349c65f82a11a5132fe22487930b7216cc100877f1a6a1d043238e808643005419088bd197e34a4501c5b3088e080432487930b721d0469a8a030ef234ca65fd65300be114400a8c6b0642348c45e825908ce01a465f84cb1a561c542d5850f1a6219a43bf8d34997f005445e845118d6345401d8cbf0ac23a063c28d329a2b005419088bd1a461144635965304b21e443c787ff1a5e13f43c293171a6650dcac24c9b8f2252b24f1c7930f1e1c0438a871118ea4f7c63c4323894e31d200ac451002a22f419188c58f0a31f2191ca03064100561908a03117a0c8c40a88c7002a12641908d15118a278c418837b00ce583432987930f1e4e6433f87011d021de464d8f8d1b313a0645e8323102a231c00a84990ca619fc380806706423454462890b13c620c41bd960d111a483c2b58e8120621dc433483992c9a0ca464c50318f261e3c0078c9d1f1b0a94a694e818f261bd408d8da29a2b22f41908a031a2a0c8445e832310620dec40a88c7002a126450180672c1a278c3c28c9b1d020ca46cc401586462054463882b107a22f432983210f221e3c7c680152062369eb298649088e1e4c2dc85b3040236843128d7b0e821dfc6d34f8d9f1a00565019399002a1e146b651ef8c4e005625280149f1b1e443c79031256a3e348f784af1a794ad69e287851af547be7c68485095e278c6bb4f8d8c920f4c1e385b711de159c1568f8c9b433684255867f0e2a595a6d0c7930b7216cc6b98d870e8247ba191c8bd095a0c8a663cd3f26a20cf46c28d7308fe32c2191c3210f221e3c8188321117a0c8c4628da1119a0dec95a8067064222f419188c5119a0dec46391db067a4d44329823106764dd41598d6b195a4afc94b8cdf00fe4e4c6b1920f0ad64bac049803b198d4e4e3c99662a57f35ac3c996551add36869cc8067067a194c118833b26ea0acc33f87011b421de495f803f199f582466787e4a57f1e446b791511ad536860818da09a2b1e146a34cd39192333e41e801494071e443c79030864722f41908323118b1e443c787852062351a191c067117a194c190833d118a334c6c2871514060c941918da1199e189401d8ced8cfe3454b044a0380ce0cf49a88cb70c92111c329823106761e4c2dc85b30402280c6d187411af24ae4b06809719320ca46cb9393118e476c907814919d201fc67652b98fc6476c95c920e9407019c19e87910f1e1de45014ced80ce0ca405e8d9723364e4c08688cd199e0dec9a44cd3918a22f49a8965326ea0acc329806704620c843c8878f0cd24afca16960d19a633b44f187791d02527c19495851935527e3c8878f2b0a3662740c6490f26) (q (ReplayFast.packedGroup 6 0x143c6a685330bba1efa16cc2ad08f6594c10e801505b219d43f38d431a82088c3308c8b1f4635123f3c21d08f6594c16c8675055a00543f386610cd236346968d9304462fcc8f247e78fce0ab423d9653002a08744518d971b1e30ee11186631876368c01c91e48ceb0f4c1e68c6d18d631dc33082d118f6143c15b8c210d02309a16cc21d05b219d46368c6b114631ea33ac67708ce11ecb298675055a005410e80690fce320c04980391876088c9cf8d4299071f8cb0892b89877322c4518c988fcf0ab400a8d2f1a62088c7d18c8885b319dc156847b2ca6005433482d90fce34bc69a822317e64d1a3f3c47b2ca619a41568bf5295a08743f3960897eb19dc23d8649002a00ec5f98223001e33343c082f11aad1f9e23d96530cd20054750827f043a1f8c3f3881523b621148da8151241e0bac15983890eca50b46af4bf388f6192400a803919060bc464642d988f6594c3348015086231fc3c08c6f064a4ad2156c52108f6594c324801504021a9c5fa8c3b055a31dc3878bf305b231ca5f9cc6d07a60f348fa866b18d61ccc63d82d1257d0b6623d821d2ca62fd461d82ad18ee1c3c311864b08ce0b646358c9d0cd219fc63f93e7118d0b6661d8bf5055a31dc387801508f61a9c2908649088e1e4c3c8920d0e6631ec2878bf2855b30ec00a847b1d421a9c1e983c7055a594c10e944705b219b48cd949f0e0232dc6578d751a7a34a4311962c996f0b6400a847b1d421a9c1e983c7055a466ca4f87012ca619a43368c3b0c96087465b8511194e32e465980750c4619fc46391db257532de00a8a9685b3005423d8ea10d4e0f4c1e382ad18761484b26873305b2466c65b8b14a337005423d843100be111c1e885b70402466a16cd44705b235e2a23c01508f612ccad642d99876148435387332c9a005423d8ea107a60f1c15682d917e54a7e21d964e85b311ec16c84b3002a10c402f844707a216dc1008513195e466e03b80bd244a02a48cd8161288e045a16cc0152b5a0b6261dc01508f63a8435383d3078e0ab45fa96530c96017c10e85b3079a0f4433b84510cc2198c333965b05a2327425f93bd01ae02b4ad5964500f24a6c0f4837d1876575c65bc5110a1e32da61dcc4f187651f45d94c9d98e631b463d8c6b0d32143c15b929f23212fd6353965117e9323664a8c9d0f023232b28c52108f6594cb2884510cd61ccab28c01508f6594c10e96510d022a4ab28c01508f63a841e9808d0a42132ca0e8fb097eb0234290801508f63a8413f96532ca211ccb2d8bf50996595a5fac5b30b6e198433186670b062fd4b2e8cd91a7a352c287856d18b559762d985b70b0634a4287939918b52fd62d985b70b0635e46d1856d17e9596e38987051a8219846a25657843a00545f456518e1e005454e564f85e2159ab26c70f0e0a363ab22d42f050933b6329871519d958f615b8f8aac6f4a74697539385664e4ab06c1230395575e16c8d78a77701e49dd558580ce4bb216cc0510dc2087400a83d3079a58aca288d29195e0b6415e8abcaaa30adc9ba4be597ca1b84376929d05a22f2a7c5c0671f15280694e8a00a9a74fbc67a54ad8efe352aa54d1130151527e3c983d3079a1bd4081866d059d50de3c9878f2aa14fb6037851126ed4f9e8ed88152cd246d29efcd8d272e003a9e2c0452cb94e7e4518d96a73315b469a5331867615ac9f3532b80d200ec0d18094a62f588468452ebac4233d294cc7ff001d47b63c891d38ce24caa178c05b05e133a616187be949b29343738a4099571dec6a3447b8b6e11ec2b14c5992d61ab44a74c158dda1ba4629458b856e2f2a23dc015048652a210ec4850b16087423d8fb1182911ee23d821d0b16121400a8ce90d2a316414c8caa99d308742c58c1499bf1cc43e041918cc2064266cc06712e132ae6508c73095235ca650c497091e31d262cc0150b72316475085070e5a142a62cc3d3078e4fb223dc47b043a162c4f5c9eb18ed11ee2c5821d18b2121423d8fb098b34a64639848b18e111ee86a8015078e072c09e847a975b56645348af503d62a0a1a1d1ed18ea12646b9421d8b160054028821d2a2610c41a18ce71ae90d0e00a821d08620f3497580770b6601e40f4807b09120d0c66f4ba38a222b021a1c3cd07a60b3c6938cad1a7633e415a8ba2843b087400a8485016108761e692eb00ee01e403d80290b161e4c1e9879107a2080410e8caf1a5233841a18d750c7a187c1678d3d0cc60ad41be8d7d06962ae21a1d2eb00f2162c670807b1a5200541e683d106860dfc19f8373151d087624a821c8687162c2db963b08764e7a10ed2eb079a01dc2d9807903d201ec2c5801507a60f442db82cf043a474c331866106fa163462c83431a8a32a46918bad19b50d0e1e683d106fa16cc0f4834319b233a465082b50a2a2f321a1c343194e32ac98b8cb886874cc46928d351a6215cc1a182b918314cc65d68d591b464c5e2b98e3298b30b1c62c51d3879a16cc0f48cb319ca474c67f421d879a0f4c975807700f60b3c01480150f261e44100861f0c7a08746a091432b294bae0288485002a02b2348c72d0d2148fe19f842317b535b61e381ca8b1712142c58d6d247d4afe15b8bd08b17162c22884ad1ace11ce22882010c9247d4696801508e63a8291fc58b18e212142288c77094e48fc63a52b58ef2) (ReplayFast.packedGroup 6 0x186c489876121ca54947ae413988ae11242238c831eaa3d2478b85310a2604e4a198f570efe489c71189a2827318d4380872b1e6a3d6414584e1296a1a6409c45318e02177451085311abd320e2258447089a3684641850f0b76175c30d8a410ec23d426d0c4570896113451880051b42288491385150b76268c2eb8e230ada289a6d0c635089200a422384c30e563cdc7b192e51c32254c28a924d1c8528c622584470a1e28846af86a709c214145184d5f8892112c223844d0b76175c261861b14821cac3b0800e9ab711ec2d985e888f7115c4a386170c2214f42a1847b147228c46af86f50dce340a23dc7950a7a185c30485430daa356c22386b30d5a275452183f31abe0f4c23d82a89abf150c30b86110dea1124014844b089a00bc6bd85bb1ebe3df42ec851501fa39226adcf791a0235ea22bcd5b08ae112467d848b090e355c67f44579abe356c6bd84490936355c22b4d7b889611342f285ba9abf356c22484891ebd356e6418449088e123c7a44d57890a184430484491aae3d546998f5e9aaf122424286110c12111c7a98f4b1a671cc43464d15890a1844304868c999f1124223906b0942421483d84850c12050a61fcc3f0892111c6674ce1894a5252667cccf1bda123c6f74ccf893612246fb4c3f894630fa666c2f307da3f82664d0e31b3532e64748716996f11240148021088e150c26284c30d1602a264ec41903c9320e64e8c83088e179467c9126993b111c7a5461b8c22186c3b64c8d8802109a641c4471ea530fe22484470952125c835481f8c4e129466746b78c5e207a1adc35b263117ee13785fb0d6d30ee1a082b70459304e03d887a943b019450e4bf5902a476c9ed823097e701a401e9202948f18a433f4a1d807a065c04a4a038c5e234c8c786b5041a1e54180875890ff4f34186887e830306d40c049e387d223aa4c1c3e30d5e16fc3ce48cb8a02423a3f3c4e326d51e0631693c48e831d0476185711eb91d062b7856d1d8d15169d4856488e718bcb17445788ae3d8424a8f5488af129c2478f5688a318a476542d989fa156c39787a1224a17942a242418d3648c436a421d88ae0056120821d08f6594c00a843108a2354c1928d870f0a1dec16c44518f061e2c16ccd890cc6360210ec01508f6192475083d3078e0b6423d8451002a10c419282432ca6087425e84bb095e1e0423d84bb097a1d04b29821d0f1e11cc3c1878b0f7e1ca46c98c770ce2260a3a0c015043a11ec218845104860c943a08fb10a8612bc25d84bd2ca60f1c1e6878f0f0259242394781998a35546378d512c7e19c46928c83148d1d062d98675858617aa32dcd6108e71e2c6ca4451802a11ec32485b72c9e11ec22884bb08e6356c6aa447388f6114425d8d330f0e3e32228c01508f60f1c3248ea107a60b669e18c12848311ecb2984510ce219a433782d90482087423945338f16355a239c78b1a7234946a888a31ab1114612082d92c7d0cce259939c865b35e42b68da2855b34f42b68d4a84830904156847b002a10c47508333097e3634959824108f60ccc25f8d41288e35d4b29821d065a3552199c241288e0ab423d9653002a10c4750821d079a0f447d882d9066635dc6ba8d3d1aa21b3c33086630cce35e46be83751a521c341a08c3e86670ccc09b80b086670f1c2d983d10b6e0ccc22886630d2a160c36793df0f06355a228cd551a820cb61968d151a590cb67f188a31b2619a46c742d988f6090400a86490b6e4a7a120c47b0c92005416c832d05e21144120847308f6594c325821d1aea33243308667007634f46bc963d1a510906228801508f6192419682f108620c9416c85212ca6192c750827f088e08743c98791040214cc6bd8cc90c4a00ec69e871519da368469488cb119a4834422837b1af20b9c9698fa5056632bc6708361048114ce100847b0c9247d41968a0308f6594c00a843108a2080432485b3088e1e4c2dc8741065a0c9416c82ad0a42192c10e806717ea024c1bd88cd1b4d114600a847b08620cb419282d918e631f4228878518ed0cb616c847b2ca6192422380150f2616e42d983cd07a208042998c7318de47d43a0866b18d60dd463f8341065914ce16c847b2ca614cc3338673143914ce16c801508f63a8413f96530a6611cc6ba8d3d1a521984033961d1af114ce16c82ad08f6594c325821d002a14cc111865b192234f46a88d2900723e2c3c082b71afa19a46bc465b8cee11ecb29864b002a3a8413f8649088e08743c985b90b6608043a0866b08aa2fcc32d8d391ab258f4692465bac82019c3c08d4b258e368a299c01508f63a8413f96531aee350c6ab8d2f0cd659bc03392c71b2d0b66233852108f6594c32484470f261e4416c8667241a14cc265801508f63a842908fb10cb6087433a845517d119d615680151b1a363c1118fa3192914ce23385210f2611ec22387910c920b6490696530cce0ab400a8ea118f231dc63d84550a1e2c5436784cb1f610b6623d96530c920b642998c6d13c61c3463b866118f514ce16c8701055a11ecb29821d002a14cc38a870d0cea363c6cb8c3b1a6119d623d96530c96087400a86611b1a34b41118c95007248147c5453380d20b6438082ad08f6594c00a821d1a86348c11194371916137c01c85331a82115404987e3102a57fc08145339a461c043c786611a8a))) (q (ReplayFast.packedGroup 6 0x1b9c82d413992ca25ac4a986170c221bd409c83170c121b54373887b0bca060422b912690f7316485e4457802a0f4c3738d97055221ea18bc1390c220084304853d0d1904e630b86110dea1824913845702721b544a984490dce316485290930a223a1209cc6170c121d5486a86d68043153409c80210892111c261831712ca14f44a0894f12d6254c1ee91c711f6438ca7e4317827225944a986e70272185c22384490986184437a878f0a42132401082eb0052112c226802f126a16ec6bd85c30bae176485a909901fa194474589410892426462390bf023a1a9c7848e8f062d24d66bd8f7c8273153422484470a86130a010c021027202ca43dc87b14721acc4ea487b8d5a1abc4e641398f76008409c818108660f346bd4181878e35ea09cc2eb0892111c2618a2f0272489c14240338a7a251a010c37f089200cc0148021088e15342648a4901520e841cd887b0302175cae3487bac3e21ec4ac8921127624d4494c2ef2a2921ee224844d0bae16122a6c94705d724a42a684850c221824175887b1a290bae1758489088e125450589291ace35ec6af49299252166c2cf898a9253478c2a648cb8e021a322a5d0291f3a0a44713453b8a021b62175c53b05d6121430486110d26095412d8a0b0d1a1c9c39687310e02232c2a58449088e3f24b0b960121323ff41458a43056e4b8a465ca0b05d6121430886090892111c346873120e50bae2a58a0b088e11241758d631196166c5098d7b20e5232e1758449088e008424280290a7602ac056906d074e1e2c64142eb8a76121401480210156112425082eb1f9a12842a5853b090a1824010962b1196089c4a08449204e40040108029015a0f948a49245089200a401780fb1cee0ad449748cb889212848139001004200a4242853b015a15341f3914908ae39dc15a892f101710448f5454d8a962502175c54b128211242508a4d20a2289c80080211416409c0258635005e0bac2a6827f0516232c070454d8042012c31a802f27b22094440854d01c2137c22c454d8c2200a4867880b22f10bae224853b090a00848138029015a0824505854b1c560a2474a88210fea211449482eb05560f9c38082a7229215347ef84df261239da526c53b149306dc6994a278452082429d8485005200841bf82610159282e2248a0b187e1224250849b2109282e29d8485089200a401084471492122424d8a0b04b6097451396030156293472f81331d612936242853b0a962924244849b1416096c5138449204a111c12a8fff0c22182441088450d1a41ec66787010e56422484382b705160b92524c4850c2218243498449088e2924835854b0a76121412e901d1e9229342f090711282257c38692cf12c93456967868c949b18244a0814301652926224844720f6121430886090d26111c2478d150e5641dc39290790e0214ec80f854b04b609545138ffb051647ca2a5cda1091e152c5248c3f088e1124242853b1aa2580c80f84231aad29266d084950a96356c2238a4d1ace35ec5248da7190529362428a4d1ab5369e7a6842320413686223854b0892356c6b18da11af6369c8238a498a7612140148021015606dc5244da7888e152c2248f49084640726d0c4470a961124242853b187e40746a8904708463d226a8c6110c1236822a5c4890942126c29d8485089200a401080ad1b4e152c842825d209d152e0108485005214ec05584a10912356c224854b190635d40db8d7b149316542cd8a488a97008401484850a7602b4224825d0e6235442a54da79ab61224250849b1c3212142248da70846409c69e87310a9538662248d571ead369e7aa84232049368612e869290f714ec12e887a9ab736846af8d5b10f7121429d802910f6184422392850ad1368629d8d5b04ba357e2238da09ab711242238d5b1abe108cb0b4da19b42122424a907e9b4311242239073094242426afc4491ebe111c2448f529ab7112422396049a67111c22685649493111c9568a489907111c6418489092a412a641c449088e41442509046987f11242238c3f20da129c8354c3f892a123c83a4a4d8c2218246994a4385164f62520c5d90b7528c620c92868a9b185c30486d50f1e1532066c0b7051203322a6c54d1af63b7a2a5cd7b0a95289e224844725020012505c4850c221824349453b888e112429d880d090a1844304868d088e112429d8c3f101a1cc4b09480d892e12b4251906c8a7730fc29d880d0e6211242238a0b1443122424a8df08a771824308848508922884244853a944318243088485088e11246f684950d1a37c2505cded134712846fc480d8892111cb09453b89421a346fc45318b921014406447b8f2a1efa09cc47b027214c430b86110bd2489c37a85d70c36268c29d8f7b0a1e290c3868f3e9347185c30886f508923d6c4d1851308ae39024d1c44914861c3479a453b8a7615b4520453b8a22143c22b8e448a63185c30884491eaa17a437a85d71eca186c7b4856d1499115e014944c827311ec2f78d5b08f6115c224844b088e11343de81390a6216ec2eb8a270c361d847a88f6914623d7209cc47b1ab604e430484490042111c26284c30d1608940148021295104e63de870108ae17742248447027214c4261872b0e4a3d947a78f731e3e012c29d453188ae1124225844d1416489c20085bb1346170c2eb90f7144e) (q (ReplayFast.packedGroup 6 0x2ee2079c5b30b6e08b2017c4351b2a042c07985b30b6e00bc116c73524561882017c10b0b6616dc2c18dab0cb600bc21a8d95021635fc07988b319de36ac1e683d1092e08b46408d3706fa09741a58bde916700bc21a8d95021635fc0798fbf1a6e1d8c8da882b231e125c64f8c808cb710d46ca856b13ba18863c8858b8cc61db2017c6210ad600bc69b88bd13b900be21a8d950c42162c6d286610ad61e44017458b8cb61b8411483d3079a3534168858a8cb700843708229086a36540858d7f0f260f4c3c883cd1a9a0b4415b935d13c21b9ca438c228c4310d46ca810b1afe03cc45986211b4a195c32d888f26a62d1c69b8075067a35325a3c5b30b6e2d1a32dd20f08e234dc0398fbf19dd188601088b3086a36540858d7f01e6005469087930f2216cc2db86610cb626ec30f86210c7635c447a8887241e34dc5a3cfbf23da163247ac83d168d196e00a865b1a4122ce21a8d95021635fc07980151a422f9c32dc25304ba34dc640920f007a4cf221ac43501e647b469b810b1afe22cc6d28495002a3484314865a9167042c6bf87910b6616dc4598d37238210d2459c435092a357a32dd3411a990dc63b18c0286830adc699410b821636ac2d983cd07a216dc1a08d7106e233bc2c38571090234dc1be834b187a12842518d9500c232021b8c10b1b561dfc7d58d948683042c1a0866506e110d63bf8daa86e30dc46d54341821636ac1a083718efe36521a0c7930f2218ec90b9182821716cc1e688db262e042c6ca866f26be1e4c3c8807d242e320431d84a31ae1042e337810b1e323202085c8db19de03cc00a8d21007a01940cc84ad012a1f8c40a91ed193634dc19d953481e703cc6b0865b0e6a0d02079c65b086a080c1b88d7f23ea358400a8d210216320401e86390c7636a46b880f3104a220495b4371804210d4101810b1ac20054690879307a61e441e383d106e23654333861f0c7218ec31b95bd1b52590c6cf8d4d05520c2c1458bfe86e3119c21a87910b660f341e885b706e247041bb4371886a0dc490844358676358400a8d21021632041e683d11a6e0dd41b988db1afe46d4418837b2645042e6b083d30b660f341e885b71a9a042c03b807b00fa01e465d82cf1a6e35fc6778373056a0cfc5e48dab0b1a15cc60c410b821634dc94e87910b6616dc21a91c10b0510d66bf822d086a358465f8340886b16cc1e69316845b008410187930f2212542448d951ae2199c31d861e821735840858cef045a35fc45988f51056463c64f422d879a0f441148373193633bc11480151ac216cc2db8dab0b0e15c491682611c65042e6b0810b11b60d02085cd611a9a08b4415918f04520f1c1e6843507a635fc61d810b1b4a0b4415b8c9f183a108c6844c9f802a348424784950912362c6ca8d7105324c9c64f820f1b3d2f2600a879117925204a3b4c3b9ac20d063c18daa821719a408d8669091e12542448d8b1b2a042c6b8422d8f2608b46bf807502a20cf490e82b31b4a59546d5422d91b636ac32e8341187608b49c98da49b43013c03c8d7b836202aa6afc6690235044608893bf2255356e1c689209aaf153c2b14d51839e15942b380590c8a13ec2324a038516280a699c28926fd345668a8ec11b96062c74b4d15a3aa36e40c48dc09677333c59f838f1675333e1c8839317a9007600e9278997304c47f04cb79b36439c8a54693871e1a4a48dcf6512363d52641c3d9190500a687590e31fba00a48174c83871a109a62cc5d90bd9284e0718a12987f037c38d4c058b8e3f42526c40b2c4529267348ff520812906208915c9473289c7334a2fa186403415b9042944f3fcc15e903e94273cac71f495f881a4fca433c40b10cd06060da858880430604010491b8a2a390a010c91b004216744af4a0b8736453a4eac6b11e09273631692e493170054002828b1a7d24ee1e9893a92d712442558dec92cb103c90d4959a29a42ea4a9c39d219d251e6fa89471bf9253e14586b88dbf1b7c87b494987fe57d24a3c48b1c0d25061138262927700541544935802a0f4c1e382a8925f0f748e34921abb643b495e48b98b7e0f743d4487b893237ba41fc89511711d5623485168d2713c4213461b8a4a178a30bc6cb217d18463b1800e8c1300544a4454d84b61a4a22bc3f7217e5174366940687770e3c3a583dd22ca3e4448383bb2841113613680ed107d112e29390a688931b34a004447a22e4af2175c40105d50c5e1fb81ce85d70f64a969530830311342238c4282730f747db403387ba51a2017c76d13b900a60a0875b0b110086010854d088e11346218cb6804304e43c781811af6254c175818100662594017802902720c5c07e85210f1e008433b86170c22112c22685bb0dea175c3738449128253f485f89110d4e32e2224c95912ca1b9c18b89210042185c304844923f657dc36c9397247224bc0768e790ada3a2218bc78f08961134520418185d611242238181098a251a0c0c2eb128e185c30881390dea06043aa844b005e1b4c18b802104aa00a491380fd05a611343c785bb0bae029c2f787bb1282246c4ac892122d607ac602431780421844304868e8303185c30881390dea1e3c01086090892112c223844d0d1a1a3c262825d04aa16ec2eb861b12ca254c175844903020c5c373908921563f8c802418183020c5e293894e8303) (ReplayFast.packedGroup 6 0x4b120fec01507a60f1c1539207127507ee079801503fa345c6c08d670c6a07ec13f82ad18ee127c9d18bf300ce35d494e8d2c855b0f4c1e38015054e09fc68b86350096193c69691d9103a2094440832d1aea0ab40db8ccb093649da196d1db090e48547528cb2855b0134116c07d015507ee07981fd1ace360424d81fa84230f4c1e6847f05a219cc8d241fb81e607f46b380151a2e18d402581fb0f261e443c785b7045a1b7426f8fa911061f5410883010eb2158a116c5b7256107f60fd802f002a07f40028d650c6a0ab46c292af04590ab66b28015000a1e4c3c78721055a31d4252868704fe1b6c85494dd09be0acc6c38fa910f220549ba832c8d0f12943908015000a012c3c9878f0d7222c426f881d04821b5440a82b30c7e4dd4283cd87065b1de434342ad855a1e4c1e6878f02061aa430592a722c21b5423f827f09be46ac35c42ad802a0f4c2dc83c70f1e141a0fec1fb005e00541e985b9078e1e3c38a81fd093a0ab4196872114521aa4283c50726c91aa6354949f0e6b008402683d10b6e02f492d80aa8d5301dca4f432d893a0cb42d98d030bd21784580432d865a193424e8715002a1aa43c28d1c8d5300543c8878f0c7e1d64193938519790cb6326849d0e2a0cb2300c6a918f50ab601780f303f607f424e8793055a180435491e718f51aa600a8c690c4e08b2300c02f03f607f424e86270e2a005430090f30e42346c669934a8c0300bc07982ad093a1c5458187150536127431387210c0208b6116934a8c034a746bc42ad893a1c5400a83d3079a098c1568d0b18d62fa414d87211a522f9469842ad893a189c38a801507a60f345f4872105a22f2c15b8d1b18f6012c67641fd8e2a00546888629055a0a2464781fd1a4e1804638865d895600f467646019a4e00546888629078e0134957962d195a01dc05581b7039507f600a8d11055a0a2464781fd0c9e31c20fec0151a221c5414d81fc855b005468886290e2a0ab463884ab007a33b414d81fd1a4d0ab61e983c7002a0ab41538d110c521c542d983cd009a18046b5864f1a4e4f8c6b1807d015606d4957962119f1193e02696328c030f4c1e38015054e013439081032c661802310c0ab2b02490a300cd27002a344431483d3079a0acc167847f1ac646acb1842ad8e2a1e4c1e983cd055a31c430091ab0c4219ac390847f178a1bdc12882ce8c434a746b583d3079a349c16882b7154118061e983cd181a2ef439082511ad6349c16882b717f10ab600a8d11095600f460688b10e42463c6b588c90c9a291a0fdc0f3002a0f4c2dc83c70f1e0aa428282ad1aca34446b38d690e2a07ec317828b0cba303c60389c9177a1aa42728c8f0c42098c63891ed007a35bc458864f0eba1802310c2510c41197632e86031ace359425591ab1e3231c232ecd67255e00846b380151a2235a4145862f1aca1c542dc850507a60f1c15487930f22301c60689c7177a1394399861f2c4a323c9068621a512349cb168cac855b03cc15685b90a0a00541e983c705521974310864f0ca64abc34384e1180e0a2c68f91ed1a151a1e6c491ed1a55197600a83d3078e0aa40798d171b020a2c270849b180d18862dc8505255e005421a800509c22bea21ac7110c5a012c14588ae855b00546c18d191b1a1c5431a849d055a193c329800f23da34ba196c635055b4dc4116c8f5119107f694e8d6282170a3c64340f3804203cc33382530f221e4c101861f0c764a1474040f3805e1e4c1e983cd0b6e03cc33281fd02161cc493191010ac507f6332847f0e4a4742085c6650b6e042c97b92850ac5042e00a879307a60f1c2d983cd0f1e097421a82d1055207f40858c7b1b0a365c32d84a90e26271c1168c0c8217042c00a80051a56360c14582b70e0e0ab2085c0150e1a042c6358c6918f20adc14582ad97f62704116410b802a12a40858d2f1a320a3615b865900ce3e24b05410b8e1a16e414695230c761a1c282956702150a3600a89c713c20a2c15b8d0a83fb097400a8d231a7e34346a28c6d1a86196403384a9007a1a643178f8f1952020c916828d11b6352c156876303fa08c44ff882b0eba4bea156c7910f1e0e64a848caa851b0054686803d00ce16cc2db858719b61cd40cc833b233e0252116c6872a45042e00a8d271ad231c46888d6b05163362079c02f0f2608b401780f30216188412e878f0b660f1c1e98793002a10d419683cd05a216dc2c1837f0cba1f0445989dd051a0e841d382ac865b00541e983c7055216dc2d985831a8a31ec196865b092e302a4eec9dd0dda1b9c61549dd984a1ba462d42ad855a11a44ee82b7273127765af8c172a6e3042459cc152cd6308232ec0210b6e16cc2c187930f221cc434186871942187c5118a1f13c21bb419646218b6e16cc2c1801507a60f1c1e686950e4a1cac39882d1055219743108d2b1a6a34c4247850f0ada313a32ec5b70b66160c1568d3f1a8a123c2878c4e8c43188432d82b717962f342348bce8cb7005468d828b1b2d18865e08bbd08d22f0a085c0f3002a0f4c1e383cd1a2634a46be865d02160054689879307a60f1c2d9878f04ba31cc69e803d00ce10d46bb862f0516476440e8815045e0cf41598d790e4a4b0221ac6370e561efc36b86d5054e14042f4422d8e4a487a085c6951a7a1c9439582d11af20aa46bb82b70516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca48aa82a700a653542a342bd855a00e415e929d068211448f68c7f002a31a42d983cd18ce58849f7836108d631ec7ea8c5f06e218049038c7086e300541e983c70552141c1b84451892a31ca1a0c4ad00420d041e685b32c4202149f78203078e50121a0d1ed06810af68f685b3079a0c1415e864f19ce58841a0c77f1a0d0af6128832c855b03cc15e82ad1a450cb60da80b0860b094403d8ea2857b0054114834104c60cb41a08c6d007a019c3298c5d057a0dfc2d983cd19ea12b40d59621012a2d043bf814103660c146614341868212543bf8d3d0bfe352a1a0c341078e16cc1e68cf527de01dc1a1d48303990d062d983cd036a4baa196c0151a190af600a832c8073005401c8451057a0cb63148d0c857b0af40178039065a03cc1a0834308a2348c22a88cd06f6019c00a960b1a191156329965f0cfd0af615e803918d90af62288343005e03cc01c832d0682139400a8d231a7e34346a28ca908aa18a415e806d25d913961e685b325d601dc0da80ab1a4634fc6a28053009a34ec9d08c8a88a303cc01c8d40868703cc01c8d410072129c69f43419a8234fc2538d41002a343469186531a7e1e441a08d3d068646d460d88150ad6231c7ed8a471a961c3c3bc8d430632351a1a1c791067645443b18d4a868316cc1e6847f29a50c8e2568322865b00e40798d41055b1dfc8f68d4a83f7568c436403983f600e490392a085370ae42288ca6807307ec01c80530eba0ab4b19829a855b014c2d983cd2b0202aa14dc6a901e607ec01c829b03fa0f4c1e68285055a0acc16882cf0dc2038c23f8341065a0a2c6c68d771a5e18a438a96308683384c5d542ad81e607ec01c829b0eba1aa402981fd055a0d0c35c834109ca0ad47e18bf9051635da272cd2d1a521c5403785110b550d068c186210cd61ccc1a088b31a610d0e6598ca706861d7a156c2850b720ab4284810b180e340467e84e519091d7e1428cb3194e32c465a8caf0c521c54145807525da2eac65b8c088ebb1aa401c83d30b660f3403d807900ee58840f482cf2222328a35ccd811b0634ac31487112c591aa607981fb00720a6c0fe83d3079a1aa403d807d00ee1ae4167875d056a2a84196828b174635da3aec75d19651aa601781fb0d5200e23aeccb1092232ba35ccd2d1a52124469546a980a61a1c05585b3074e5992343c0530159196e2538d2a8c9f16cc2db92830b0e1202310cd811b1a1c4c1458d2d07a60f3465982cf056a2fec9ab873286874d5c1a0c73306820d0c2288bfb184e196c1458513196911462dc85b30b6e0ad48c94343865a36146268cb0868311543888d82855b16cc1e686208537014c0fe8015000a345c25385b70b7200542d98d17055a4e3c68c8623000a3f941e983cd06820944685962d194a11fc14d87330cb60b4415b8c22868300542d983cd1726588467842ad802a00142488d190c463b2c46391db27da329403b829b021602f4b19888b1a150a6e03b80151a3200142dc89c70e6a142464384e5180d00e60fd81fd01e600bc00a803905360d041a180051fca345c68c8c691a2612ac60686231d962ef439988c704c6476c9f682ad19490d0e00a864f068618a45de826308a22324463918f23b622c4000803d18ea31cc75393771fb231ea228c4511b0635cc388865d8ca2291a228c71508a2291c3af91ed1af9193e6c08d8d18ee35d4317849317e50d0614d81fd0f261e3c32092070dae1b7439083411b0231dc64a8d751f46363a1a0c02106821c0400a87910686271c5de8c090d7a098c3258239148e2fe446486ed231e0c5464c4341802a193a14dc1fd002a1e4c3c783410c82481c36b87010e420a6c327c00518d2344c6438fa31a350a6e1448c9518be0a6c6484341802a0cb428383411a3236346bb871505350d0601085070216016400a828b0e26345c68984ab0c463b2c32880690ffe231c4668ea70b5600ec1bd865b0a2232f404b8ca5017a0ab41318d0b13762fd408f8cd6855b1e4c33682cd0dfd00e60fd80f3005e005401c82ad0a0e0d0468b828b1b19141e00a8c69051631e21a0c02f01e607ec01c82ad065a005425583411a3218a401e8ced2c6d0d0619684ab0e2a0054311828b253a098c6858be92c5a1ccc23f8ca4865b262c6c142ad88ce00541968341000a31d401e82ad11610d06196801503fa00e438a834108fe1ccc5e2929d04c50d0619681fd0a0e4a74630801507a60f3413182cf26f631aa196c32d007200543c98d171b02363463b87130c5e00f48ec8821104a2304422837b05ce0acc1a084df25fe598c6c74341804201641e384650c160d04659808328090d0600a8d17007a018c2548092865b00e40fe85b90a12042c1968d811b1a32542728aaa865b00e408585b90a1207f400a832d0a0e31e462f84e506822efc4e5864523ea098a283c4ab15510d060858aa909562312085c0150682042c68c434185160a2464b432d88ce00540028c7519260c54156c81d102a0ab4695820323ea191428342ad80ce331a01cc1fd002a1e4c3c8878f0c82481c36b86dd0e021c84ae08263055a00e40028c931b0a0d04695403987a60f341688039002a31ac6858d312b9a322201cc0150ca60cb43278c691a36321c25582b700723e2a327c6290512197462f432d977a2ee425582b718f50ab600a8d1718ee32546c78d2d0512) (q (ReplayFast.packedGroup 6 0x843a74305804245b216cc02124450af6010920c855f00848dc429b8042187a01ac0210069084624f94b483d3460c30684dc823701f4467410b80b62e2a057d2010bf900e601e8065012900be01780af0072042c3c885b30b6e4704b1f410ba53a00be0578677007200bc00a83d3078e0f44085826503d20c8c108829b023612b46348c7d094231c4322856105b223bc1978c6318f2317c157830905222eea14dc4ad18dd08462568c6a823700541e883c70e920cc433b8265079a12b4634830b092a046c63988db06e6319419f8bd283d302bc01c801502161e3c01783c7079a0f44b1f9031042207a4b2442118ac20cbc92941e98e021e2cb1f80151a1e34e46378d251a9e18a4ac2865300ce4f7421a82b31ab24b7c299410b80720054057867704c200bc14d8305061a4c0403c83cd078e10cc15e810b0f160842085c01507a20f1c19783cd0f1e16dc5ed8bd506ea07a408542bd878e00541e88039065e0f3421980af06420af45ea43218712084669c84a7094208447518d52861b0f341e38433002a19dc13083d106e62a3c1868d391a4a3374b1d84a7094201c403e8d531a9e4b5c394872f2c7203cc4b88d58861b0c34190865b067e129c6714321802a0f4c1e383cd0e521cbc16882a92b290c36691833f19b50c161e68039002a02bc33b82610b660f44182930106e658845ee8cd519e60cfc67b4305807200541e383d1065e2f5c15ec26f02150a6e01c964b005d09be3c8878f0b6e1d64322856483d3494c2b2411b98fe31bc1e683d103d231aa057c11b015d08468e58d4e823700bc01c811a83fb0e1ca75411b879a0f1c21985b30f1e1f043ba87310bd1042e00a810b1a1e34741868cbc82173344185830f1989033631b80cc81e700540858d0d19160a446a140cd8e561b5a057c039005e35b406680f3002a02bc1308d171aaa35041e385b3079a1e3c67f84330846046c0d8962104de07f413f828b1b1a481c6b3849b06e236020feccff1a82108c14d81fd0422359a14dd11317f909be6a080151a2e0f4c1e38c95054e0a24553411b809e01ec05540cd802a345c6aa80f3015e098403d8309199603346b3811b0423122494e8d748237013c2d983cd19fe35ecb1040af81e6005468b8d550b660f3408d8d67015e09bc5eb83090422332a137c11b1ace02bc0798015078e16cc1e683d1065e084698091ee823700546aa83c707a20334aef811a819b005468b830b061236442b08cca815f02bc2448d74815f03cc00a8d171aaa35041e383cd07a202bc066830919964c04672929d19fe10cc6968373247d02be03e80151aaa35041e383cd07a20cbc0279301015e33948a1929d19fe34b4a49923e819b1e441e683d1253a03346968d55079a0f446c981e986ea4c5208dcd41002a345c0fe8bbb05160a241a140f381e600541348d551a820f1c1e689eb19fe10cc2118be081e70f341e8811b253a03cc1ba411b802a09a499780f31b261e0c6aa40f38f220f341e880cd91b619bc1b9876e807303cc01c811b019a35d415e8c770b660f342db8d4103d201dc1088187036a06dcac08ce50b0a33fc6658285021212246b383051d4634b41cf88f90ee2364a108c077002a345c05894830156094464a801b00a634b41448d670cbe01d440d41e9996635d415e8c770b660f342db81e9036a5604672858526f233fa0f4cd4119660af463b80151a2e0f4c1e383cd0162094469682cf056a07a403c9483192a0a9c3f541e9996616cc1e68ce503d20c8453940cd823603cc01c82bd18ee08446598a011b1e0f4c1e68d41253a0b4414d8d2d019a0d0455c8c9b0ec6364a066cd410cb209bc41587f3002a345c64a8043019908462d985b7067219bc9ce8587036a084422842bd9a820af48f68d93253a35d400a8d17007a4d1a1a1cc95240e363215ecd2d011a00541318d17007a0f4c1e682bd05a2363c15b84f90b3e2f2a15ec08d002a098c5008d75092e2a4a08dc0f3002a0af408d808d04c612b454942ad80ce582a08dc11b005e03cc01c82ad057a28041a183d3079a0b4400a83c718d6098c63d870b056e2f4439782a90a0e2ee21a1c5b30b6e17fc1a181b52c690d0e03e83c70685114603e8ecc868301f49e3839f2905046e0178039055a046c1a082bd0efe12543c885b30b6e31cc6be845122a248ac7ed445188a233ec69483d30b660f342db82d11af20adc5dc84550ee2167c5a581b50b0911562d983cd06ca0e6c1cf81e517ee2d2c0f58ba888a30054689878f05160a246bb8c9106e31cbca72434183fa339a08dc2ad057a00e4017801507a60f1c2d983cd02360dc422a83411a1633ccb108079036a520c15384511911115600a83d3078e16cc1e68d1319f6588403c81b529060a9c648845185122aa21b8cc6b18e60d063b087631835046e00a834118d631a463f8c730c52046c9a09672868300541a0845106e218a431386231a224c9c68c4451802a1e442d983cd1a1633ccb108079036a0d94a41915119123f546984371802a16e42d985b706e24e3c08d93410cd2346a1b8c7910b660f341b88cfb2c4201e40da8365290645446488fd51af10dc62d983cd02364d0430986691a0658849f78079036a1cd40558c99003655e474a4341802a1e4c1e985b9078e16cc1e6878f1a6a347c6be8d0700ea18a4b10890b00f206d46d194830156) (ReplayFast.packedGroup 6 0xeb24f9c38105de55c24f7c6cd2b8527a61fa844893bf10445e949d383662f12193c3270759274620a837c93971c8c16949c58f1e2f3a4e1c91d12b607bc49e49c19fde21aa4dcc203003e009c100854301561c9c13149b7871e0e244f749b5840a081c68183d4826f081c10081368e53176400f8205006200b4a0492270f821ca44d9c93b285d267e43590eb21c616a209bc137065d266e2df81ef088f0f741c7844722c926561e0876d06e9212642485e8932728a45d48e1492eb245c0f8895a90af0a2412347d3933e277c65b8a0e8f6b16fca334611ab1221aa2d4d39b29c643da1a6c5c70f650a06309860b0406007c0138201015605ee346826281e724f449282e112c1033e30e80f3081e184c3b7834d019e104420983f90406009c018828107420e8c0bd85a9132617544da89750ec6051477182b5056e46a22d4c99312ea1d8c0a28eea8503080407983c1019e081c140434d819e03cc20783c1040e08044dc83a1050304f419740cf81e6103c14089b9019e03cc1408411082626d44c989b3136e070c2ea83e313950a06079840f126e033c3ca828101e6104420786130c1618743b78759069a27641c2876320ce10bc863434d8c1618740678795069a1d6414080f30c3a103c309876f04061d8c8638a2f085e1c94a9d434d819e1e5414080f30822103c30c86130c16187437b876f0eb2186430587950dae0d344e089e90d5e18421a6c2030ec628ba07dc5bf2bb9033e14080f30822103c20983f9004e00c407d8995135e266c4ce899904da0bbc1ef89930f6a05ec4b68383019e1d8c1a6884f28c50d36871885510be0d342d48bb8819f104c207899d07060bbc1fc86130c3a1dbc3b18d491e7e3bac42f8189019d1ed61d386130c16080c10089c281f703cc20789370c3a03cc20786130ede070c2ea89c50822009c016841301f60fe420e8203126224943b1838505de1f4c486885722161ed41a7834d0dc20534adc8a38938b03cc208892a93874414abd49ab8dda03b48db486783da46f2160c6e114920ae415b8e60852b0bbc43342818e9203cc207841307f20f04309860b040608045e895f70502270c4ca89c513a21d8c7f6890f136621643d393ff0f7210bcabd897885031d245e880f307821eac5e8861d01e6103c309876f0d4e1d247f58413081e10443a495f713560fe430c86130f7210bc91485c70502281c4f7899d13b60b747e883df038609b414a890c8503171c10087631fda244487d82c1070a357414042c1840627644fb826d05ba289c16042818ec60f7c1c291c320320a047dc49ab935628144f389d313e9275e3a589f293a70f7c0e185d5139709b48e140f3803e00b44ff878f078e16e44e589d308721efc01789d701e628d407049d78d2e27fc3c7860b0c3a1d641e3843913a61efc01785b90b6e56cc39789d7237d28d629f942893af56cc281856293a727fc1e3843913961a5c30589ff0f1e16e430c87bd005e1b5c24289d3146a0b0ca1449d38c1618743c7875917a236624e5c6970c1618744ff878f0eb218644eb8b471a8e00bc6d4848517c21ef436b89d31b321ab438989cb0586361a5f0c6970c1618744ff878f0eb22d1c4d989d71b5200bc4e189d10f7e16fc2e3868b22ca54ec47d839b21c621744e24bdd874254ea528ca3513ae274c35689ca94771ecc38285e2946b28d452886b1147528d635986af14692f5e7da9015051238a25e9c205040e0f9c1ea4bd192ce1d2c4984bcf88260fac89f4bcd834206ac0d68db8979706840d581951b652f266cd90d711e52f162ec8027005a4e9c0f2841901fd2f0e1f980e09783186430590d507e61b54ae14bbd8406081c99443138e920c4a5ddc9af083227b25dcc2b70f692eae29e85ee97530a2c70b4a238f1e288a5d1c53d244d2d1e4e1874b13ad2d0610182052a761c7c1684a2985220a3c7884a2387ee44fa50fc3c106e5280620789ff87d244fa4f5c2ef2a952786293851a93bb19949a649c78ec62b9a4ddd62715562acc3568ab4931729ac2968a6492e328846f6493b85aa3e6407c4921802a0f4c49d82a70e42108a484c413243523e60a783850eca101488748f5a712075a46dc59505851b4e369941c89af1064927427984f2135a467c757288653c2462c10d039523063598774915f10643ae4821a81a21aa40dc3d92bd51fae16d88f28ef30fa40e6877903951f5606c956d038d1f260f3949108a11de6b0f86bd23991dd61ee8faf08511d7e369941a8ebb1764927802103c91d3e1c983dd03d6248239ad5e922950a8e01e8067275608c214ec29d05460f52051c0a3013a00d2022c04511c51b7604087c88d7f00fc24f806725e1034614780d08d7b02f402a80208d77128c7e346b983ce0f040e646a98bb20fdc0e581cd24fa493c0f280bd00410d4e1a9869b0e9a1b72348c18b0071196e041847c8c9f4d4490480368c431a6c335829a8c3f07ac6ad46018bae24222d5c6370d2114ce3908ce8823f124c04b40218042047a283c021289513e601095c487e300841f841638042058a272c0212b1904a6010812882e700840b941618042058222ac021298103e601080f881eb008407a445180425012211c0211e1d0dc6010932c86a700841a9434380421afa1a0c02127c905d60108174826b008409a432380421aea190c02121950c3601086bc8613))) (q (ReplayFast.packedGroup 6 0x1f8c40e88791f8a11cc8ec8fa91c8e003c13f84df1411208e32f8075102a0cf41178f7b05664dca05dc0751ede18a459988231ba200f4676810701763da2411cf6f1666197c0218f69148a0c5441188250e22220451c4b33892a3dba522cf6f092a02ee70d86290cbe01d46828a451ba200f4524881527924dd472382b3017a03fc03f8ec717ea02ec04a4a49807a1f8c0494a458c52197c5108879118e19fc3888a39801e4c9c1748f509443205475293511c8d010e32f8fc31c8e010c7b786291d9628844638ea51c35010e7e18e4700ee010c70d804d1d4a207443c8ed31ea212fc9038e3b001e0974317847305163d14023820d1d3a0c2c465c5611efd010e4518f7b0cbe01d410480cb0fce0a247a884bf1196010c40e8815045e0acc44f82ab181a1c947c14043808619842398fa7001e3dfc38f91009197197c5108f6f0cc21f9c7a8863b1195288638a88228463288432f8075024220ac44382312662483a517d2cb144e01e405680ab04ba06c45108f44944f289c12e8a298b121d045f34a279d8e08a45998f449443055c74e4a0f80fa082411493e909663dbc05680ab0c52242c13081b500e23b1a504c72d248249f436d47878f0e3d12503c78b1e8928160d281991d3a1af476349ef8d6653ba282c53d0a0927961fb87aa93bf0c947274973807e003409087e50129143601f89728637128c18d4431855610c4286492b87b224aa1e5c2db07950a7600a829c8c3f0f6430f410b802a042a22cc04908b1276e24b8a2093b31274670436787920d9a4ebc3832a6d271600a8fc0937f00545c549b580ce0cf24d3c04f27751aa651186a8934b0944609449189224fb24cec63924a9084e187821283b717540ed4999802a2e224bac4b726b525b61c2950c92975244a22443d8f1e10f249bc4152b0d24ae1c092aa924b50aca3d43cb87fa0f2a480c2291c6513e61f784f88f2f0f7ca38474785c255ba37ec3890df9164e20590fc820f010c0834405880a4ffa224c2fb0e8d10861a2886a866309c4a294033924a00cc160c3310ded00ce1608033124a11241f9801f006210842c9892a884324ac8b881cb0232240449e860b0c3a1d64ae186a712ce24c45e884210f2e105449b490190a6570c101801f040a00c4103893d122e07ac48e84190bb2447416889210e4617b2429c9751279108621087991202214c4f94797803e00c489f89211b51164e47584111242277a224cbc112490b0601982c112490cc61fa89ee85830b0415986190c26080c013802d01fe1bfc22442c185820cc42c983f32b8627bc39792270f85164e4ce893c866303d4160820304020fccae181cb0e5624f448e892303d654ec13181b7122d0b061f395c301ea1b3436786a70566080c1988967129624dc2e0896d0b26553c48e844905821c7c87b890d124623f45ee8bd10f2d25b63de895b1fda243447e869722ca24c2198c40f08660e6c49140f58dee2f02019c925006603d41f395c306621b3437b444985823a2c15a900a86630f9cae1820504020a9c06f86971256112420786190c160cc436a44498c32182c36a86a7040611244f689d913ca276c1f085c10f3a23ec87590e312da3cbc2c989992a5e53ca4b6c7bd1fda279a224c2030662104caa784490e42284c4e244499e5e0ad472440f5924a03d40198925127a25b41e083f9134a1a9c36686cf0406007c013820112ce252c49183dd0b821e7422489070fbe109c1bf825f01560e3c09b893092db1a9c4d286cf12da0fcc198496d840e08144c789e512da0fcc1ea49a59256267616f8960931f1e3caab496d805e1004224c96712460f742e0868b0f3a54ec483837f28410cc689f820319e6342415b8721136903d61f995c28067249430c8613040608140138201006629044ef83e7101624d415386f5244a1c842c94033927a249419880330726245a019c6190c26182c10182050c3a081c100844907e6570c15380df0daa00cc16880f50e423422019c44907e6570c1028201054e037c3538415083200cc4d383dd131e4e04504403392da26bc4d2899d006617045d2886c889308041fa84490ded0cc61988924936f248c1cf89368663081410083f32b860a9c06f833107ba0f644db89e9137e27ec4dec3a5026d26de30c860b136d0cc6102820107e60a9c06f95c30c32182c19889b78dee1b52198c20504020fcc15380df2b8627a419881d129b210544d3837f026e26da4d3c203133d0cc635383310802269c21385a30ba221b447e95691489269e1598203040a1004213886b10da438c47e87b30dc20b4420c8bbb134a107e2e0956886631a9c159837f083e269c4eb890d11fa0cc44df8bbb1681269e2e889a708322d044de49d786fe080c10287b3205e1b843ad82d1177a10641c4899c8663081c10087992ad21d242e0833113ad267e4cf92bc94034e6c15c90f685771d8c15d49f7808647248ec49c59c8a0adc71e486780e20cf47bd92971ed91bde4b0878f0c32184c30e8a2313ee2804208893712561bdc374886712b61eec3b78b3890cf271448e8a230baa1044495878f140224dc602891321ca10b4433891693ef24f44b089f7123a288c1fb8a050856245a502c1eb07264e0449b8415125627fe16f86fb21f127de49e8a2312c21864309861d0832105c49589370dee0b7c374876f0ec640fa4fad4a30856) (q (ReplayFast.packedGroup 6 0xdec232801900a609148bc8dd104d23e941b08ec6808301bc6e880630082003c9038e1b1a662374047870b093200647bd93571eb901be029808f00de386a068d29d1eb9023e31480b71a660a244fb871109be4d64007406fa40e003c020c71108e60a2c9be400180063dbc74e864900de0004020803b1c3637440478f2d26a220c444681091eba12447b484bd11dd023e324805f049a01ec10e82230c123d74007866d1ef61454377962b11c21214446937680df192402f80031ede023c6e880d1049a01ec10e86091eba19b40378f7b0a2a58ac2429377267e222470d92cd04461bbc00740d1811e374432480031ede3cb49a8882b10621fcc44681091eba12447b484bd264e3ec4477800f09be386c05b80d08213000c7b784b3140e095cad6408f80063dbc74e81a50c9e3cb40478f5d043a092c503408f811e121401b87e323b6193c79687ff1dae12440078f7b22fe3da2047c0370fc6476c3278f2d1f624a747ae87ff0922003c27e8f6880073a7408f8e471e7e000c7ae93e91ba200ec1818f2d00863c8c02f9199010e3b1c0c58109275e3e947a287e504b24654910951280073cfc08f8e471d3a000c7b482990976386c02081591e5a06449de8fb11ba2023c791419182b23cb414c8e1b016e12ec31d84df09fa003c06887f10ff2236441286ef1ef60644127820f1e45056614c8e1b0976197c0218f2327863ec400784df051e5862001c11f1c8e01bc79f863b1d3a1444001866102b2077c1058f2d00861534791420b8c76082a0efce9d023e391c037851102b2374401d84930a6a3cb46e8828d1d3905662338485097e374401d8535034a3cb404887e50fc6463c8ed846f08da17c43a080851f7e27147a28e591e45000e79f811f1c8e3a747bd8159090a12fc29b8dd10006069476b4159823e391c28881590c76077c105c2551e25077e72385111ba2124c57e41599c8e3cfc7bd82b905a62b0208fce9d023e01fc03b808301023b1c6e88f5d1e5a00ec9b7411fa3323d7479f811f1e46082c6e889c51e5a3a740d2803b00ce4dbc0ac84971d8e15ac04a87e3102a26d47bd8067012a1f8c40a91b50676054415988f703be077444f805f055a09640e087f6855b20540a882b3110a544c1f6888b0fba54fa105c05f04b612fca28411f9d3a08347968f3f023e3da414c8f870976386c7ae808f1ba209540299450811f0a2402381a500d2125c3fd808f00223dfc3f2800f231e1cb410593611e89047e74e820d1e5a047c1468dd104aa1a1a146c08d095206945498a6104a6070208fce9d1e7e011c24284bf096237447ae81a500d2047c9b186b70fca3dec007918f01ce0b3438f8253219a3d1452c8a6b05ba082a106c0431e7d02ee0d88e9c80870a347a880bb1ba2010c7ae82ad1c8e4ba47bd820d1ed24fa47b78053094e283a156c0bb1ba2010c7ae828d1ea24fa47b7820d1ed21c5425982b526a234cc4168e1b108a481c173828b001d083605d8dd100863d741468f5127d23dbc3148975264e3dec00782b70e160a2c34c82ad1c8e4d44415882d11a6463c42292ff0d6a11cc10682e50b82011c1dd42ad817637440218f5d12ea3dec1468f51264e003c34c93e91ede1c2c02984b300fa0824114945106720984055939d0c1e180c0db81b51d8e153c4338567140620aa146c28d055a3da2146c28d1c8e02ec6e880431eba0cb47bd847f090a12e43f38f6f1c36194c38a8c28865b0a3472380bb1ba2010c7ae86590e1a0cb43f38e1b009a30a47b784b9145d0cb60218f5d0176374403e8485093a461c7b742ad851a391c02580bb1ba2010c7ae8f8712ea3dbc7bd82ad1162463c46484a126950ab613f828b0512003c70d850125110a3605d8dd100863d7403e828d1ed22d1499c8f6e851b02ec6e8828d1c36113c0218f5d00fa12dca41931327390a360368635017637440218f5d0512052c05b881d13ee2054271833d1ed208c64ba8f7a817702ec7a884a3055a3dbc05d8f510c6a00f403380431eba041c70d82311c8e3e1c7b4828d0d7e4e8c7bd84df09c209fc9a2800e855b02ec7a88635007a019c0218f5d0ca6129421a8823121633b400782b31ef61be47b440bb807a019c0218f5d01763dbc31482ad067a4d447bd8e4708fe12142578ced1ed10ab601e882b102a463c524831508e6121470d9207001d02ee01e806700863d7425880bb055a391c15a8fc50fca1f8c8c7881508e608bc00785f1240e3a5470d42ad80863d7423f828d1ef502ee25480bb1ed108c615a8635046211cc9ec800f04fe0ab44118f6f268a0cb47bd8f69093e0a32411c067094a4dd440a8a48865b010c9e78f5c855b137c28086bf1ed108c6412837b09463f1205dc0431eba3e1c72384b527d20a646e88e1b007a0a2405d92f31ef502ee0368659258e58643808e4a8087010c05d84971ba102ee02180bb09123d4205dc0430176123c7b440bb817618ec021848500ea4c9c14c800f1c36083c40e8815067a3afc7bd4043817608241568dd100863da426082311ea24c9c14c800f0556264c554423181760ab46e880431ed213042338a2704623d1412e832c855b02ec32f8075007a0ab47b488231c36041c7c5862f051a0acc007889f1ef50ab601e80bb0cbe01d44518f7b055a19843f287e3231e2054239822f25c2003a411c03d01760a647a886351046) (ReplayFast.packedGroup 6 0x1c340058092807300047a889991e4618d403d92c90cce51e420a833b00223a74026806b0072039c16284231cae4ee40548f5d090a0574763807300c101ae26092d68073391c03d8f69007201ac049d3391eb901ae763806b00023d444cc8f230c6a199ca3c833b00223a74233848700c31d048ff4039809a00047a889991e46199ca3c807b00223a747df8f4501d23d74243800102ae3d42008c0390ad600446e88061134e1d02008c0111ed200047a8803f093e0344763806501263c8c16382431e8a3dfc0cb863101221f9441e91df09c2138c00793d51c35024e0088f6901a23b1c03280011ea2127c01f866701261f9441e8211001e4da47c140d1807215ac333808501a244547ae40d1810a042c79180011ea200447b4849f007e01a404980b582421f92008c0390cce00047a880b51ba200fc0088485096a3d743a080691f7e02147a2810b035e3c8c18d80951efe1f9431c918f04161a3a008c0b51ba200047a880390ad612047ae848d0cce16ac00782030e823efc0428f45021603440d78f231c8e004408d40b5807215ac260806126021d0201cc039058e3c8c05a81551ba213044d2415580023d440258fbf1d8e01940aa88830fda128c0cc8094841700047a8872d1e7e290c007415582aa1cc47c14155800205547a841f780023d443968155a6c24adc7bf40b580023d440aa95e725923b6c03d8f5d1ba2123405a4155807205546e8807b009e06dc05441559ed200047a88039058e3c8c31a8fbf1d8e199c6838065093e0554723943b058a3cfc1ad8107038a386a0aac0011ea23da424f8fbf1d8e019431a804b1e7e3f149d187e504fe0a2c41e800f23be2a5c26f8513268a3dea01cc0011ea200e46e8815503ee3da424f8a9283ef07dc723815500723744068c0d10cce16ac0078f3f00023d44246803f1f8a1f943f1918f23b6290c4048f23063e3dea0fbc1550072374433380011ea20204073810b1e7e3dec79181f71ed23e1c2d58f5d001e123403486571486477423841f781ce3dec0008f51007e127c9b180d082ab00e46e88f45040600047a8848503ee3d7425a8089265e3da4085833b035e3c8c1058f3f0fce386c35d86bd0fc63b1c985806512e60552105c0011ea218d46e881af1c8e018c37241f7807237442428f4500d200047a886bb06361f947bf883d048604261748f22816b391c6e8806900023d4401f8f690a22114c0494039934e01ec96482b30cce51e420a89991e46013c10180011ea23b1c1bb82f9006a02d401c8485098212e47b48f5d00e6042472380bd1e7e06463f38e1a82131444992846c8073013c9dc4001807237440848f6f00024c3c79640019e7e064400081091ede00e46e884bf03ee4c043a085891d8e010c79182c712023d120fbc1091ede00e46e881df84b607720c8c0391ba24fa40848f6e807300040848f6f00723c8c1638f450ac200f63c48f7e807304247b780391eba0c0c047403982123dbc24b806908ce00e401e820d1e5a077c7638741033202543f287e3231e476c0fb846d0cae3dec1058e470a223da40c88f3e84170b3479f889f08e6003a0efc20d1e5a00040848f6f1f7e3d140ef88ca8073023c00081091ede01745968f5d0ac23dfc0ef8f450c76119425d8f69090a094c7df8ec70b121d040cc806900722fac3f187e923b6229c23685250b41077e319803d26460c2c16541dd841a3c8a0accec70d7a391a08fc24b05e1046e35e8e1a821300042b08040811f0834796400180023cfa037d29d1e59002607f81dd2b9d000e0478a068003000c7b7800100123c8c037808f88760102037ca071edd01063c28f7e8003000472380031ede3a746e8803b008204247ae84ad1e5a37447b7811b00de023c3358f7a8237374479680671ede3da467686230126003c3f188152aa24dd47bd82b30cd6046a084cdd100823cb40018f6f1d3a00ec24c81091ed2228c6768f7b0c4a188c7bf800f06323e0a084c0031ede12640208f2d1d3a00ec0048f23011e3dec94c864900063dbc27e87230d361b543c28f830f423dfa047c6532c7901be257833880bf3e0c18c8f7e8083000c7b780091e46017c3c2878b1efe3d1412589de8013000472380031ede3a740238009011e003c02088c9231e0c544588e1b04fe01642819240808337440218f2d1ede01bc7ae849900d2010446e870b1c363dec05e86dc80df010c7968f6f0ce601bc0848673059a046e34d86fe811f37440218f2d1ede011c104871108e620948c7837b119201047ae867300de291c348864d1d8e3dec073934308d501be24283388083126432e400980863cb47b78009231e2324020800f0e2201bc0478f5c80df020434f404180863cb431493271ed23b2c7ae86730235002618a88b108e6386c13f800f0a064a22000c0031ede00047918629008201bc6e884b3097a3d747b4849100123b2a037c041090a000479180431e5a000c7b78e9d008e018c7e288dd00de1f941bd8e1b001e463c46686410a0622c49d2827f1efe0d4c084cf7b0c9a1c2c523404180023c8c0218f2d00063dbc74e80470082003c3888473231e23240018f6f01a2023e3288495148d01be0018f6f00023c8c74e804708e620941bd84ad1f8901060008f2300863cb40018f6f1d3a011c02082b91ef619b415986290c82481c70d80b7062a0a244fb882509be)))) (q (q (ReplayFast.packedGroup 6 0x3d442508f3f00723cb40018dd100023d4401f8011119a0dec7e28e470102002c7b788c9107a4f2c26f918f0406341c01e87811486386c79180bd244a015c07f841901f2038416283f307aa043c0e5403d801e000c6e880011ea20044464883d256e3dfc31f8011119220f40008f5100163dbc31392771d3a000c6e8803f119a0dec7e28e47231e00e47968203012e1aec5028f451c36047c0a58f228023002c7b780011ea24d2c7bd80391e5a000c6e88011001e1e2c7a2803d00c601947238ec706c211aa01ec00b1ede1e147bf878b1e8a00e479680031ba200047a882491d3a00f47918647023d00f614582468023002c0008003002213342648723266900e60058f6f000637440008f51007e207a001c00b1ede3cfc01c8f2d0086000c79140399e7e00440058f6f00023d4403d80390c9619447ae84b71ed200f4022800f09c2253c791824d0c12191c020404580163dbc00880390ca23d7425b864d1ef6002c7b7878500bd00e679f800b1ede00e4380870b0e221c547bd800f1ed23e0c34d87851efe18fc3d085330da900e60008f5100163dbc01c8627270619fa01cc00b1ede00047a8804900963a74791824d04863dfc3c3843b1efe002c3c28f6e802300446e880011ea2002c7b788bb1e7e23243f280011ea200446e8803f00163dbc9a58fc51ef6391c23f82a11eb900460058f6f00223cb401c8251140d00e679f803d00163dbc01c8a291726281a01ec00b1ede00047a8804d00a2386c42b8f2280730044037401785f2491a008c20d1e4600047a8800b1ede189c008800f0c863cfc00b8f5d26823dec34d80391ed21c8c01e8e47008a386c152853a808b189c9a8882b107a011201ec00b1ede0834791805128a2095c503403980163dbc32980011ea2189c7658715118e08cc5108e1a802f3cfc01c80171c8d00e60008f5100163dbc3138b4500da3da44858230802f01f41068f231e7e01440058f6f00023d44313847f1ef6242c9a5807111923b1c41e9277017602aa008c20d1e4608040058f6f0ca600047a88627002219fc46488c7107a20543c08e1b002e3d74ad682571e7e3d149a888291c8e3b1c35e88a11d39005e0008f5100163dbc3298627002219fc464883d0f02386c4638a211e7d00460058f6f0e223cfa005c00b1e5a07740088e9d058e00f2008c0610cc23dec0088dd1002e394c7ae8051007201cc7b484c128a21a547238f3f0e5a202496e800e80e701843308f7b002237447298f5d0072002c79680011ea2143c8c88887107a227427084e3001e581c70d40618022374403084c11ed2005c7298f5d0c7a00e40058f2d0d1e3e0c3928f7b11463cfa01ecf45002e090c01e4061802e3c7201cc0111ba200047a8848509124b2c7ae40178022374400581df1e5900460008f510946005c7a280011ea2002c79680611d3a01cc79182590022019c057862d007101ce0338635015d018600b8f4500163cb416381dc80734ccc00740119ef6005c7a2800b1e5a019c0088f23058e3a749a487e3102a023a00bc00b1e5a00047a8803f0072005c418837b263d00e600084a31ea1005e0058f2d00ce00047a8803f25de0044791800b1e5a019c0008f51007e00e47ae80611d8e021c8c492b71ed23dfc03985f10c5a08bc00b800e811f26d479f407380023d448ef927709c2138c74e800f0652386a030c0391eba002c796806700023d4401f833f1ca217e4115865923be0acc7bd889f001e13847b48f871e7e4ebc723403980163cb403380011ea200fc8fb8038801301fc004836a8073002c79681510566464401c800f113e521201cc0012c2a3d4200bc2b300163cb444f948d1e7d0046047800b80023d4400582551ba2128c0088e9d00023d44005824f1e4618d412a8dd1007e094c7a28f3f0406005c7ae8069020e386c03087e5107a463c7d4847327b200e426f800f04fe3da49a293631ef501860008f51007e3f1450e8158807300047a8800b049e3c8c31a8f3f04aa374400b8f5d00d2041c70d803f08e64f64007827f0a024d145048f7b23f2391a00bc0011ea2002c1278f23016a004474e80011ea2002c12a8dd1007e094c7a28f3f049e3c8c1018fc5143a391c7638f870d7a06447b4401180023d4400582551ba200fc1298f45049e3c8c0d18e5f104a0dec01b8e4700223d747c38f69093e005a008c48d2655002e01c800b1ba200047a880111d3a012479f80731c8e018c03088830fda128c048406180c200e40058dd10022024c00781f700d5024e0058dd100223a740008f510c5a17f2039c0610072002c6e880011ea2004474e80490102039c7c38f7b1eba123403480910fca20f49e68f7f00e6003c35b89cd1e46386c02b89be80e718e4030866726d901867b4800b00c2004401c806b83822952030c00b1ba23efc763806500023d4424f803900223a7402480910fca20f49e68f7f00c2386ca82810880c300040a98f508073002c6e880111d3a068c0c58f451f7e3b1a005c0011ea2004474e80490cce266479180391c36002c72380611e7e391c70d8f6900023d44271828926121fd443e849b1c99018626085ab001e0a440008f5109ce012498487f9104a4a141098f7e801700e470d80011ea22664791863500f6199c0088e9d01ce3cfc7bd800b1ed213042d5800f09ce237c46b888108b1002e14480011ea2) (q (ReplayFast.packedGroup 6 0x478447d90e31f7a065c4c441758b62150c0ba8190832f00c45194191a85226120c5c74924ca532c4c24185838611142218861106a23ec48694670ef64faa0bdd1e324d228420bac94d026645cc2d794de82e70f74a33877d257905862ed8f7682b353c43ab944082af09c41e182f9055244f402b803482ab055483f848d21210556252849920e5054e87590e31401018e2218445106900c622d8133188600c49d985530aa2018c06a80a30d0213320a8c3f72ac9052e1c4838b070a2da205ac5d9016a079209bc3db2be504d62df8bef1fd904a620083dd0b7e109c3c18789164a5752088c1110b7504861fb95be823f15c42b68eee823700d406981cc82170f248a2403790e6225c43590e30802171c2df8a3b006d042647288e721c623f4a5841079dde15b477941058c7e1a7401e401180221af2051c011014503e600888ae81eb00443ae40f380221f22074c0110ef10086008802081cf004428340e58022548a068c01109f1033e00883f0819b004427240bb802204a205ac01102e502be0088160812f004422a4093802203e2048c0110879023e008845080e700441a1407180220d02037c01102e901ae008813480cf0044191406580220c82031c0110619017e008830880a30044182404380220aba01ec011053500d60088034807301c496d4033a5461e9a018ca350b6a537a013c6ed0899007e0e98a528023009c2ee805f0022248c021801f0062214ca2d40318c16017c30e892300721d640188011004e007c498896717a20e3c2df8139202e0fec4db40319246010c49e402d881643fa00fc043127a010c019827f003e081401895b512ce014420c85c712761b843d9890d11fa03ec34b8bd0804f00b44ad80111246010c035802701ea03ca013c541178a00f4a0485430406007c01382010e62019413181b3015500b602f80111246256c031806700de07349138203003e08140138201005a150c2a080ab01c2098c39682a880df248c008805f00c6019c2ec801f040a00c401683c100d626e44d9406ba44e0042033c043276a1ca2032c20304020984398922680c7248c00885d90c26182c101820100c655ec4e981cb007a0f04ac08ba302f5018e491801100be010c07a85d90f82182c30c86d70bda40f4528853d0501017e00889230086080c00f80270402288c1fb86f7082e10b402f89f504c201ac12f405f80ca1bda008c9230086182c30e805f002201bc21680390eb2018c4e1861304061874103842b0fde265403940639246017c02189c31246017c037839f0c1610b430e8039011d0046031805f1246010c048806704060804130873104be010c309861d040e10b400887c324d21db4049837906ea04749df40938c16187404740919246010c02f860b0c3a01bc21683a5073e1f0c047c75900e7182c0138031212a04cc1de85670ad206142d781b90bd2029c477406f8086019a036c6970759019e49e891703d62472031c92300861bdc3e0892300be018c100820304c654ec305861901ea1bdc36b80430c26009c07989c3207a294403382850502460c0db92612c2e13fc0e440638c26182c346860b0c3203d437b86d71246010c02f8063207a2944033c6190c26270c29e86f520662584382904080c703d4491804301e5017e49180430c32182c02f80f50dee1b5c3e082011ef23d04792828b0065017e4918043004e018c51184d3085a1a5c033806d2a760eb420a924300c60b044918697008610b4033806d2a760eb451183f7082a019445287b70fa6186430986ff00bd01b6491842d003e009c035c68b0155019e34b842d00860fdc51182c10406009c100802d04be098c1d6841500ca22943db87250fa6041402f406587ee0b0401686cb2879017e032805f0b3a279a02fc20300be38fa032c20312f625e416d8e3e80c71a5c491804300c6080c50b89af13f60f641c795410baa267c435913b13da43ac3708a132735018e491860b0c3a1d645e880430c32080479e8f811e4200cc145827f07c63dd43cc80cd120e0144a9d87df2b5e24f2021c60b019e0b0430e80f500c60e843ac827f0066010c5e890448087182c30e8759019e10bc0218bd11a8d018e06783e72b86080c100949680c31d94000405f85b600ca028c4011279012e664886a809316f4298404584da52ca021c3f3227d01065928fbc807b007c016803b83962f0c0e4403987de26f201bc5bf0ee900461f78136801b0864a00400b9d42016c2b44003801a002c7b380110ac2000a008c2591e86093c794825b1b9a3a64008803b0346466404180871c863b1407280368023003400580031ecd00367298dcd001a0b1c74c81a50022021c0dc8a54802300341639199000615a2006ce531b9a3d0c0d7801123323d2c00184a3007e3d9c286800d00ce21fc794810b1d31004604381bf14a9002e12d8dcd049e3ca40338f3704b23d0c0d7831b1e96466404180871c863b140df82b5067e2964a8d8a5c800718f41008f4b0006096c12782591b9a3ca47a18f37094600fc98f87e50fc620f440a89b525ea3d94000873d0c4258547b140039ca6090c0018f2901124cbc96489bf082a015c0058e5506aa0c9411081b907660a7433d400b9b9a3a640d2806a80073d2c7298dcd0946090c74c80671e6e4d2405787e30be218b440a822f1ec626d4159889f1ec900060058f6f0002) (ReplayFast.packedGroup 6 0x2a621a0c39724310cf634e88a4865b010ca6643298ef61e6a174c1eb2a81061620985db05d24cda031c063030a2572192c1c502760c34008808f01060582191d12913e50c7e21095f4863705a418d409d813a0c6e269831981aa036c01a42c18c7218dc4f241858636171c18f81850b36167451689910266513c51e85bd23c628641de93130a9e1114221869722e227f49298c01071e499c4d881c303de16b495e4185885a16742cd831b063e26040c2896f043b0c646234207921a224c86f88ac830b166c2ce89810b8e111422181c3081a0b044c285bd10c222d44c3821d040e186c4be898d03de54040c242c180ca26344c38fe70dce14b448887db05810c7e18f859d0b2210b44c44321907e178a18fc591149d0c6e18d859112ad00c629f803086370c6c2e385bf088a110c21583bd07820f5c3a492870f3623ec43081c3123d0c6e2ce89188633176c2a7812b02760c34952806f006a11dc0b0430d8bb6153c0f181e70d7201bc1e6934e86174ed4943430981961c6a182c763055b101442c82ac8607176c99b841309a6311c174c01103c90b962a78757027a159a165c7dd0e350b0622084430b8a145a157d0bb05b655d20c5c5db03150a0620c809303c1093e41f84ea848b01440e4418b87d2104c0794063848a018c0c5824f144a478c140424f8316093c03191e30b2a0a144d090ad13010ab648793ea8543175c3de93fc848b09140c5429d8a8217a2122c5d70bd617a43de824509be018c2a3429b869649ba146c75b041d09160318245051a286a122c5d7048a17a2146d1e30b3e26120c5c18b127d092e3dd85ea848b018c105c02f0bae1c6c27b832a8317062c122820b12a1062e14d824504961e540c580630b2a0a74146854114660ef498990950c8a23ba146c41d0f820a3214ed26912ad0a6e122818b053626144c6854124d216544c4429b84961e5414d818b053a49a42a0894c853b16644ab429b883a1f042cc828d8fde292a125c24b12c609142a0828d0f6e0a72146c541048a17b42eb86170535092e122818b146e28f42ca8a330bae0922122c0630316286c12282850bb2090a122c0630316286c12180630bae28942cc82eb0495090e33a85e8841f175c94d406b80d600d42318564841714ac105420d805e16ea105c5d10882110c1064205a4e611f4301801908c9080e2328d56832f021c8c1418b8486018c0cb818b145616549348a4a8317065c0c58202832f080c10285d90492065a102c243041626b4102824304061b1c4fc842d0fde263430f8a4a840b17941058243135a1004101842d188e263410281eb19061844107420b8a42080c21f87b7217e1a9c12284011122438c7cd87ef12ad080e127828d12d2082c2e0891f04062462146c24f212a45c4065828d12d10a76934829b8b2a293a146c063087e0a344d0899713de148c4d4428d8b82018c21f84450886070c2ea884d10c6241444a90bb09d6272429189ce8417175410542818b2a167c4c4424f8bb2018c4a2859f0b2a24644ab8165a516059494d854f0b0a19bc19c421d888a110c10e424d87e6434c06981cb01b203e2125c981222627c2124c7b70bd5018619d8060848f014c1164245a1be13b2121c701032f137c0cb42078882110c29385d1040e454a119c5270a2d08c64359540845f0d3c1a883b7056a109210cc22b03c9018e03185430a7a08640cbc41d12a217440cb422b87e6434c00881ca8447117c95640618ee20182031c063244e247a110c52716fd08766cd85d112ed0866031891f01d224fa109c6a72825082e2e889a880c7018c10587bb127e254410985d50882110c10c86e71fce243c488873b0fb6147c10e81d324d2111422089570ec215d210ec44304321b9c22085d51fce24443ed851f01da24543ef821300c61e3c4a49269125a249c4ab954128fa24cc88f89388433018c10587b712c5084e031820b0f6e1eec2ea853d032d082e10585ef0a7a2532108c6e716fd082e10885ef0a86254410589628423018c3db87bb09be17540cb420f8f6e083c2cc8a4b0417175422084430415083e2cc8a3e832f11042218951127e258c0cb820d840e53f2105c5271fce081e373889a83171edc2f74185885a25fa031c1c312d2018c290853d0a8617544a681850315018e2f7806312d1077e3e081a38a8649a2031c5d500c505d609e90ee80c705d40ef87bd083a081c2cc81c3147e292c7f3890d0346018c2e08a32840f175c93491730a42062c4a641df83be05d2101c1eb03861114221886110d607da0efc93f07ba070c10180630b82077c0a3894d0402255a0efc3ff03d6077a102c13d13f1080e1ff81eb101e21b40eb819b0365080629e926883ef0e4c0d941df872623d20eec0d501b601f401a41b387ba4af20c2c445088606120c8c5c10d5a1dd20bdd0eb21ca21ac48992bd0f0640ba0bac96902ea06442a185ef0f7a25fc09985d5038617a40bd85af1f7a537c4868a0d0b82018a0c8c96902ea06440d1d0d522e616c429e869708b650a48688848832317540c8819792a2253429389628323062c50691e31309062e0e1843f088a110c2e08861112213a427586ad01961c6c50a417592d205d42f785431756070c22284430baa06164b18185129905d62ea8174830b17043568c4482eb10744b487c10a8606142e092690bd216bc0c581750d4e))) (q (ReplayFast.packedGroup 6 0x493a114d1e3012e08a458e87bb2436103c57280e91502299c0bf81450ee2469a114d1e3012e03a454085d5081a299c34b8ad507c21d2c1a18ae510ba1d8c4b64139988e00442694097963202e409c8ac304522bcc0f781f11502299c20c830f163a1e3c623927d07ee025c890812301260a040578277252a0f5418e87e11fd627943909156861f02e40f88a670802171c2df869715aa459409a88fb15ca438c81787b315321d6c370839f12850a4e8998b1a82af01cc0ab41399632171c05c840b04522bcc0f781f11502299c19a8b1d0b7e0f741a88aaf04da0b6c8898ad506e22b94177838111e604e484a813310da032c3eb8cc1061e0a4a1b8d28d01c649fc5884351817207c41cb43378dda14946ce421391e6084c4354335817207c42168a66845308a458c4307a75a02ca17ad14d1fd9084e8718d9b162103ee2e986eb01da452c40989e081a313448a580ed0dda3ae205cc0b90ba22c4205cc0b9150203ec58c80d112122bcc354841708322b9456182131636086c16f8fd107b2245456a87df22424324533421381722a0407d8b1901a21aa420c8ac312122bcc76e8213155d086e20082df21b23f42109c1591621034658e80b9150203ec58c80e915e60f741098a6701a22abc1f990d30396036406980f901ea2b0c20b8ae5070e44ec3768b1081a3084c53380b9150203ec58c80e915e6176458881591586106426b88a901ee0342109c0b9150203ec58c80e915e6086c58e40d181722a0407d8b1901a22b540748af308022c74641886d11fa091485d8b0901b602d4109421b9cb6084e1bb8ae484131bb489d40fb81f60fdc109416387660de20acc40107b6366c16d90d881f72c742df8b1101f62abc1148af304362c6c0ac8ac306622c24104861a82b3087c0ac40fb81e203ec58440f18b7e03c207dc0fb158608a45798a9901722a041bb8ae502c64972114c3e9042710ac92e40fb87c616fc2058d9b0dda24348d788fd0a42149429480fb0f3a2c2457f87490425087e29286ed2ba1086e29686e72ba10826278812883ff14b48864159a1aa2c220a6c86b11f6109c3c487b481e342ec3e5861a817302e45618cb71621033e1bf8b5a8173033c0ac80b915aa03c455783df043e02e456a80f1155e0f7ca808af3153205345728381133e08a43b1892a829b08d41c7899e81e302e456a80f116360d44208833524362c62078cad507ee3b7436689e9293a2c644f2913d00ae191c1128af32a82551c4358fef15c902e605c8aaf05ea02e455783f70baa03c457983db15320acc1b88ae481731e3c88f81ff15ca2bccae48b1b01720e1c54c814d14cd05660678b1d02b22abc1f1821b15aa082410fcb1b05c20cdc5794209955e086c56a83e30baa08245798a99071e0ddc4cf823515c9082656a832f163216fc104400b843e17d4005421b84360bd658d82e103fe2bca10dc5d504362bcc54c837715ca0ace1798399060d086e10d82f51631056658e80cf05662b541f0815916360d441388411230223ec8e38c3f1611056658e82b315aa0f840ac8af306f62b940fe8397a2e2299a0acc159065e2c62159c5d503fe2bcc1bb82b286f7551c54c437787ba0dc642e90d72a1d0dae1388415223e51d4a1a8353926a08fc039435195e602e41c082b39532551c57240cf8baa10340678ad505662bcc1ec842910d6438c3d986e121d64e6c0718fb315ca49d454c42b3819e0acc4f187b916360d443dd833516310d4656a8aaf07be0cde2088fa115ca547c54c43358822175413886d323022c2445a940a85670fa40678ad5163a0f841598b19065e2c6c19a8aaf0f2e23ec54c90e32a3e3ecc5724335882209c4a3a90cf19ea3e841ad8ae4865f1ef44f142b3819e0acc58e42f78256537a159c5bf15aa082609a916515ca23f41a841598b7e10442ea82710662460458488b50c362c42067c5d5081a0fbc0ac8b192226299c1598b1d0f1e4e04572841505e6447c97383d5155e09ac13b82f715e64fd41c983db10d621b4a88913b11ea438c3eb80e30dc205043d8875b228e08fc11e80cf00be02ec3538337041253ea17bc7bb086d0ace8898a670baa10340ff8af329760f740fe886b10da2b9487590e311fa105417994f30f621ecc0a0875b0dc20df411e92c3025a0c6458490bb155e09c4a01842282b30acc58e81ff02b21774a52415985662c743c783ef081a03c45798159076a530c1c48aaf223e2b920acc3ef0baa103443590eb21c64e6c3d98fed01c61b84572927505e64b0c09e815881e31ee407842b385662c6c0ff8af3006f00dca5d42b380c616fc15985d5081a255438082f515e622e43ba94b7297618ac43590eb21c64e6c3d887b30e72195428988c285eb10448a1925c84370f943de80f181e239720ffd21901e30e8c1cb80f114cd02e61708aaf04e22a64159954715ca02e456a91310baa053406f8a67161207f48de83dd21d62c7445a81ff28162c620a6c3f3042a5004138821b226204c41d28335065e0f2417a82f70c7e51d41b88422817317541ff81c307b20bbc89d92bd11ea1b8c373886b029a43ac42f80b9273507fe76e8b1b13fe2b0c54c954701e34e0457240b9817203c440081fe85d32a641c785d5073e299c0f582e9227621ac37090eb21c64e6c58880e324ea366c561435195aa21b4aa08af306870fa420784330736) (q (ReplayFast.packedGroup 6 0xe4c1c78b66840f2dc41c88c2c82f70e2c5ed40a3a1aa028c12785dd06a61d343a982e52806171c07f80f302f616f45688b0714fa143caa083d9071e4c4c099812510d644ec18b80290dc21b9c40384b108ea2c341cb873282f74354051824f0bba0d4c079874d05ca500c20085c701fe14c49898133024a113c18b80d308fe05ec10395d50f661d6c3708e870b1211d40218397282d081e48a82070fbe138a0bdc5c715a22c1c53e954107b20e3c439817b2276225c9cd85130bc514c686a80a3049e03cc17294030b8e0fcc07f95cb247a046c23b850f0a6221ac4398029112e186c53f45318b3a550452d450f8b3a298a271d54115a5093e05190d515de16f42e380ff0b3a297c989813315e2113c18b861b0a4a1344065824e8907100445a8483117d0eee5438347959232dc58b41bd91fe298a0b0c3f307aa0d1c13886fe82630ed486940a3a1aa028ca0183bb024b143c98940a382c20fcca0183bb262604cc1de8645039e034c23f80a324a61cfca2a92470769028ea0183f30266073c069847f077a04940988751014611dca2a808b23a606f21ddd0d52b620fcc07f8697039604642ce8a5b14be0eec536413187e604c409284e282c3058404183f3011d1456956925321dd143e7cf83bc82c30fcc34b8161262604cca0183bd039e494c069847f0b1105862ee87c307e603fc869816100fe023a0b0c0e30b1205843ad92251d9201dc6e981991c46294a283c2f306f913ae275803489f330bc4ec887b20d513a606984e889e33bd40cc8dea89db07a42dd415582aa251a275c2d9272113a606c806e842f09c410b44e7809e0c5a10bc3f3042d0c8619088ac89cb22fc3ef951888ff05a423f44e3839e0ed606983b488df0f6434985e288b30be44c7445180fa534221fc6cd13c903ce94885db21aa0fcc2a7923d2806114407992a50396046c01083cd010616ec2c6835b89ba1854306876e86a73fac4f286cd0f89024e2ed841903ce07940b78092821f14b453f40ff81fe0fcc86a845904e245c4acc84111f0a433c23984e30b9207b41a98499087e29b43c78c4709a649f44c7810f2606046c21191bb0dc2202c87b80e3122229943ed89e086a7138c0f680ff22e2435423985bd08b25664867841104e20fcca4e869714da11bc09a916514ba23ec13090e321ee1b84520835306b5138e07f9171090111ee34b8a74887f177423d412f8f7e254c8c68411025e09c462384d3131e048c21f44e1a2ae108a25cca75092304d453b447f82be00d222cc0ff08b211fc2484499950a07b4535447f81fe11fa248ca7303da296223fd0d508e611fc240c59d14a511fe0f6846c88e7298c0f68a7c88df296c0f68a7488db11ac5324459a3c61162235c40901da0cda231c15f024606ea22cc3f301fe1156215959888a711dc2c244038a4a2bc207fc5db07e603fc20c827103ce079407b87d500dd03fe20185db082607940b79337082652441f980ff0036046a165c5db08260b2a201c30b080607c452c845107fa435453180e3066e2992226c3250395100e22880e315764a4456e840321aa1132228d4030619113655d8aef066e2bc2222c0830069110e1f98cb8888317fc94d443f8846455c3f0443d86b6098403882d0886f1edc30b4435847e2742217c53d0843116c2624405882e1aa21f8c23d228d0f9620c86a8876b036401a42f78aa60bda1d1c5490f8a3daa1cbc6d10d8600f21bdc41522590dc63df88d486d31d8c5ef435186d21d0c3b94349883209c41f9812f2c1a0a0404980af2936079a118d0eb04610d0e2f2853d04190cd68a68fe6863b0f043ee412f87e604ba188c3190e350bb62df85e30f9642ea174c7632c8d0aee2a185e88527174489d42618f224672115c05b0449085610a90dc80c7018c988422981c605049d3421383323b220fac6cf01be3f2a0b6c09329d102e606d8244812f0e1ca184047808e10b41148af30d2e2b541ec8047012e02e453381eb071a2a0435483f9082e10645728ac305de026c58d82df084a0aec435409b8bb20922023cb1d02da025c8898ad5030e08a457983dd0bba02e4200838f0e96026c54081f50bb2396c40b8ae5231e0bbc3b1821315860aec427886b11e227cc18884250f1a011c16d88b084271d8c20c8b1103ca21940a0951d121d026e58e816d22262b543a5822915e60e3c2008213155e026c1494213963a45c40b6409b8baa070c58e816d22262b543a5822915e60e3c20083dd155e026c5728fb32386243448a88510fbe42cc212409b955e2c740b6809722262b541148af3071e10041ee809b22321094359886b08562c2487590e307860f04174854121ee0d2458885132025026e55781c304522bcc58e816d012e444c56a838f08020b6c54c8ac3073e1054a8b823501362c243cf90bb05da23ec1ba90e328c1026e1cf91132ad6150414e85ef0b6251cc130809b0e560c6478a416d84522bcc05c8a6707ba10041c9869715aa1d2c0b68ae505de1d8c4b6885d0b4606847c8416d812e08a45798a67017207ac54083930802176420b924f03ca08ac557830f078a084c5618b110ba205b458490bb11f6438c54c916f0f6505b605c822915e6299c0f58a81012e105c92785d903ca05b41c9949104562abc1098ac301ee0c64122421384522bcc1ee82db04250c3e0e681cb00aa02d620b80b5017a) (ReplayFast.packedGroup 6 0x17142d68442872316f428d84090b1a0e421b8c5dd06e1146e2ce8b308a0b141426e430396aa42ec5d042cb8ad2028c18182cb0b7a171c2f188b521d629cc2c6939a859716f42e385e3116a438c6cd82ca8a0b1a8c1ea44e78b8a110a26ac52f14d512e602e861c81930b6406444438b7a186a201c5b51aa10f9e292851a87771c4c2fe4183979a060a1d2c3f30c450c6e1d28442808b0b7402241ff8b8a07fa0afc15f06350ebe20e8b3a874f0f6c86d40618ad601821aac45b0a090d060018046848f12cc123433f84e20ac219bc3cd12410bfe1ff88f48053171c01442fd83de1ea2031c65900c50bd625087fc814715a405142c185ea42ea07dc0fb170509d63ef81f6819f033c213427384e609d426e41579542055c55f421f97022e1c1768b4c82af171c17640a381fe028c10f8abf02ae2c1c0ac8aaa843f087c560815701fe087c2de85c50c3622fc3ef840114b20b041ed94148583028c550421f8b7a028c07f8157043e171c2f188bf0fbe2ab4157c3fd05b6530a10fc5bd043d09ee1ed950e84ab0e247f690d7045908be1ee8bc8845b0f6c3f54157ab3203fc0f892910bb6296452e8a6502ae298a112c3dd055d055e1c483fd0ec60cdc6cd80e3121e24540f188590fbe0504117412f8fbe4fc207fc59d14bd03763b18b7081af2c543748ac08177100c577405b89b609ea02bc0090459013605d83168093089c02d8057062d002602684e68007028c00180091f09009613881568013028c02491fd014600240018049281e4634208827107ce00948f8957f12420f5417f86070c1e49141388225287d00960518003001201248c6841104e20f9c91c86f30e4218cc33d82a900ae491401240498012000c19880a3000603fc2ee804901ae4a441a084112afe1204a3a951f047a489430540d786aa433a024c0a30012000c208827107ce012406b921928220e84a1a95e300e2465c1548a410e561cbc040932f2916132cae540d781fe028c001800900921ee407180d72b620b0425c840d0ad20e4206bc3e70c56085c0494049882209c41f3923910161bc437987210c6619ec15480492bc64862024c2710552015c17e8025804a531a004c0a3000600242ee812e80131a5c051800304e20f9c07f85dd00124a443df878f219e0e6c49b80e3153a29bc8748a96801300240518003082209c41f385dd0f7e1e3c86783d5247a0eba004c6370007028c8f180a301fe000c02484d50012120465b8ae327022992001c255020203fc00180a3293a0e9cae5833f090210342c68e2307221d6c29085690d9e50a406e80d71d0d0e9e2df83ba867f09540518003293a03fc00482c109720c5665b82cb8b3a2992160ca8714da4e0457542558316028a0a2c6650b05012616580a28007000c07f90d5153a2a2c54a85bd0be100265398ab927022962001d0d501460f9c7f88009020205142ee80030092095491d85490a5a4282024c145001203fc2ee85490a5a012215cc2c10d1901267218f371e863ca415a8ab9067e0122001c0ff0bba1524296800311da390c79b810312362e547b240038572121429685dd0a92051400480ff04be099c6e68e431e6e3d0c79480031eaa0ad432f920b00910ae629685dd0a92002407f82b911da0c546e684971ea90c565818afb157a2bf407d8a7a857314b42ee8549028a002407f825f04ce3ec46e68e4300063d2c888848d1ea9051600480a307ce0ae412b814500ee18f20a2c2b904a2028c1d3800901fe17742a4852d1c863cdc79480ef056a29cc55c814500910ae6004810101460e9c00480ff0bba0ae42a4852d1c863734762819901dd0ae600480ff0bba05042a4852d1c863cdc02482b90c49012655f8a7300922ae2004d2910146104c1f384330c12028c20985db07ce03fc2ee83a103ca00242fc831500de152429680c519fa16ea18ad4c50c1100262ed80a308260794a078609079e0f9c1e98008856f0c5432682b726a9146e2e2851a8c7b471492182a68c6b3fb45bb4157847a055c1ea4225844a1c841544355a472202c1aa8634875f104413883e7075e0bfc8ab8a4129ee556231bc0930bba49f43df42fd84e208dc00683b505fa0af231ac41104e2263c31986f30f7d18ce208827107ce4b9c1ea86f50e4224d20abc2fb047e055a318c6e716bd18ae209940f25220ebc21946278c0e4562312c1031ec9188e91e83b48c43153c30c8449015518769ac85610f551866029804f0ac9112603c807d1eed05c62aa8448802f05c400b44498ed2112230bc26704be18f40a14613901a276c6d7461187aa17e4ab985868c1709c41f38f930cf5060e0c18db5034e372a304d337014517fe81685fd213a1c2c85245fd8e0e1c4484f45f98b6e1d141ea40c9806a0ed406445f5895a12846f745378a6e3dc22f8c52f149916b666488b48b43130c02984ca81af05e40b880d68b1b167407745698b3a06f22a9c54f0b06021c94d43a38cca162219ec5dd0745024619e80908a9b166c57e453f8b3629ea29dd29114b914de2458f5e8a6b105421844eb8b362bb2218c3ad02963d1a06ec0dd2a7210c206bc4eb01ae00d2296c5350a5a14945864535962a14bc583453387fe5462298d59314bd138e1c99590896301fc8ba43918b92567a127c14b075a3d0a103c0c509b9052e127814b040d093e0a5824e871705e40b88034849f))))) (q (q (q (ReplayFast.packedGroup 6 0x434c34b83a50c023ddc52d81790eb622ac52e440b8ec21a5c52d88ab14ba0cfc52a43af8cfa1c5a1bbca6314d6297c0308a570d62419453243718dd21344293833c805b1bb4076802c825f43e41ec838f025d0dae2e584d10a461d5219ec0ed16fd04be0978914809b17048044033809a29a4019832f01d2294c06e8a5914ca29743b194be81bb1ef42ef404d94d200cc026837101ba297a15fd18b1679037615f833d0baa03741b5837714b90dae1388415230221ac1b581b281bb0f7406e436b875e0fb41b5437194be29a4019837100990f2e43590e31b3629921b8c2bf067a296465b8a64867b294c1f9830f14ba0ddc2e88a64857f3b7453640fb854a098a026ca69009a03ec531424f878a102a07dc0fb14bd05ceabf960e81f7295c07d840107b605cc7cd804714da295485d80dd120e294c3ef950f0a7505ce48688fd217629b207dca5707ca294c1ed8a5501bb037443595412a1e296c1598a5c81bb43ac87193eb0b521d8c11a8a5c80bf017c939404d94d200cc06e8a5914be03ec0268a5681f703ec04dc09b14d903ee52b82db14a6009c53240dd97022d445ae8159171902fea99886a809b17041b84045a8ae40ba019ca69017e00cc53580450f7614d2022c7bb1c6100ce05f8033008a2d540268b65170a05645cb404d808a2e1420083e5166a013487590e329e63e6c26a404d90d605ccaa08b6f05662d22022c04d008a2d345ac86e907ee0b7407d8b2b061e037479d40fb81f62e02022c04d049e2d745a882e107b60ff4157886b1076438c13686e9057e3e6c87c804516ea2e3ca578b2e849f01341278b4b0dd20b7ca2f424f809a0b8435884d301960f2c239404d94be0cf403083e5049e295c20086b1074e57d4435886d21d6438c3eb94f3273643dc9f5814101c61b843ad876316ee10548a39521047a46041a2929504d60ecc02694f8849f2c9c1d38b3080c30b8452b403394d600cc05f8a5f07ea09041278a5914a60c3c52e80612215093e52c89ff06fe0e3c4678a5a80672954535803314c5018648a83892bc900ce0198431049a15a40308697049d018612685e500c215a6aa38a5280c3294c21885d514ca018426886e71fce43a402393fb1222038c0a087db0aaa119c28b406194a60184aa38a5c8aab16142c4855522a252aa181d075094637fa02fc65b0a1d00ce05f830307ea22943d390d3006648cc152805f1ea63c94242827f0f991166138841508b114d6081851b1ef910c62938a6480bf3d0402f8f7d0e163dc434a95450d8e10c202fc6610a8e3dc438a8f6a806709c41fa88a50d861e9c3c7839700be14d4019452f901a25c2287c66b253a0b4a239cb5920ca2d7a194c4cd0cca1312181cf410483296416f8a5e817f090405f87be848302fc5c88b9f173a1ab419489e316c61ba412040bf94c60ca423980bf060623ec87590e301d22cd4a798fbd09ab4fac0a0828d173502fe53684730d5a1c6c1f480e9287a032c05f84d514ae0f8c85d89031072438452c44d594ae294c85d88fb08224602239ca630a1e03a459a84d508e62d9226ac0e909aa2cd2287c50f01d2294a120cf7904823df2287c50f14da175452c958b07c2149634b8a5a8a371ba4318450f89aa093452944d5882251d438d91e901a610448af869723760142239ccb7172d11b633c867d08e10dc616d83fd11810ca65368a5f065229aa19ecb51074e2e32194ca6307ba471c47d90e329fa2992184c3352a790bf6ae994f502f90b2e34b8ad085831bb491b427b8a5e0b8417e414d8292051c53b412987ba1004094814d10da438c47e83292ba905464e0950e809b032c02640a38a1e05442ed80a32522000c2ce841903ce0484160421f87b60f6455141518b3a294c0a8821f0b3a000c52b8a6b09a61ac4065830914c905460a89599014610441b8821f82a2167405180032b32540453682cb037b282cadb417396aa09ec57441518b3a05440b984d5067905ce0a8859d09aa028c2ce81510b7a17242f188b521c629ac7f386352a3e2d0a0a8c59d08da05cc00180a3037a10342e485bd0bc646bc8d686e102a2295c06e83db090629720a8c41502a105ce00185bd037a10342e485e3235a087c45b88bf11fa1f7c0b98a6c88db167405195010006172452b81bd05da29b2235c4012be9110e11a8264881709dca1e43e7904e046a1c8c235271a0ac2012c01500490a5e11e805082af038c1f340a3852e055c051818b08e50a5e14b839086133f9c43486c4852f0a5c051840b06124cdc071800314d6301448890fb008a295a205c0a30316171c0ab81ed052e000c24c8a710a5e275214bc2970723055c0518a5903da062c539429781460a5c46883098816055c0f68480852f028c0c5829685830b2c53642978722000c051830905820a5c59b42c1852e2c9c1608b28852f11ac14b440b88da294a184c30908d6282c5a143918146062c2218157000607b41c881ed0816171caf090bb11f6438c6cd87b10ec62eba221c15703da000c0518309a5220e445059291174e366c4ac95e0859729741608a56852f2d4c5cc89590c69055e287829702ae14942ce8b5e852f028c22181570596062c292851b0a4a0a5c2ce8b98852f09b41f190bb0d6623ec481815310720c2414b444382ae14940018aac8723167459b41578596000c1c8815715910e46051818b0722) (q (ReplayFast.packedGroup 6 0x43e01b802915dd0336014803715de10b457c85e10266072406589ef089e4c4c2ef4067817618ac1764029819a019c0f7802902a2043c1ff81ef09c9054601480f0821f139c55640f18d2e2a8a033c029050229c2014c697019a043c2e481ef005203c40af886d10e623f444b90bb09ce2c5a014c10f0b9207bc06685bd006e177c34b815107b6054c0af8873112e21ac27393b7227600a4370854d08ea04cc1de831704461d34021806701c1057e1ff81ef2a31054e1ff81ef0b9211ba0a8c5bd07b609ec0f78ad902a221cc44b84e715a505460f783db055e543c2c98acb151a50941a640f195b603c4569410f821e0334140869714ea5504439889709ce29fa087c0cd0bbe0a0434b85dd14ea0e3c2168a872b36089447d8a7321c65674087813514ee18c43ad95d4821f05ac24840cd806e0a0434b842d14fa2c3c4cd8ad0813b0c8c035c3fb2bdd00de01b806b006213aa035c281006e043c2ee8a7903fe1f1485f8133019a14b418b80470a02140ca3e859515ba2bb4009809d065100de0ec828114e2172434b8aa3043e04cc0878037156a1e3c1fb831701aa0bac0a89541071e011c552886b2276513c2a7815f0052004c87586e1155a100c03580830aee09e48a58aa0806f043c0ec828114e2054c2e48697043e16fc2f18037156600c40b640378b7e00da0a9c3ff0d2e087c45a88bf09061f7c5528c8d08520dfc0a983451541076608785c5066a043c09985df289e076443586972a820d362cd8ace83b304cca27854f0052503494e857d0afe07642168b1683b30f6c0a883ff21c60d3437085c921d6076407183770b362af48a38ade819b0fdc85f86c101990cd619a8281006214fa19ac10f05020cd2296c1332626140c18b433587b62a1486d8a7e821f0a040878aa703de29c2087c281021e00c42cd8284821f043c2968af715e210b457c8335130514b60878529850229e2087c28103de2a142168a87021e1f3c53f4211802600d20aec40d0421004e0ae801288df14b423741ff954e07fc57c42818b220c2c023416d955214a4556415b9dd215bc81241239dfa15bc84540d781ae1bb43738ac6822f1b9c38c40afaad6045c0ad816d015d045e20c828103ca048cb0685af022d18c61cf8ed48be3101c11040378be200da0ffcaf703fe2bc2315c5c914f1189602c8f9e8c4701fca6d4265846e099230ec2e11521186e8f8957c8c271ab4225452f8a5e20344ed89a28c1f3bfc2b7908c8c1708dc04f808a8c1309dc9c8413f8a9e04fa16ec2dd04da00b453245fd81da2c5a2fcc0bd006917d64dd8f38821f043c54245f18e1a1c4c36f45938d2e2ada12ac60f2a1506160c2869704aa478c56641858d2e095456683e924ba47a40c281cc85d31dc4174800084ab095455b82550b2644842d6c59d14b1164e12a8ac90b7e04a40f8911314b1095612a8697085a167452d42558d2e17c42d68ad30616011c12a91711545095634b826d05b609543b08acb2ac2164a2f8c6970b8a2b6a2efc591008d17162df812887970f2c11645ad83e2296a2d4c4091f2916361e193d2822f0f0c08b43038b1a17d4181458d8936129c2548df08ad3373c0d28e9a8a773a340cc8db48a6b37fc24a8df68a4701742324519810e05f2287c669007909ce13985ba89d31b443a989e486e310341b844d58f7243c2013c2db03d6009a218c72505a50ee62879182824f0f0c50f401385f2049c00940bf87be02fc11640d18baa0342196c96d0f61025e1fd81eb012d09e613c9147047e0cb494e4391871e2f62184c4150721026e98d837c80930fdc87a804880cf019c02d4099880255da019c03314d2026c0748099226a298c04c87ef0d2e1eec5358a5314ca29b41848a5a876f0e147cb409994c603a40238697013217041db409981d202641978a6d01de1ef419780e902020fa438d8edd23f657dca7a92330bde150c3969483050a11f4309409994c6026453685c10d2e03a402383b794a6296c0bcc74b07c2010204cc7bb1212011c2f780991f0a486c081840f02f1026602395f723f618fc48487bb07d60264475896502f305e41db433d8dda0cf21dbcb35172e2d944d58b7a82f31dc428d90c502ab1d841db409b8136297a079c9591f35026e0bc8a690066298c04d81550d2e0f74200843111f6241c87187df1f36011c948847301e60ee2239c54f0bb222a426b80f701260144a2c8244886317048b28a5a8137026c0aa43b994ae297452c83890fd5055634b8a6509a210042e8815514da170452d916511f6438c44c8f9b1b3640bc3d9804714b21d6c37092690c0214842a18467253a538428c41558f6e3b741fb84d3217e3fac3f794f5246617bc2a194830e5a0a1423e8154869f1acc1a790ba876f1d8c5bc436b89a2148c234836b0a321b84a32437784da0b6c016c5d500590d3ea0c890282f3298c52f803314d20ddc5358179076e086420c84170482040c5af843116ae434c37380e3274e13a41a78046876f05e416f83fd0452086420b8a5c8433176410c924e869f15ac3b28771207d08a61c4910b122a1f7c48890fb121e21643b193f107720edca598229069d10c65af840b8802088626886e7044105e652f8a6314a629ac53294fd121e216421883ff0dce13445bf81d301de038c2ea840b008e175c532843109a21b9ca7e89110fb6145c233890f10b2) (ReplayFast.packedGroup 6 0x2c4c2058b1e8147077c2f5409d8ba20822018c3d90139004e34b91e30146042c00980310269042e051842d02161f045d58013026b165456740a3802645c4051842d08022b6c56880f31545028e5668013a3c6028c009810b02ca04d40b3818505d640ec486859511fa45942e081bd0bb202bc15d8afa837b0a140188a7c830b17343b0902f121e2164085842d08562bac54383c111561764a37416781460e3c0b2813503a210b40de82eb125205e42ca85c1050a00c457040a382ca04d40b383e10e9606140098add14f2028c05785c115dd06167de8179121e170442c88f9187200c42ca8c3682cf042c0b381358026042c0b2842d1cb606148b8842b212a0f1409a94f5244a070c1588a6e838753d491281790b820ac454a41858026042c2168e5b085642541e28a9f073e440c91282b0826b04cc14e81350b5e55220b2c761021615ac0b28771000206143ca87c1026645c484a940924c217ac2d785950aca0a1427f84bd2ba653d4a7f4185830a0594085842d0f8206f4a048a86837b0e3c4948aea830b0594085816780262b7457c838507ca24a453c41658216004c20a8e5b085a04cc21590950f820f142f585af0aca4994322875922ae53da085c00315ae478c0b281850216059c00183e116162b9c3a585c10145059e0b28167030b000c01885951601059e001816502160f840098b0b0e9617043cd88fb11322c4c2e58a9b284a0dac58041658052042c009874b02ca000c58f80af15060ffc3a390d51561059600187950f8e2c7c58586ad1626152429385388133100418f40138026444c55b91e3013104a616f8228813304a40b3816507ba444c0098acb22e20e2455182db013105968898013159904a60b387952226004c566816515a22a34094909482cf444c009842d15b50596889801315b645c45519257069d028e793879a812b000c56b40138026025409980a282af4e9c0f280ff878250e2051c5d903920c740e5409582ae03fa020c485012900b665b8afc8027004c016841d103645c4ad04013805a0e3c0518401083a45c484a8013154203cc40d8929157e56540948ab88027028c016909522e20e3c3a583e102ca563c16d804112522a942e08013073e2aac881831882cb206c016415780062b1440d82db22e22ac2016d1e314f2028c8b8802c826b4254215813300260c640b381b900f61632016caa7157609b4204909515e203cc01689ab15de565456e8129aad603541cf9103042103fe8f18028814703fc21680a310360b6c8b88ab48217000c2168b2081ff10b456440b980062c82051d1e3085a2be2032c7e12bb100a657a80038652019401481f103de294c07f80470642176c0018a590126028c05c400380ca00a40f8832901fe011c34b8a5b03de294c9488a5d0702000c1e58a5681ff0ca41a64029865200a4085859d0d2e296c1b48065026a06f452e40b9915202e2014c129005207b457c802981fe5274af880290642497207fc157038603fc1a4802882af055c023832102ca03fa0abc1c3030a055c56e89d70652297a0abcabb03862bc42ce86ed1b36297c4888165251a1f6c0ab8aee838701941fb8454825304a40e181eda3c6167453641c395f204a6085836923c612048f18065093216440238003025208941fb927d188e134c3c780030d2e01940f68a5b062e0f7c52e81c30822171c11191c304d6457c1ea882709c2560a112c697188e046426980cb0b8e089453a8a7314a629dc5388c0507060bbc1ef8837121a1a9c428831313c9089634b85c700ca070c0f6831714b6296452e83df052904a68f183f7025254a4111d5b700c904a603291e30b22011c0018499090201940f6831705ba2962085c32901fd028e07b94e880cb167403240738dc20892012c271082a09840388271082a09848ae823f004a01cc154406580ca0ca42928a6d0b22171c92485bf0252011c47d890514be062c87590e3112e294c9cd90f70bc6144c532406580ca0ca429240658446171c03291e314ca164402380a3031657c4529898b14d643a43738fe91fce038c9fd85a7122253a40a087db0a2e119cae5944f00a2182c52a40658502042c1a0804714be299452b80a3074e0194535428186520d42112c6cd087e09c4aa29506844716741bb856b04460ba4140822485d30a048fe82e884470c542b58281030a0ca411143778502042c52c4017802e0c62032c0652b950a062ce831505020da62c8818b008d0a0618a859106820a021a8c2eb14bd0a061408a5714be05645324315862a0ca4240431586a216441a0802906290d462d685930052478c1a082eb15750d362b5925c868b43944898f9a866f2bac4978ae0866b0e5ca004329a2e200a2191c3c5272101860308a6a8643028c0018028862f00a452b410b868200a205dc0bb02150bb63338378855f17f4564427b80f205f213cc3c32891078623e828701060782112c59116c1088e5b082eb16b107fe3b0836883b3159c25c856282db119cadd4165a1aa00a20afcbcb0a75054e20a8810817f0e3c05f41518ba61cd2048c5b1012102ee45e80ba821f176c0b2406b87b201aa066c415087902ee1e7835080cf0f1c19b4037a84e537c2a887588053478c0148aa7006e00a40668151021e04cc1408591008e4c4c22780bb00ce2be205dc5bd0b920c5c06580bb06422bc20a8c0290a51))) (q (ReplayFast.packedGroup 6 0x59c0e8828511fa42ec58280910f761fbc4b2832281230244875886b11fa42ec5828697085a2bb40e8828507b62dac95e416982d2074414286971866550462483e90e36478ca1e80030182166462a85d7020b153c1064091812223f485d8b048123041426f816700930fdc3c781d1050a53cc0a0939b01c609fc34b842d0092000c4af946b008e2b7c2eb854f041e1dac2dd81d90c423ddc048875300861edc8ad86a10d4608c48c18be903aa0992082c16703a20a1447e90bb021624543ef846b09be1c040e88285160a10b400190ad28d62b7c5768105008d042e0e8828529e605042068fe727d63e6c3ad810b069f083c627434d95be00bc88f4349874e2bf20afc15f00050d062d885ea865310040fd4325ac521192191c7711e360002190d4fd03790c7e6cd81bc861b07240e5948300ee494216dc0b903e307c401282db036a13540c542db83e20b6c0da41f183e202e413781f8860f00a41148045055b17440de426f8b32167c023821d02cd031e06383d4841349f418641f183e2082405c8307031507c60f88209844a061c137938083e300943dc82090ec60ab434b81f0863b0f3ca6743178c0e596218ac25525a90c4e81a8705206d0c463e88fe682cb0594712430b804a0c2c5e38bec86171abc3568bbe8137105404d420385d6080a17dc1891d590bae6ab805d21dd0ba61748ecf03323752174c19b035e36fa089c60102263dda0fdc3db03f6109a16dd121006d092e1cc8ccc8463314c61180ed176906960d284a9094e123c6fc41a58a6a12b424b9084831f307c62580ed176105ee1c9817a82c7141c0b1411f823e414a087c10f09f227644b5415f9796057c0d2818f1b79084e32287aa821f13e4087849f090e37e2087cdf1092641b202ac41d0309009602a8b23021e0fd40128a85042610b434b84d3188e0c3c5358ad9064a2ba44eb8046821f084c0128a8500aa2c8c202810e808b1004022410f9566084c0128a8500aa2c8c4848af715d2043c53583870496011c58a85d10ec640bc48a87df045a08c4563424b95d2084c0128a8500aa2c8c4848af7021e29ac1c38ab307b621d41f2916a821f092c1098025150a1764a04922722e6043c46d80468497084c0128a8500aa2c8c1fb842d24fa134ca1c93a7061a2492118c025150a11cc109405580aa084c01294091509015602a87950f81015601280e9150900960128a6b23c6009453582db060200da012c2dd05b600941828ae8804b084c0128af70bae08c40c3824b23d21c6c02a854f0bd204ac174875b041e18042a9838b08a20e9418880c113761b6c2dd81ab18f10ba616d82311646084c9f5859f121a090c47e94bd1619092e1188b23004a2bdc125871b0a9e084c2eb85e90426175c16d940d11f645942e08b0d09ee0d0a125c7ef0425009610985d7004908c61098231008e175c1258af7004b07ac16d854f004908c61258af703d60b6c11895da8497092c16ec599008d092e10985d7049504163dd90812bee1d342a785d7245e1e3c2dd84f5020a1dac30084750a8d0b6e34b8ad885b312dc78c42b180b24e52153c3fd02510a7e2bd835b0b750a5630194c8834f0a540d781a71b650a566e081a51d2106de0db930485031ef4475426f805207ac0da418b8316478c0da418b812a089407481f904520ab2074c18b008e004c0748599036909b62fb953c84d70eec2ff870d0e2a42ba11fc2511da100ce4f283f7053e134a001c003006508a600189c6844b000c573422380062b12109c003163d08460018b0a8413000c62041f980062a0a0f8c003186907be00181f883db000c55841df80062a6a0dec003162506d60018a6882d3000c62b410b80063142038c013008d00964108532801b0034aa2802507e606d2012c00d2a8a10549fb802500e205a417d8160804b1b24aaa400d867e02f41f9810b037a0034012410b8216011c8b881dd80061664019410b87e654a43e083f32a520cfc07187ef0215070e1098dd2837b1b2401241b584e2554c89e4185a22600da0b6c91321ca24443ed85d301da1bb42d4816d0a3d06062ec924f254a03d20b4c7910f2600f20b2cbd705160a3c70f412581062fc207fc45b28521e842b140a38026011c94580ff250d00de01b8013008e175c0b480a302ca0a742a78619024905a60098047014606f20b2c013008e00dc216926a814710b401b8013008e175c0514133a2a624543ef8136806f004c0238037026610b41de9313133a12fc9f4818102d104ce0098047037a10b401b91710026011c099830b038206e40b2816b0d160eaa0b2c165038500de0098047085a061401b81df036a06dc1de854f085642549898619078619149298465248e07742c441df806e004c02381bd82660ef484a93130c4a55ac0dc81c901aa11fa01bc185085a45c4009804702660ef484a931308ba145401b845f04de032c22780e10182468c0de84b3030106f60dc857f099614840018ab1164227bc58541bb863200d419181cc830b004c02381ed030a05a6099854f212a18640928463037605a418c41858006004c02381ed014e06140ef842d026614549e081bc83db04cc0e041df885a1f0a0e1c00300522b5c5588a83163e2c841ff874b226506f64e39068830b000c1c88be282cf000c580416580062b5c1c78af4826b0fcc16c83b5054d042e0018af51616) (q (ReplayFast.packedGroup 6 0x3f9c59441b994162df20daca650ba2037438d80cb07d247ec3dd86a72a4e23ac41b8b5681bb009406e8a5c834f3bc40cc8de6834b09ac2ff81a5062506460c88016834b17fc384870f2071064633980890bae44520c1c1c10306000a0c7cd150336069a0c5c02d0b06456c297415f8372057a0bdc67d005905a63a6942282cf0c0c266802c82a34d641098464825f00547d884f30655048601685371ea5043e6ec934d059d02e6234802c815f176400b401183ce07944a580111ad902762a5809d1c420a2c716409d85120a3c7e74099802e025c2ec85ed0e02026404b922681330b6c3ca80e90f85025e2a08016812b05ecad4409389c614c2039c6012abe0baa024c4cb034a00b201bc4c7021e00b2014c52f0059005e34b8017009202e404c8017009202e401b80950e96500c04b802928ce23ec871831f08023e6c1118093008d00de04b8029006e02540fc8bad21aa111c2e082108093025c0148095006e06d41c683d900e6009402481f9175a4af443590e30641012600b8097005200dc0da809507b20274112835304520ab43a48048813b025c01b81b525220b72039c097006e06d40de826f002e17443ca870103e20fcc04b8029012a00dc0da838d07b22eb404e913b00e6088a025c0c50889005e04b8037036a0b7404b80290802012c0f68095006e06d41c683d9002e1e540578121055a176c02281bd0eb604cc0f881772535048604b8029012a00dc0da838d07b210040258017015e109c43590e321d607e49f590f703fa4e6ca79875b0dc2089407181412a42077a057cbad24fa024a00bc0b9012e00a42008095006e06d41c683d9002e0504057842710d643aca7981f902ee0c1a057c097005200dc0da8095175a4a441258224802f012c04b8037002e17cc5d640178172025c014840103da025401b81b5071a0f6421381fb10d6084487181bd0ba240bc3ad8283012e00a404a8037036a0e341ec8401084e21ac87181bd0ba240bc3ad82930dc243ac02581f903fa4e6c11280e307e253a41228051002d012e0f68223037a025c0148095006e06d41c6804b0459027604b802907fa025401b81b5071a0f640fc8bad271502662e090d50421025e0c5914f03160e6c0ef40918b3e00b2024c407065900b6016809107d2059c04b8049002607cc02382c324d1012653080990122059c0748285005a01240854099812203a453d4097805a02440b380e9050a0c8c024c5d7048500b60168049050a03a45764049812203a453d809707d2059c02487bd0872103c56f828101d204043de8099031e392204cc7bd15fa13444d586ed02a24304023409782ce01241f48281157901265818167012e012434b809d013254f4567409d9206225447d804901221c6c06580e9012e02742e0844b1766438c875809101d20a147de94f327d605043ad834e813b438c04880e917623f9c625404980922c1204cc697220e30c2024c02d00921eec57640978092025c3dd8090812f2c143568afa812300b457640498e023b7a016c097009200b48978401046202645548afd0ba205643d88045157a243447e90bb15f6024453d80af0d2e2daa04cc09914f602460ea802d009244bc1188167083a0c0401b809114c1026657e8231005a2aa40ac8abd0832059c2ec81e50ec61d8456f8177008d025e0248b04805b0124200823102ce2c141ee802d22e22984641886b21c6024453d824d012d02462008c8310d6438c1c685d50c3e4fac04882fe812f2af46cd8afc805b2b3c8898acf00922c141ee827f0462298404c8a7b0baa025c56f8169005a2af204cc3ed00922c141ee823102ce0c3c1268adf157a0e1c04e8afc809302640b3804907b6009476e8aa8809304bc090841d15f6012453d412f82ce10dc04c8b0282431004118816707ca134c93e80b515be0c8ca87876310d6000487187af024210dc459412187ca076493e84d30bb21e3c09080e1274e03048d8409981322a4a094c761008d026604c90d5155208c41a4409981321c042008231160a2bec1ee91c70322241c28e911b0fbe45c4006842700060e1c56f4099825e059c56f8401046202641f2851d02521bf46104099813229ea097c167013204bc20a86a914f504be200823102ce147404c805500064fd443590e322a60fdc1878bb2813308c42ea81d115be026455e89ff043604bc567839307b60bcc001831b15510266118954701310746118841d2702061400140998baa10041188415056608d404c81d110d643ac871952b03ae4fac1e7946c813308c41bf838f01322ffa118c16704620a142ec9227048609242a34231850a08c456f9291083a1a5c02380370b1d08c634b823084970f643b1838908021d2c4b6885d0b4606847d64231883a00dc5678a6107b21d8c1fd8b050e9625b44328afc8407080c85b877f218d080e3c2877b217107460e88285257a55041ed8bfe83b33b7445941d58d2e2b3a085d0ad008d01260b384df03a20a140248adf0ec651f49f580471226175c2a790e529e6050410785850c4e19bc4028202809307441428167009203cc435810b15522b3c549813d049505a619d8aa9069a2b3a085d54115d903ce2ea840d21d6438ca7987b11f7a02460a081d48093059c0e882850122203ca79814110da243426f85d5081a03cc085804904fe05a2079c0f30f62075614680468123) (ReplayFast.packedGroup 6 0x1d8c3d8854f0b76133c0b68aac81ab1fbc00b40c7830a295a009c5990026295a062c0170a82031400187bd0fde0422062c0170f7a0aca05ac40d0169029694e80a4817b418c82681fd20a902d6268833c814b3ec401440a3a0aa02948264099a61a0e140a14079818e06d2037c89303d9004600b80e9030a1a5c03790d501d200440e59141039a035407c959501ea0c3c03c85d90752489c8d9853d0a0213fc08885bb0632153c2af80470f5617ac04c93a7010e0ddc11881e68133020c66f8028802301bc03c85d907820f141e392512922079405180db0632004405a954d02de044427d810f006e02642108694814717641e083f724a20f1c03790d501d207240d692270a7a150405180f7018a02f4aca832b052a16ac0f040a38bb20f04a48824480df01bc8b880a280df1a5c037407f960e2c3c1178abe80df01fc037800301d20ecc1cd8f3080ff01fc00180e9002e2a545488a8d071a036405a8a8f033a0fcc12681cb1516046416f80251dba013454f419dab2a490426b40d981d201bc03f80d924fa06a20abd597063d01fe074801721a617640ab86b900fe0674aca80f7048906a60018a89153e2a545488a8d071a0ca20cec01721a601e4269806f1b9217d40ce8521244d06760e481cd078206b47998f37065a00b207ac3cd078e03d40e5406f80de005c2ec800301d206a40ce8231008d0676074819d00de005c239959483530aec0dc8024833b01bc00b8157035201fc1859439038a01e400180e9076606720d4c01700f2000c0749251061e0ea40d4439b81d2333a0abc5d902ad00462ec80db063213dc05a810d02de4efc008430b833e0c2c1c3d409002d0c2e00b81c9039a0f040d684d301d2337c00b81cd0782176435c81c909a601e4037813b00a216d42a780f703c2132415682bb024a1b6c06b830b207107860f08282835b157409d41a9835a0e1a0cfd227002d01e60cf8079134e522c0e4419f8bb24e9c0f280770782523a0cec19d0352067c6db419d9bba0674754406f80de005a1c3c1ab1bb901be1cd90d501d245c400183f3061e2a3c548838721a6034c06c81cb01ea09345458a9507f20e7c023806f274e038c54b8221045e009476e8a9e87370fcc86a80e9049a0c3c5478a9515222a2c16f80251dba2a7c2e083b707350e7e4eb839b8d2e2a321cbc695070a1a321cac5731dcd0e4606b90408713408c0fd902a870b1a2431d86390452355c02340bd818a02f42854383870608940169072870737f40fd8df486ef403c0fd901086d7211c3e087ab078244e21b4c4110866211c89c435b86b637bc112906a86b700b40fd8df6841f083c00b426f8aee3832127c52324b204fe301813f0046460a124c77f20c107ce13781f3049e09246f3426fa0923794137905683e7378c0f9904a86a70d4c11181f91bf50d4e7028225211d0d4684982251c110d3e1a78df304d638121a7c02d03f241f2063c0c70b750d361a68dfb03f637ca1a6c02d044a41ba10dd09d0446421a108d05d1bd2086c829413f8c0a118426e40a5842237aa01ac53d08b60bdc261816700fa029418c8035237e031430440e781ba005a039c201239a24242ec92690656136427980e72bfa04fc12a833900e50a16279925884830904012409d844a0272141c28504d60a0a1a4c3c126390cb62a1801680c3018452f4323882a09c4a504123824615c42b68ef886430c842b8856d1c6d0c8673d856f1c710c7e0f38bdb07062f5218dce0704d637d2189c3131cfa084c73b431383e2088c73a43039c0e088c6fe40c181820c0a183c7430ed9012e2a78f77009616ea181c4f709b90c061808de1044a4092180c2130486377a179cfbf03050bae2eb832a85cf180c78c42b5856a4d9a140c62d05010b6e2938024858710740c2800303d629f208fc0f310d5041e083856f023d06666e581991d810afe00081ab032a371215ac25104a60122159c0130fde011a08bc527022d0ab629e91be8543005c2eb80470026166452f42938bde005a147cceb0bd50a3639e850e851317bc2f584bd16e505ee0bd8024850b40840fd90268507088c80e4281890a238a139c48508e100b6251802c84df1294016426b894200b2132c52b0059093e24f802c849312740164243895200b2118c597005908a62ca802c844b125c0164223892a00b210dc4930059084e247802c8423123401641fd891600b20fdc489005907e6256802c83e712ac01641f1894e00b2087d17d021d06061e98272827704ec0c04133880204ca0f7c271049d044e2eb811283db170430941e7857e2cfa0efd39d2bda059a0ecc63b0a45075624d802c83a3435400141c1851618bc15a82e71086210446988150bf506f629e801683732a5c54a8a8924e22a420dac5050b75053e2b084c88213061c023859901bb06d453286e70e36000c0a7850123f614f4016852101ba101c86a8a5714da0f8c3578109075d053e06e833b0006435407481b50bd217bc2e185d70f76011c0bf88770ee21d9c487891314a61cec872814f0b9e3bf452b8a6d14ca0f8c35786e70a221b7c2d28574836b037400180e914a6009419782a114b229944d5804681bb000c86a8a57036a0c0406e8a650dce1c04074841d14aa20cc1d0810101de040c7368e45072a216c40c81ee836b296c06e8a6501d20f7c52a81b503721e5c47d90e31416)))) (q (q (ReplayFast.packedGroup 6 0x1bc1f983d1079a015c069805080df005c8b8804d0042002411e804b07520224033824d020d019e1f981cb002e00240338089010a57ea033c12b0261015e13883d5002a465a010c017001208e411b8235042e01348b883f304e209340a583ad0042015c03385b50b6e0f5416480c90aae04542ac87770019019e00b800907e608d4126804d046e015c03387710bae45c403794ed0b0901be00b8009046a1dc42eb804d00ae45c41d6814b042e16042f4917108a201ba033d171075a052c1f994ed002e00342eb85868043002411b821707e609c41e483d107ce3f4a006c077008d00268b881d1002e45c4006804d075a0084126800902721fbc0bf4009802e028c8b8800d009a0eb40a5802107e60934004806f24f6046c0338bcd14de4e045474067802e0934006917102fe49ec1988021096245d40868ed90a9e019c0924009809a00243e040a3802e028c8b8800d009a0eb40108267070a052c004824d025e12d403784bb02fe175c2a7858324aa355a097c01722e2003402683ad0042099c051868b00124982051c01722e2003402683ad0042052c1268fd3014604bc30b82d3096201ba097cdeb0486417a051c017009a0084006917102960eb47e98267070a097c126806f02fe12c476c85d7025e153c0c582d30e4a028a09cc4f1035e066c6e34125802e45c4126808b05a605fc13e85d70b75017e02f802880af45c40e8404b82ae079a010c017004209341f981cd29ae0b4c02b812521aa0024006804d22e204e4a008257009504e600b955b13961c842f74125802e0fcc010800d009a45c412683a9291e01f4025405780fa2fc2025c14b020d008600b800d004245c42eb8fd3009e153c2c2845124d1008600b917107e6093446294888013005c0069171049a00840049489021a311a004c017024a175c00491710096015cb0785548097005cafd84b308ea012a092c01722e201341d6814b0ebe000c1268047006f05fc3b880768043005c0109171001a01341d6814b0ebe093401b8106823f57ec00b4107808e05fc3b88106806f005c2eb878f22e21804afd829f00464422010c01722e2003402683ad0ebe000c76e824d04fe008401b86ab08ba12bc1339269075a052c023817f0ee207fc08f81a70ca63fda01bc017004245c4006804d075a052c3af8003049a09fc01b864b0c061994337847504ce011c0bf811f831e08ac0d382e90ec218a47798de91fee052415140778ec205347794037802e00848b8800d009a0eb40a5875f0006093401b804b88ee005c2eb878f09d2153c0b492ad0b7600f426d8050806f45c40bf806e8043005c8b8800d009a0eb40a5875f1dba008402582b9006d012e00b802122e20eb40a58edd0cca00de2a381f280430fcca018150801b0034010833f0272005c22c8217067e55143af83f31dba1e3c138841504c2012c08792d106f2047c04780171dba0fcc03b823b006e07340e58547054a053c4f2411f84b2198419a4037806e132c0a84021801a49f48b88021188e00361f9800d039500a6264802881bb0b4409282ce801b0034a0180dc823709c47c9913c823310bc00b404b802e175c02540dda2e2008602683b3004101be0cc811f2005008600b83f3039a034c138841504c20b44167802106f20dcc17c811b0106044c7ed404d802e0fcc13891e908220cbc86790d524360134505806f2a86455498382f1055101be026871b01a60a5c8f4404d802e433c1bf8411243647a408c90d522e20374126807f009a01bc575830515b501be00b824d23d20464208921b219e0dfc86a807f009a0cbc012871b019605ac5658fb3121a01bc569416b802e435403f85c123d20464867837f065e009438d80cb2a7a240c44a81ed20122b8a026ca8714ee013453a40bba5a202ea0a1c1b12a05003686a800c8277020c8c2411f835602340d78198822301cc30e802482130acc00b40f983f200b483f40f7817e0bb434640f58486084c0ea8dec817f1a541c2915a80ff0b2c03f80bf15de0b0c05f8aef00fe29f406cc0d9002d02fe03f8a7d23c6000c05f830515c102fe1f48ff1152901fe03f80e915dd01fe03f804703ba01c403fc69715a24a445708381017e03d4001917100fd02fe9488ae10d2e2b4400b80bf07ca2afa03fca312b4e01fa05fc017054e02fc0128edd155503d600b89d7008e153c07a83c1089a073207ac219249e04ecad281c881e33bec2b8909a818f0aac039c073018e01cc55380f10026011c07a81eb14e24a4455280170d2e11cc5518aa104960a9c55a87b7004903d60398aa70726005c07a8a7101ee2ad408f81b281ef03d45388073154e0e4c0098047002e03cc43580f7257903d60398aa701e2005c07a8ab50f6e00941fb83e5061e2a841538aa481ef0b9410f40f580e603c400b8013008e175c3ca87c105760242078c01301b7035402340d9823e5502039c013008e01cc55a80d907d6484c00b4073802e004c02385d701b629c49489337154a1fbc07187bd080e009403991731556088455640738fde1ef49139291005e01cc2a340db802e1fbc00b840d0bae1ef401280f1154a03d452b809122e62aac556925f01b503d693485d702d60e74afd929b037e19bc16c40f18baa217448688fd002e49a406d8aab0402082a06dd53d01e1036600b85d7079a0fe42088413081e2a845388aa50baa) (q (ReplayFast.packedGroup 6 0x53a00bc0b5008a025c1968151005a1a5c23280090c0a03142ae80d10192041400b91b30399005e1e383c1012e07bc00b85bb040e0b52068c047065a054404b80cf8462000a062c02d064a072417e815e816b03143918151065a02c40228097016a55740f78215001102d60228151065a02c40b980b5046e0d240e640b582a20cb405a40c5808a0544196817300f70b4c03d80b5a676079a022c151012e000c290807f008a033c06281eb157602d457840cf94e6025c03f8a7f02a2000c0678a791b36243448a88fd0fbe0e4c1168a71025e2a1ca5e847a819f29fc0a880d10005011604b8151000601145398a7f019e29e4068c08522c60fa4059843914ea0dfc2078a7705de0b0406d40cf808a29fc539809700fe054400183fd1b360564486891514e223f43ef812f19062a1c5378a750b820f7420f80cf28cd011604b807f018a034407685d502a2000c0398393215a0f6c02282ff008e1d6c0a0820e81db03b4097939b21d621ac04b8151000607dc1a340ed825e031404b807f02a2000c15780d10b820abc079844701da164a068c52115760344578419d865a05440cf8003033a46fa0cfc19905b906460c89115010e0df20bcc7310705035e06b858a82d703d4158804882a304240428184827f1dc4334876d0e860dca079caf1162e07ac1ee8393257a03cc435410b82ca05ac53f815100061484085816502d629fc0a88003027e14840f581bf00ee0a4a0b5c521033d059616d807e827f148409f807f05b605940b58bb70a4205e4085c0d3021505ae0b2817900fe0b6c2908b1714fe17040d481bf02d6034c02341a9925e09d448341658a4203a40b2417982f203a4290816502f301fc16d852102a2000c58b8a7f0b82034c023816b03d62bc20b5d16302f22b4a09fc13f000505963e0816a82a3148409fc0d300e103960e28a6481af154439e8566818f025c86a916b072102de0f181e50832531204ec16500e5026e08192d1013500b602c81fa8037006c112809c8037027400d802d0486421a04ec01b005a37ec1098e00805b006c1a9801b069a00b404b80c6805b4bcc072801b005a0a642a380d709e602dc026820d013a0e5c333855b06d502761cb86670d2a19ec1b4807304b20272072c01b06a1031e00d802d05323ec404e80c6816f089484b402d80360d341a9829918f20724016804d1c1d00b614281d88037006c227834f003602dc0ea802d1c0102de05b86650e620e5a05bc0d52bd900e60a895ec803704fc00d80e5016e06d40d4929d200e090c84e84f3043e003c01c8287008e15c478040398ad603242dd85791e020d2c01c882f24da4b643bd8eb50ac242c20d4c1b5027e006c07295ed035213cc06941b5803641f4332813f042e07a405b413f8036039405b813f20fa06d40f4c24320ed06d62a38731210504fe09f820481cb36346b4863b01c902de00d8df31c0a18ec33280b727c2119205bc66518f257b494e83390192376c6d881a909e613ec70080571b5a0b5c05b92931c11006e0fc8df318f207c470087851c1615846dd801b09e6087c94e800f1bb608642b580c90b7615e414d8dc280371914232801b003208140f481b48443586c10f866f1c1a093c8c180190649087e279826e8433011c14385711b85085e04b83968417377c6fd828b1bad04b60bf812d075908063e094f1076506c60d89395009105c60b88dfd0426380a0b8c243044a423201ec171007907fe03d93d683f701740e441f38cca0e5a07cc0f906350416064810483cf520c0e441cb9fa6311c36d41b3803a475a056c0ad0091062e00182310316011a0d8c205005e04fe2a780c90b7604fc23285230032072a0c5c0f50287032431040f581ea0d6a056c0d3040a077a053c2df14e5028606480ad014e050c050816f031502860a180ad014e028423282e70365062e06980d50a9e151c279818a828702b40a180a70192153c2b281b10881050e2a785650362047a056c1e70192034c2a784490c3215940a180ac83cf032406984491d4507860f381f103c1079e0f3821303aa41b20f3d07503f642120f0c22304d641aa02dd2a900b5072e2a2801b09d907161328024837f01fc012852715e105160648397017e05120dcc397017e0e8a0dac0c9234506ce08f854f0362151200bc28f002d06be1448016806b00d400b41ad855a005a0d4c2eb002d069e100801681e703cc00b41a38682005a089c113002d06861868016833b4ec400b419b886e005a0ccc1a3002d062e1a1801682df0a7400b416d865e005a0b5cc59002d05a68b9801682af0d5400b4151a102005a0a7c601002d05365d58016829357e400b4139a39a005a097cedd002d049676f8016822b498400b410da74e005a069d269002d03262eb801681471edc00b40858f7a005a03bc7bb002d01be2f5801680cf17a400b40578bce005a026c5e5002d012e9a68dd905a500865a98b8316622db48918b98802b06842b4400d802e16dc2d985b90bd60d0c106832d002a50e401081030f1e1b6c0064021879a16e42db85b3041a0cb43c983d30f220b3c16a91550579005600b85b30b7216dc2f5820d065a0d0c00a83d30f1e4494154400d81ae26ec6cb400987e6072c02b806f07e609c40048415104e04c2004c017004245c402683b3049a019c0378e6f00124be4025867122e24354006800280af) (ReplayFast.packedGroup 6 0x460a8800b0162029400b80ad230e062c0b5805e8017002c0cc80368017009c0058039002206646ec916717e2054a01cc0110016009c0a8808708f2022423b804b006e105409f81628023002c052802702a20ec420a8011011211dc0f780dc802305441d883b307de009c00580a50022066420a80390c3600740be8e6f06c20b3c01581cf04e20382005c0c30332054405280030022009c00b80a9013a03d402484150e561c9404a845f00a208f404595432ac6002a028c027002202940cc809d082a005c05480490e4a025439580f502a2000c02880c5031e47c402c80bc80a305440528003004e014409e812b04ee0024211800a812b054430d801d0c4639bc0624037808e0544052800300220ec404a8036815300440a894a70332009c04e841501521c9416a93f9078a523a054c011033202740a894a7014a009c00b85a11da202a40118349064650f204ec151013902f696183b28167295453781eb1521029605280b2816f005c03340b383360044023815114de2954548874f153d028697e8004813b0ec404a8106804f0044013409781920b72013c151004e000c00b8096810b054409d4027802e0a4c0b78085016a005c0a881f514aa01cc5378a91004e2a2a005c15125860ecc0058ccf0139023634b800880fb0134010405980b217e203ac5470159013e26882328073105488a9167021e0f3c21a401f807203b401c829300ea013c03e80411ee2007c086960f015e02da00fc173003d01f600b817a809f01d41498045007201040c380b1011a014c128804f030e005c050897500fa520c0598f711e5e3d047928f7d056e3872059c1891d6e3aac75e870b00490286090818903423aca027c04f08a2050c0d1408d830e01d4149804500720104046804f08a202f40c98120811b028402040758072010403a808d030e02c412e80a1814206340c98e9e81430bec7a3408d8072394c1498017008a00e407680b104ba023203ac03901da01d4058825d009e0a4c2288017008a023605981d100c20e2203ac03901da02c412e838504b6013c14984512c1e07fc00b804500820434059807501ee138a03ac0b31e8e41547fc904d20363eec7398025169e074c1708a78808b0114149405381da095c0584045821200e4029960f015602c400b812509fe1c6c0e683c1078a4f4408180c6803f007c7414039808a05c401c80752146090c703407583f207c47014045808a01d4046830303f20894848408d81f200bc1104075808a010403a8571041e011a03ace1103f242e2022c045002e01042b781b9008d01a68f180e6808b005c0f981b9017e03c40234041837e3bfc00b803f037a0114781804103e63bea020c467008a3c0c0df8eff007e06f400b80bf008101160df8eff007e06f4135822303f23bdc77d8dc706660284123403f811a3a4c0348dc7007e3c0c0df8eff008a12f477b878b1dea03b400188a110f2476c25b8efb0ca216643bf82731e1a01d49418ee4811b01a46e380ed009e02347708045037e3bfc25b8efb097a3bdc01f8f030f163bd411f8ee51dda01d417a408d807e3c0c0348dc7011a3c2c21d878b1de9023601f87851e0501a6046815f007e3c0c0df8eff011a06d401485610f0a3c2a022c1bf008a3bfa01fc1bf1dfe005c07e803e8083072477d403f9b8e06fc77f80170a8e12ec77b803f096a3bec03481051e12195c0d58685038a071c0208f0b0fc6476c1b682731e1a15ac96a41ab837e3bfc00b85471b8e06ac0df8eff096a3bec00b81c71e164c840e4cf0d0b1215b402341c7837e3bfc25a8efb00d212ec2868ef6820b371c0e281bf1dfe12ec77b803f096a3bec034850d00823c2c3f287e3107a476c1b68f0d020a0a0478341c58356371a0dfc521052506d66e381f901aa06d4786866f0f0a4b5478541b5896a1dfc78141ab83563b220d4c57722cd02e60438e6e8043011c0d1812509fa13fc118802503a2011c0d18697217e468401080b9212e02e47eb8e2f0522295a0d1c19f008d041634d8104833f08c414181e1002e01c40cf41a19d5e07f475b419f81ce07440304197816a02e40234185817202d20c1c229008d05e680883952031056628181a482930c8409dc59901dd02ee1bc8e7f024e02ea097c2d3082a0b441e78277226e10d207ac4c501e9041631f828c81fb13042a340f3a3c60612076c0a100e1036e0238f5f0ade3b22068c7c100dd030e00b8292816b02d42cc815114c902d602380a5802e034a04bc0d305b9017e0ec81c6808b151c00bc017012e0cb40a8801101d201141c3873100be01b402f80af082e4a440f2828706c200a47d8826280bf09a40528266808b06840278da12c1e0432006c3c70019005e022832d00be005c94e80b502760b4a05ac097065a4d5c011917a802f017c00b80b500521cc40d1405f8186005c05a8045065a03442a7855f02921cc402f40d181a2036c01180c3002e02d419685af019201342b180ed2bda0e0a076c02924e604f422b825481a3005c05a832d01a2036c064804d08fa0e0a06dc32d04190346196854f08fa05e401440c3808a02d400b80d101b6054404b862301da03f48f894b9018610541688361030503b60688045016a005c06d8623012e0cb416983b905e600a206dc32d0e4e1bcc0cb802881a302d404b815e818b45a416a9295078a539a016d0ef24a6))) (q (ReplayFast.packedGroup 6 0x29cc05386fb2215001e00081690306069c000800b000e034400080d3005e0fdc2a785bb09ee0732003c013000e011a009c069034e0242008c40d080229e2005c001016d00160f593808003001400080078b3201a2002c0c9008d000606480710192011c000800b0542004400280030ec240ec48787d9033629b434b8a5b071e1d2c3c682290cee00d2002c01100260004003840d000a032402380af028e00649f990e5122600540bf877101261d8477940118026006c00840158016170c93a938700290046000800700260014064804700220064001819b002e00a41144017819239c4735869706290046064801e800303240088771008e1d8401080008023004c0648047004242b40088021003a00ac0038013081a00142e193eb122643940eb8141002e08d452a402180260324023801903a20184150881b0a490076009801b8192011c05780ef003242b2008c013005651fc0038013081a00140648047283e076c00c8141002207440308017046a1a5c59d8e62802f032405d4007800a032402380af020247c4abf861b003600841648dd9059a0b142118007003a09e471a8ed502362cec0888178800f03240718013008e526400280af020200841668007002e55fc8f882c50592108c04080c91bb2006c00985b10032000c0aa92c3237e052c05582108043006c06480af0c36038c0098005008e0de4010801902aa4fac48990e50b9e2972010c0c901c6007e009840d008e0d149cd401d8192038c00980472932004c06480af004a006453291cf0621006e06480af0c3655fc08080050ee20c5c20a801b003e39fc0939493060e198c00e9545044e110ca6b81cc803b02bc3ad80e3003a004a00fc0c90ee202bc080875b01c6004c11a801d8166388a00dc0af020203243b88415059a04fa00cc1eb054100560058235082a03240578ed506ea186c1b340138192011c057859914a5001e00580c9015e49d41bd861b0639001600380050026002c04f85b1002a0bdc18c81ac8027004c00380050b5e186411f85b10526045407f8019040253c404f825d075a00b408a80c9004a0fdc047809b034900662d785b100260a4c003811501fe042c00280c9008e02bc2d987a50f46158c2b384b3023a048c3b8835f06b2492c0f780328027001c00285af0c320dfc06480af002e013425b81bd097a06bc0018563023a10ec0db809f002600940958135004d004e06480da800f001406480af10064e7400e800501924e740238803033e02bc0b981b300a616bc30c823f000e0c4c1498697075a004c08a8701032e033c00c872100f6021200cc4df21aa0064039801b051607c4813401b83e2423a00cc15b1ffe070410d40138192028c62383f709a6009404d8159097100160098005009a007c002804d0026006a002c019000a004c0b3802108b6000c15f802b819204a2010c0c90305006600280c90b6616c42d78771062e0d8c1af8359004201240b381a91c1a19bc011801908b64b542b3802b00160e6400585b3006e05844a04037801606741df80fb0e6500ae06480490cde4b549688049019216cc08a804b0065008606485af0042383433784af25aa158a010c0c9002e01340028013015e008400dc1bd006e000a002c013019216bc00280170056006c9cb866324c6158a015c017096a07ca00dc04d019200e4023400580da032401589dd008e004c002812301ea18ec057810100360ad40858119072e211c097401b882a16cc00582530b1a0df41e780cc800b032401589dd01ea02bc0808013008e1dc406b866306760d8c163876d0e6e00ec005868b030a0c040ec8331008a1cac392801b000a01cc121820a800b00148448fff0c5e018a01dc0c90cc61db430a877106c64e5c31d804725a2456caa1845b0db2042c4f287c10c1d00ae06480470b5e00ac18b93970ac600ec8ad845b03b900ee064802b01ae16bc9cb856300ba1dc41b1801300161a2c70681d9011604ac0dd402b8026032402380af005604b41d883ad04a600fc01d86830d16061493980f10862052201dc6ab007500fe2d78563064e159201dc0c9008e048c045810b06324b0a015c0130192011c0158097000600ec091811901c900ee2d781f30d56158c2d881570f4a0532015c0c9015e002c341868b061249cc0a440298d16002a009c013002b025c0014013815e03240bf835d06ae0d9400a8013019219940c84013802a02bc064817f06c2186c08c80c9008e16c4014804d013200ac00580b50e560964050850900360c0406f828b002500ae04c804d0192011c18082d304620902014c293002e211c16980c6802b032405780150052116c1438049003b005c03e4015815e032400e8015009a012404385191cde00aa00ac029015e03240bf8365002a080a014c0c9015e16bc2b280b90051005600185610076012400b8c47002900ee06480af003a191423284af052500de01b81c2807301042b780f0802b3f4c0e589bb002a3aea01bc195007d00b606480af003a047413d802b805600ea013c2a1015e07ac53f813314e1004601280af0202040c28d80ef04823992005c02702da009c005808d0021002e052800b02a202c4001801707ee0fbc01b80ad230e062c11881d9005a011a01bc0a5001605440588037004d004605286a5002100de00c8017015a06c407a81df253a020c064843100ad) (q (ReplayFast.packedGroup 5 0x16ec0658ad3099e09b42774009801600442ea800700fe003c2e080250d5a00148f180030b32059426886e71fce0dc40ae86df122203ac1f187db11d2002428b4011801600440028007004a003c03f871b22c6032c53a8a7f04da07b2008c0e90009003e0058007000a478c0018599008e003c03b807f004a2c5c0088a8702724a4407185f115d500460058001000a003c03b8b170ba20094373800700fe1344033800d0a42153c7f3837112222b243ed84110a2e119c1f49163022601e2007c00100dd001600580010026011c003800500fe009457886e70ba21a5c00a8af90f1e004448887db009e278423380e309a649f41fb82090a9e044c069814f023e16ec03c80c123660dbc30a800e8023002c0008013008e001401291530f5a0fe4008928f15b900560058001000a1a5c5668af10ba200943738013008e001c03f86ad0b8254f41f088fb2b161b7c8718abb14f21eb464e817715b9004e00380f303b9002600580250dce0014003807f0e2e045c23682e31096223a002c00700aa000c16e80010016001402a80070a9e004c00c85830ed6198c00a800914ee087400b40158002004c2a7800700aa00642c1876b0029006600584750cca005e0a18074802b002c0028025000e0cdc47d90e329fa2b8a009c0d5001610743e0800b0a9e001c02a80130286051403a40138002107406a80130f1e153c00383f70b7600543d5804300b649f491e943d02620e2c22940158016153c34e92b10f4a00f2009c005043a29dc004c00700aa000c0f5800501b20b945654005802a011c0098005000e0154001821d0121001620e8015008e004c002833b00aa0b94004841b07ea153c3c78007002e18543a69235000216ec0c084dd00f218440119176802f153c172800f800200241fa878f000e06040328c46800b00040058073004a001c17083fb00aa000c1c9813710e223a420e8015008e153c009878f000a0cec17285bb075a042c38e8677001e1a7495886d8801f0fdc12487ab001e4164402860d0182134a002c6a7000a53c4009c00b0002107406840058016001c02a8003000a01fc01286ad083a004c3e08387150d004e0058007002e01fc01286b100e61a9c1fa87ab0e92002400a804700aa001c0018091043a002c3b1800700aa000c00283fb0726009453a8013014e27ac0c48030802f1d8c005802510b221bc48783fb0036005c00c806a8037002c00380550006009442c885511e2243c1fd83930e921e3438187ae802f002c00380550006009442c886f121e01fc35686a7002a011c1fd8393002e109400cc7070f5d005e1eb87ab02ea2b6a00ac00700aa0772009c00b004a) (ReplayFast.packedGroup 1 0x2c0008009000e01fc00785c1000a009435691e300061664023810b00ce153c38d9163001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42468 : (runProg 6 (evenMask 217) (s42468,get4 s42468 0) p42468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s42468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,Z7599,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5441,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2505 49),Z6858,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z126 65),Z3639,Z7761,(R u65 Z126 65)⟩,⟨Z1096,(R (R Z4778 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1815,(R Z6028 u64 64),Z1815,Z1815⟩,⟨Z2660,Z7161,Z2660,Z2660⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3876,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R (R Z4863 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1966,(R Z6332 u80 80),Z1966,Z1966⟩,⟨Z2840,Z7383,Z2840,Z2840⟩⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,⟨Z1414,Z5003,Z1414,Z1414⟩,⟨Z2235,Z6608,Z2235,Z2235⟩,⟨(R u60 Z3061 60),(R (R Z7487 u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7646 u88 88),(R u65 Z23 65)⟩,⟨Z931,(R Z4560 u103 103),Z931,Z931⟩,⟨Z1620,(R Z5543 u103 103),Z1620,Z1620⟩,⟨Z2522,Z6950,Z2522,Z2522⟩⟩,⟨⟨Z181,Z3691,Z7806,Z181⟩,⟨Z1138,(R (R Z4799 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u44 Z1832 44),Z6108,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),(R Z7203 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R (R Z3984 u8 8) u72 72),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1345,(R (R Z4896 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2030,(R Z6400 u64 64),Z2030,Z2030⟩,⟨Z2868,(R Z7408 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u44 Z578 44),Z4215,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1450,Z5052,Z1450,Z1450⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6692,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3195,(R Z7506 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R (R Z7684 u64 64) u88 88),(R u1 Z40 1)⟩,⟨Z983,(R Z4628 u103 103),Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7073 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z7848 u64 64),(R u65 Z227 65)⟩,⟨Z1172,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1172,Z1172⟩,⟨Z1863,(R Z6185 u88 88),Z1863,Z1863⟩,⟨Z2768,(R Z7296 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z512,(R (R Z4008 u8 8) u72 72),Z512,Z512⟩,⟨Z1369,(R Z4942 u20 20),Z1369,Z1369⟩,⟨Z2070,(R Z6472 u88 88),Z2070,Z2070⟩,⟨(R u113 Z2933 113),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4314,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6768,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7525,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7718,Z88⟩,⟨(R Z1037 u88 88),(R (R Z4741 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u106 Z1755 106),Z5960,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2602 113),(R Z7106 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3824,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1216,(R (R Z4840 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1936,Z6260,Z1936,Z1936⟩,⟨Z2787,(R Z7319 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z543,(R (R Z4034 u8 8) u72 72),Z543,Z543⟩,⟨Z1394,Z4973,Z1394,Z1394⟩,⟨(R u106 Z2182 106),(R Z6532 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7462 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4382,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5363 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2453 44),(R Z6821 u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3341,Z7544,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3422,Z7625,(R u1 Z7 1)⟩,⟨Z883,Z4506,Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z5465 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z6874,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3645,Z7772,(R u65 Z130 65)⟩,⟨Z1107,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1107,Z1107⟩,⟨(R u44 Z1820 44),Z6052,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2670,Z7168,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R (R Z4870 u8 8) u72 72),Z1321,Z1321⟩,⟨(R Z1974 u110 110),(R (R Z6348 u64 64) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2846,(R Z7394 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z566,Z4099,Z566,Z566⟩,⟨(R u60 Z1420 60),(R Z5013 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2239 u108 108),Z6624,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7491,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7655 u88 88),(R u65 Z27 65)⟩,⟨Z936,Z4574,Z936,Z936⟩,⟨(R Z1630 u64 64),Z5572,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2526 49),Z6987,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3733,(R Z7811 u64 64),(R Z188 u72 72)⟩,⟨(R Z1143 u88 88),(R (R Z4803 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z1836 44),(R Z6124 u88 88),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2742,(R Z7227 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z3992 u8 8) u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1350,Z4925,Z1350,Z1350⟩,⟨Z2035,Z6416,Z2035,Z2035⟩,⟨Z2874,(R Z7415 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z582,(R Z4223 u103 103),Z582,Z582⟩,⟨Z1460,Z5208,Z1460,Z1460⟩,⟨(R u45 Z2305 45),(R Z6708 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3208 u110 110),(R Z7510 u88 88),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7689,(R u1 Z44 1)⟩,⟨Z988,Z4676,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5715,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3794,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1191,(R (R Z4824 u8 8) u72 72),Z1191,Z1191⟩,⟨(R Z1868 u108 108),Z6200,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2773,(R (R Z7306 u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z522,(R (R Z4013 u8 8) u72 72),Z522,Z522⟩,⟨Z1377,(R Z4948 u20 20),Z1377,Z1377⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6485 u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2946,(R Z7444 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4331,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1489 93),(R Z5328 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R Z6781 u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,(R Z7530 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R Z7732 u64 64),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),(R (R Z4746 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1770,Z5976,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z316,Z3829,Z316,Z316⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4845 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1945,Z6280,Z1945,Z1945⟩,⟨(R u63 Z2796 63),(R Z7335 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z547,(R (R Z4043 u8 8) u72 72),Z547,Z547⟩,⟨Z1401,Z4980,Z1401,Z1401⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6552,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3041,(R Z7466 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z776 u77 77),Z4406,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5378 u20 20),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),Z6837,(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨Z3355,Z7555,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3463,(R Z7634 u88 88),(R u1 Z13 1)⟩,⟨(R Z907 u20 20),Z4531,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5513 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6883 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3671,(R Z7786 u64 64),(R Z163 u8 8)⟩,⟨Z1114,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1114,Z1114⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨Z2677,Z7177,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1329,Z1329⟩,⟨Z1984,Z6364,Z1984,Z1984⟩,⟨Z2853,(R (R Z7399 u80 80) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z570,Z4115,Z570,Z570⟩,⟨(R u60 Z1429 60),Z5024,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6664,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7496,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7663 u88 88),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),(R Z4592 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1645,Z5608,Z1645,Z1645⟩,⟨(R u49 Z2530 49),Z7029,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3741,Z7834,(R Z192 u72 72)⟩,⟨(R Z1147 u88 88),(R (R Z4808 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1847,Z6140,Z1847,Z1847⟩,⟨Z2750,Z7257,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z3998 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1355,(R Z4929 u103 103),Z1355,Z1355⟩,⟨Z2051,Z6436,Z2051,Z2051⟩,⟨Z2883,(R (R Z7423 u80 80) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z593,Z4247,Z593,Z593⟩,⟨(R Z1464 u124 124),Z5268,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2319 109),Z6743,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7514,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7699,(R u65 Z64 65)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R Z1733 u42 42),(R Z5763 u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2578 49),Z7085,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3810,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1196 u88 88),(R (R Z4829 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z1873 45),Z6224,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,Z7310,Z2778,Z2778⟩⟩,⟨⟨Z533,(R (R (R Z4019 u8 8) u72 72) u103 103),Z533,Z533⟩,⟨Z1384,Z4957,Z1384,Z1384⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6500,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2982 106),(R Z7451 u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z724,Z4350,Z724,Z724⟩,⟨(R u93 Z1495 93),(R Z5336 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6791 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,Z7737,(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5992,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z7126,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3858,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1278,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1278,Z1278⟩,⟨Z1950,(R Z6296 u80 80),Z1950,Z1950⟩,⟨Z2817,Z7347,Z2817,Z2817⟩⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,⟨Z1406,Z4991,Z1406,Z1406⟩,⟨(R u44 Z2199 44),(R Z6568 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7478 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z796,Z4431,Z796,Z796⟩,⟨(R u93 Z1533 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,(R Z7566 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3471,(R Z7641 u88 88),(R u65 Z19 65)⟩,⟨Z922,Z4547,Z922,Z922⟩,⟨(R u93 Z1593 93),Z5526,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z6938 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3680,(R Z7793 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1120,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1120,Z1120⟩,⟨Z1828,Z6088,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z7194 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R (R Z3975 u8 8) u72 72),Z459,Z459⟩,⟨Z1337,(R (R Z4889 u8 8) u72 72),Z1337,Z1337⟩,⟨Z1999,Z6384,Z1999,Z1999⟩,⟨(R Z2864 u64 64),(R Z7403 u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4198,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1441,(R Z5034 u103 103),Z1441,Z1441⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6680,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7501 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R Z7678 u88 88),(R u1 Z36 1)⟩,⟨Z969,Z4608,Z969,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),Z5654,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z7066,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R Z7842 u64 64),(R u1 Z206 1)⟩,⟨Z1158,(R (R Z4814 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1854,Z6164,Z1854,Z1854⟩,⟨Z2759,Z7285,Z2759,Z2759⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4003 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1359,(R Z4938 u20 20),Z1359,Z1359⟩,⟨(R Z2055 u8 8),(R Z6452 u88 88),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u49 Z2895 49),(R (R Z7429 u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4266 u20 20),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),(R Z5313 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6753,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3305,Z7520,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,Z7707,(R u65 Z68 65)⟩,⟨Z1030,(R (R Z4737 u8 8) u72 72),Z1030,Z1030⟩,⟨(R Z1737 u42 42),Z5802,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2588 49),Z7090,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3818,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1200,(R (R Z4834 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z6244,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,Z7315,Z2783,Z2783⟩⟩,⟨⟨Z538,(R (R Z4028 u8 8) u72 72),Z538,Z538⟩,⟨Z1390,Z4968,Z1390,Z1390⟩,⟨(R u109 Z2128 109),Z6520,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),(R Z7456 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z748,Z4370,Z748,Z748⟩,⟨(R u29 Z1501 29),(R Z5347 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z6798,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,Z7540,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7744,(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),(R (R Z4773 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1801,Z6012,Z1801,Z1801⟩,⟨(R u60 Z2633 60),Z7141,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,(R Z6312 u80 80),Z1956,Z1956⟩,⟨(R Z2836 u103 103),Z7362,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z558,Z4062,Z558,Z558⟩,⟨Z1410,Z4996,Z1410,Z1410⟩,⟨Z2230,Z6588,Z2230,Z2230⟩,⟨(R u60 Z3054 60),(R (R Z7482 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4455,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1553,Z5421,Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6850,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3378,(R Z7587 u64 64),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R Z7604 u64 64),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5444,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z6862 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3641,(R Z7762 u64 64),(R u65 Z127 65)⟩,⟨Z1098,(R (R Z4779 u8 8) u72 72),Z1098,Z1098⟩,⟨(R Z1817 u103 103),Z6036,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2661,(R Z7162 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3877,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1309,(R (R Z4864 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1969,(R Z6336 u80 80),Z1969,Z1969⟩,⟨Z2841,(R Z7387 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z563,Z4084,Z563,Z563⟩,⟨Z1416,(R Z5004 u103 103),Z1416,Z1416⟩,⟨(R Z2236 u108 108),Z6612,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z7488 u64 64) u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7651 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z932,Z4566,Z932,Z932⟩,⟨Z1623,Z5547,Z1623,Z1623⟩,⟨(R u49 Z2523 49),Z6951,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z182,Z3696,(R Z7807 u64 64),Z182⟩,⟨Z1139,(R (R Z4800 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u44 Z1833 44),(R Z6112 u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2726 113),Z7206,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1347,(R (R Z4899 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2031,(R Z6404 u88 88),Z2031,Z2031⟩,⟨Z2869,(R Z7409 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z579,Z4216,Z579,Z579⟩,⟨Z1451,(R Z5194 u20 20),Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6696,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3199,(R Z7507 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7685 u88 88),(R u1 Z41 1)⟩,⟨Z984,(R Z4636 u103 103),Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5708,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7074 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7849,(R u65 Z232 65)⟩,⟨Z1173,(R (R Z4820 u8 8) u72 72),Z1173,Z1173⟩,⟨(R Z1865 u108 108),(R Z6188 u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2769,(R Z7298 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z513,(R (R Z4010 u8 8) u72 72),Z513,Z513⟩,⟨Z1370,(R (R Z4944 u20 20) u103 103),Z1370,Z1370⟩,⟨Z2073,(R Z6476 u88 88),Z2073,Z2073⟩,⟨(R u113 Z2934 113),(R Z7436 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5321 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z6774,Z2382,Z2382⟩,⟨(R (R Z3313 u124 124) u127 127),Z7526,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R Z7722 u64 64),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),(R (R Z4742 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u106 Z1756 106),Z5964,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2603 113),(R Z7107 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4841 u8 8) u72 72) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1937,Z6264,Z1937,Z1937⟩,⟨(R u63 Z2789 63),Z7330,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z544,(R (R Z4035 u8 8) u72 72),Z544,Z544⟩,⟨Z1395,Z4974,Z1395,Z1395⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6536,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7463 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4384,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5368 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2459 u64 64),Z6829,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3351,(R Z7545 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R Z7629 u64 64),(R u1 Z8 1)⟩,⟨(R Z904 u20 20),Z4516,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5467,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2510 113),Z6875,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z139,Z3647,Z7774,Z139⟩,⟨Z1108,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1108,Z1108⟩,⟨Z1821,(R Z6056 u88 88),Z1821,Z1821⟩,⟨Z2673,(R Z7169 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,(R (R Z4871 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z1975 u110 110),Z6352,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2847,(R Z7396 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,⟨(R u60 Z1423 60),Z5015,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2240 u108 108),(R Z6628 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7492,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R (R Z7659 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),Z4575,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1631 u64 64),Z5573,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2527 49),Z7003,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3735,Z7813,(R Z189 u72 72)⟩,⟨(R Z1144 u88 88),(R (R Z4804 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1837,Z6128,Z1837,Z1837⟩,⟨Z2744,(R (R Z7237 u64 64) u88 88),Z2744,Z2744⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R (R Z3994 u8 8) u72 72),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1351,Z4926,Z1351,Z1351⟩,⟨Z2036,Z6420,Z2036,Z2036⟩,⟨Z2877,(R Z7419 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u44 Z583 44),Z4234,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1461 u124 124),Z5212,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),(R Z6712 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3209 u110 110),(R (R Z7511 u64 64) u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,Z7691,(R u1 Z45 1)⟩,⟨Z1017,Z4679,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5753 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z7082,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨Z1192,(R (R Z4826 u8 8) u72 72),Z1192,Z1192⟩,⟨(R Z1869 u108 108),Z6212,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2774,Z7307,Z2774,Z2774⟩⟩,⟨⟨Z528,(R (R Z4014 u8 8) u72 72),Z528,Z528⟩,⟨Z1380,Z4952,Z1380,Z1380⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6488 u88 88),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u60 Z2959 60),(R Z7445 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4334,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1490 93),(R Z5330 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),(R Z6782 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,Z7733,(R u1 Z99 1)⟩,⟨Z1042,(R (R Z4747 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1786,Z5980,Z1786,Z1786⟩,⟨(R u113 Z2613 113),Z7122,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z318,Z3830,Z318,Z318⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4847 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1946,Z6284,Z1946,Z1946⟩,⟨Z2797,(R Z7341 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z548,(R (R Z4044 u8 8) u72 72),Z548,Z548⟩,⟨Z1402,Z4981,Z1402,Z1402⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,⟨Z3045,(R (R Z7467 u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z783,Z4408,Z783,Z783⟩,⟨(R u93 Z1530 93),(R Z5384 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z6838 u64 64),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3357,Z7559,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,(R Z7635 u88 88),(R u1 Z15 1)⟩,⟨Z908,Z4536,Z908,Z908⟩,⟨(R u93 Z1582 93),Z5521,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6918,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3672,Z7787,(R (R Z164 u8 8) u20 20)⟩,⟨Z1116,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1116,Z1116⟩,⟨Z1825,Z6072,Z1825,Z1825⟩,⟨(R Z2678 u124 124),(R Z7187 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1330,Z1330⟩,⟨Z1987,Z6368,Z1987,Z1987⟩,⟨Z2856,(R Z7400 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z571,(R Z4190 u20 20),Z571,Z571⟩,⟨(R u60 Z1432 60),(R Z5030 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2249 44),Z6668,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7497,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R (R Z7666 u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z962,Z4599,Z962,Z962⟩,⟨(R (R Z1653 u80 80) u88 88),Z5615,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z7039,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3756,Z7835,(R Z193 u72 72)⟩,⟨Z1148,(R (R Z4809 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨Z2754,(R Z7264 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R (R Z3999 u8 8) u72 72),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1356,Z4932,Z1356,Z1356⟩,⟨(R Z2052 u8 8),Z6440,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2889 u88 88),(R (R Z7424 u80 80) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z594,(R Z4254 u20 20),Z594,Z594⟩,⟨(R Z1465 u124 124),(R Z5269 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2320 109),Z6748,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7516,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7703,(R u65 Z65 65)⟩,⟨Z1024,(R (R Z4734 u8 8) u72 72),Z1024,Z1024⟩,⟨(R Z1734 u42 42),(R Z5764 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2579 49),Z7086,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3811,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1197 u88 88),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1885 45),Z6228,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2780,Z7311,Z2780,Z2780⟩⟩,⟨⟨Z534,(R (R (R Z4020 u8 8) u72 72) u103 103),Z534,Z534⟩,⟨Z1385,(R Z4958 u103 103),Z1385,Z1385⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6504,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2989 106),(R (R Z7452 u64 64) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z729,Z4354,Z729,Z729⟩,⟨(R u93 Z1497 93),(R Z5340 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2397 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3323,Z7536,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R Z7740 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R u113 Z2617 113),(R Z7127 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3860,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,(R Z6300 u80 80),Z1951,Z1951⟩,⟨Z2820,Z7351,Z2820,Z2820⟩⟩,⟨⟨Z555,(R Z4057 u20 20),Z555,Z555⟩,⟨Z1407,Z4992,Z1407,Z1407⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7479 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4434,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5393 u20 20) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2491 49),Z6843,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,(R Z7576 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,(R (R Z7642 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z926,Z4555,Z926,Z926⟩,⟨(R Z1604 u127 127),Z5528,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2518 113),(R Z6944 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z175,Z3684,(R Z7796 u64 64),Z175⟩,⟨Z1127,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1127,Z1127⟩,⟨(R u44 Z1829 44),Z6092,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),(R Z7197 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z3976 u8 8) u72 72),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1342,(R (R Z4890 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2001,Z6388,Z2001,Z2001⟩,⟨(R Z2865 u64 64),(R Z7405 u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u44 Z575 44),Z4202,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1444,Z5043,Z1444,Z1444⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6681,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7502 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R Z7680 u88 88),(R u1 Z37 1)⟩,⟨Z970,Z4614,Z970,Z970⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5664 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z7068 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z218,Z3762,Z7844,Z218⟩,⟨Z1161,(R (R Z4815 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1856,(R Z6168 u64 64),Z1856,Z1856⟩,⟨Z2762,(R Z7286 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R Z4004 u8 8) u72 72),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1360,(R Z4939 u20 20),Z1360,Z1360⟩,⟨(R Z2056 u8 8),(R Z6456 u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2916 u61 61),(R (R Z7430 u80 80) u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4274 u20 20),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),(R Z5314 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6759,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3306,(R Z7521 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,Z7708,(R u65 Z69 65)⟩,⟨Z1031,(R (R Z4738 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u106 Z1749 106),(R Z5824 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2589 49),Z7091,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3820,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1203,(R (R Z4836 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u109 Z1917 109),(R Z6248 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2784,Z7316,Z2784,Z2784⟩⟩,⟨⟨Z539,(R (R Z4030 u8 8) u72 72),Z539,Z539⟩,⟨Z1391,Z4969,Z1391,Z1391⟩,⟨(R u106 Z2170 106),Z6524,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2999,(R Z7457 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z750,Z4374,Z750,Z750⟩,⟨(R u29 Z1502 29),(R Z5352 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z6813,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,Z7541,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7747 u64 64),(R u65 Z117 65)⟩,⟨(R u93 Z1088 93),(R (R Z4774 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),Z6016,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2639 60),Z7143,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3873,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,(R Z6316 u80 80),Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7369 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z559,Z4066,Z559,Z559⟩,⟨Z1411,Z4998,Z1411,Z1411⟩,⟨Z2231,Z6592,Z2231,Z2231⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7484 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5427,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z6851,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3382,Z7589,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,Z7608,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5454,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6869,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3642,Z7770,(R u65 Z128 65)⟩,⟨Z1102,(R (R Z4780 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1818,(R Z6044 u80 80),Z1818,Z1818⟩,⟨Z2664,Z7163,Z2664,Z2664⟩⟩,⟨⟨(R Z352 u103 103),Z3878,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,(R (R Z4866 u8 8) u72 72),Z1315,Z1315⟩,⟨(R Z1971 u110 110),(R Z6341 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2843,Z7390,Z2843,Z2843⟩⟩,⟨⟨Z564,Z4087,Z564,Z564⟩,⟨(R u60 Z1417 60),Z5008,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2237 u108 108),Z6616,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7489 u88 88),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7652 u88 88),(R u65 Z25 65)⟩,⟨Z933,Z4567,Z933,Z933⟩,⟨(R Z1628 u64 64),(R Z5560 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),(R Z6971 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,Z3719,Z7808,Z183⟩,⟨Z1140,(R (R Z4801 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1834,Z6116,Z1834,Z1834⟩,⟨Z2731,Z7207,Z2731,Z2731⟩⟩,⟨⟨Z488,(R (R Z3990 u8 8) u72 72),Z488,Z488⟩,⟨Z1348,(R Z4921 u20 20),Z1348,Z1348⟩,⟨Z2032,Z6408,Z2032,Z2032⟩,⟨Z2871,(R (R Z7410 u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u44 Z580 44),Z4218,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1453,(R Z5198 u20 20),Z1453,Z1453⟩,⟨(R u45 Z2298 45),(R Z6700 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3202,(R Z7508 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R (R Z7686 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z985,(R Z4642 u103 103),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5711,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7078 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7851 u64 64),(R u65 Z233 65)⟩,⟨Z1186,(R (R Z4821 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z1866 u108 108),Z6192,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2771,(R Z7299 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z518,(R (R Z4011 u8 8) u72 72),Z518,Z518⟩,⟨Z1374,(R Z4946 u20 20),Z1374,Z1374⟩,⟨(R Z2077 u103 103),(R Z6480 u88 88),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2939 113),(R Z7442 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u78 Z714 78),Z4322,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1486 93),(R Z5323 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z6777,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7528,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,Z7725,(R u1 Z90 1)⟩,⟨Z1039,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1039,Z1039⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R Z7114 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z314,Z3826,Z314,Z314⟩,⟨(R Z1223 u20 20),(R (R Z4843 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1940,Z6272,Z1940,Z1940⟩,⟨(R u63 Z2792 63),(R Z7331 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z545,(R (R Z4036 u8 8) u72 72),Z545,Z545⟩,⟨Z1396,Z4975,Z1396,Z1396⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6540,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u60 Z3009 60),(R Z7464 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4386,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2469,Z6831,Z2469,Z2469⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7630,(R u1 Z9 1)⟩,⟨(R Z905 u20 20),Z4519,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5469,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2511 113),Z6876,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z141,Z3649,(R Z7775 u64 64),Z141⟩,⟨Z1109,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1109,Z1109⟩,⟨Z1822,Z6060,Z1822,Z1822⟩,⟨(R Z2675 u124 124),(R Z7173 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z4872 u8 8) u72 72),Z1323,Z1323⟩,⟨(R Z1976 u110 110),(R Z6356 u88 88),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2850,(R Z7397 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z568,Z4107,Z568,Z568⟩,⟨Z1425,(R Z5021 u103 103),Z1425,Z1425⟩,⟨Z2241,Z6656,Z2241,Z2241⟩,⟨(R (R u60 Z3074 60) u64 64),Z7493,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R Z7661 u88 88),(R u65 Z29 65)⟩,⟨(R Z958 u20 20),Z4583,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1632 u64 64),Z5587,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2528 49),Z7004,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3738,(R Z7816 u64 64),(R Z190 u72 72)⟩,⟨(R Z1145 u88 88),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z1838 44),Z6132,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2748,(R Z7247 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z3995 u8 8) u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1353,Z4927,Z1353,Z1353⟩,⟨Z2038,Z6428,Z2038,Z2038⟩,⟨Z2878,(R Z7421 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u44 Z584 44),Z4239,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1462 u124 124),(R Z5227 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6726,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7512,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7696 u64 64),(R u65 Z62 65)⟩,⟨Z1018,Z4680,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5757,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7083 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3799,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1193,(R (R Z4827 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1870 u108 108),Z6216,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2775,(R Z7308 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z529,(R (R Z4015 u8 8) u72 72),Z529,Z529⟩,⟨Z1382,Z4955,Z1382,Z1382⟩,⟨(R Z2082 u72 72),(R (R Z6492 u64 64) u88 88),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u106 Z2978 106),(R Z7447 u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4336,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1492 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6785 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z7735,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R (R Z4749 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1787,(R Z5984 u88 88),Z1787,Z1787⟩,⟨(R u113 Z2614 113),Z7124,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3835,Z320,Z320⟩,⟨Z1254,(R (R Z4849 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1947,Z6288,Z1947,Z1947⟩,⟨(R u63 Z2807 63),(R (R Z7342 u64 64) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z550,Z4054,Z550,Z550⟩,⟨Z1404,(R Z4983 u103 103),Z1404,Z1404⟩,⟨(R u44 Z2197 44),Z6560,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7475 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z784,Z4414,Z784,Z784⟩,⟨(R u93 Z1531 93),(R Z5388 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6839,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3359,Z7562,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,(R Z7638 u88 88),(R u1 Z16 1)⟩,⟨Z920,Z4539,Z920,Z920⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6932 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3675,Z7789,(R Z165 u20 20)⟩,⟨Z1117,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1117,Z1117⟩,⟨(R u44 Z1826 44),Z6080,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2679 u124 124),(R Z7188 u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨Z1996,Z6372,Z1996,Z1996⟩,⟨Z2859,(R Z7401 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u44 Z572 44),Z4194,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1434 u20 20),(R Z5031 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6672 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3158,Z7498,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7673 u88 88),(R u65 Z34 65)⟩,⟨Z967,Z4606,Z967,Z967⟩,⟨(R Z1654 u88 88),Z5645,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),Z7054,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3758,(R Z7839 u64 64),Z194⟩,⟨Z1154,(R (R Z4811 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1850,Z6152,Z1850,Z1850⟩,⟨Z2756,Z7278,Z2756,Z2756⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4000 u8 8) u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1357,Z4933,Z1357,Z1357⟩,⟨(R Z2053 u8 8),Z6444,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2892 u88 88),(R (R Z7425 u80 80) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z599,(R Z4258 u20 20),Z599,Z599⟩,⟨(R u29 Z1468 29),Z5273,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R Z6749 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7517,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R Z7704 u64 64),(R u65 Z66 65)⟩,⟨Z1025,(R (R (R Z4735 u8 8) u20 20) u72 72),Z1025,Z1025⟩,⟨Z1735,Z5777,Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z7087,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3813,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1198 u88 88),(R (R Z4832 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1886 45),(R Z6236 u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2781,Z7312,Z2781,Z2781⟩⟩,⟨⟨Z536,(R (R Z4025 u8 8) u72 72),Z536,Z536⟩,⟨Z1388,Z4962,Z1388,Z1388⟩,⟨(R u109 Z2121 109),Z6512,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,(R Z7453 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z741,Z4356,Z741,Z741⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5341 u20 20),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6795,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3328,Z7537,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z7742,(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z6000,Z1799,Z1799⟩,⟨Z2626,Z7137,Z2626,Z2626⟩⟩,⟨⟨(R Z325 u8 8),Z3861,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1953,(R (R Z6304 u80 80) u88 88),Z1953,Z1953⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7352 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z556,(R Z4058 u20 20),Z556,Z556⟩,⟨Z1408,Z4993,Z1408,Z1408⟩,⟨Z2215,Z6580,Z2215,Z2215⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7480 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4450,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u93 Z1535 93),(R Z5404 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),(R Z6847 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3375,(R (R Z7577 u64 64) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7643 u88 88),(R u65 Z21 65)⟩,⟨Z927,Z4556,Z927,Z927⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3689,Z7803,Z176⟩,⟨Z1128,(R (R (R Z4795 u8 8) u20 20) u72 72),Z1128,Z1128⟩,⟨Z1830,Z6096,Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R Z7200 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R (R Z3982 u8 8) u72 72),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1343,(R (R Z4892 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2002,Z6392,Z2002,Z2002⟩,⟨(R Z2866 u64 64),(R Z7406 u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z576,Z4206,Z576,Z576⟩,⟨Z1445,Z5047,Z1445,Z1445⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6684,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7503 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7681 u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z979,Z4615,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),Z5666,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z7069 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7845 u64 64),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z4816 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1857,Z6180,Z1857,Z1857⟩,⟨Z2763,(R Z7289 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R (R Z4006 u8 8) u72 72),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1363,(R Z4940 u20 20),Z1363,Z1363⟩,⟨Z2067,(R Z6460 u88 88),Z2067,Z2067⟩,⟨(R u113 Z2921 113),(R (R Z7431 u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4282 u20 20) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1477 29),(R Z5317 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z6764 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,Z7522,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7710,(R u65 Z70 65)⟩,⟨Z1035,(R (R Z4739 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u106 Z1752 106),(R Z5906 u88 88),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2590 49),Z7092,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z3821,Z292,Z292⟩,⟨Z1205,(R (R Z4838 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z1920 u103 103),Z6252,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z7317,Z2785,Z2785⟩⟩,⟨⟨Z541,(R (R Z4031 u8 8) u72 72),Z541,Z541⟩,⟨Z1392,Z4970,Z1392,Z1392⟩,⟨(R u106 Z2171 106),Z6525,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7459 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z767,Z4376,Z767,Z767⟩,⟨(R u29 Z1504 29),(R Z5353 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z6818 u88 88),Z2435,Z2435⟩,⟨Z3337,Z7542,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7754,(R u65 Z118 65)⟩,⟨Z1091,(R (R Z4775 u8 8) u72 72),Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z6020,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 Z2645 60),Z7146,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3874,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1962,(R Z6320 u80 80),Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u127 127),Z7375,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z560,Z4067,Z560,Z560⟩,⟨Z1412,Z5000,Z1412,Z1412⟩,⟨Z2232,Z6596,Z2232,Z2232⟩,⟨(R u60 Z3056 60),(R (R Z7485 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4463,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z6855 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3385,(R Z7596 u64 64),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z7618,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4498,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5464,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),(R Z6873 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3644,Z7771,(R u65 Z129 65)⟩,⟨Z1106,(R (R Z4782 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1819,Z6048,Z1819,Z1819⟩,⟨Z2667,Z7165,Z2667,Z2667⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1316,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨(R Z1972 u110 110),(R Z6344 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2844,(R Z7391 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z565,(R Z4091 u103 103),Z565,Z565⟩,⟨Z1419,Z5010,Z1419,Z1419⟩,⟨(R Z2238 u108 108),Z6620,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3067 60),Z7490,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7654 u88 88),(R u65 Z26 65)⟩,⟨Z934,Z4568,Z934,Z934⟩,⟨(R Z1629 u64 64),(R Z5562 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2525 49),(R Z6973 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3729,Z7810,Z187⟩,⟨(R Z1142 u88 88),(R (R Z4802 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z1835 44),Z6120,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,Z7209,Z2734,Z2734⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z3991 u8 8) u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1349,Z4922,Z1349,Z1349⟩,⟨Z2033,Z6412,Z2033,Z2033⟩,⟨Z2872,(R (R Z7411 u80 80) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u44 Z581 44),(R Z4222 u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1456,(R (R Z5200 u20 20) u103 103),Z1456,Z1456⟩,⟨(R u45 Z2299 45),Z6704,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3207 u110 110),(R Z7509 u88 88),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3548,Z7688,(R u1 Z43 1)⟩,⟨Z986,Z4674,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5713,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7080 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R Z7852 u64 64),(R u65 Z239 65)⟩,⟨Z1187,(R (R Z4822 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1867,Z6196,Z1867,Z1867⟩,⟨Z2772,(R Z7305 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z519,(R (R Z4012 u8 8) u72 72),Z519,Z519⟩,⟨Z1375,(R Z4947 u20 20),Z1375,Z1375⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6484 u88 88),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2942,(R (R Z7443 u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4330,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1488 93),(R Z5325 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6778 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3316 u124 124),Z7529,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7730,(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),(R (R Z4745 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1765,(R Z5972 u80 80),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z7116 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z315,Z3827,Z315,Z315⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4844 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1943,Z6276,Z1943,Z1943⟩,⟨(R u63 Z2795 63),(R Z7332 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z546,(R (R Z4042 u8 8) u72 72),Z546,Z546⟩,⟨Z1400,Z4979,Z1400,Z1400⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6548,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3018 63),(R Z7465 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4402,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5376 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6833,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3353,Z7553,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R Z7633 u88 88),(R u1 Z12 1)⟩,⟨(R Z906 u20 20),(R Z4522 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),Z5471,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z6877 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3651,Z7782,(R (R Z162 u8 8) u20 20)⟩,⟨Z1111,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1111,Z1111⟩,⟨(R u44 Z1823 44),Z6064,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2676 u124 124),Z7174,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R Z4874 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1983,Z6360,Z1983,Z1983⟩,⟨Z2852,(R Z7398 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u44 Z569 44),Z4114,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u60 Z1426 60),Z5023,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2247 44),Z6660,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7495,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R Z7662 u88 88),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),Z4584,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1639,Z5598,Z1639,Z1639⟩,⟨(R u49 Z2529 49),(R Z7008 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3739,Z7833,Z191⟩,⟨Z1146,(R (R Z4807 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1845,Z6136,Z1845,Z1845⟩,⟨Z2749,(R Z7256 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3996 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1354,Z4928,Z1354,Z1354⟩,⟨Z2044,Z6432,Z2044,Z2044⟩,⟨Z2880,(R (R Z7422 u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u44 Z585 44),Z4246,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1463 u124 124),(R Z5250 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2318 109),Z6739,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,Z7697,(R u65 Z63 65)⟩,⟨Z1019,Z4687,Z1019,Z1019⟩,⟨Z1712,(R Z5762 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z7084,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3800,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1195 u88 88),(R (R Z4828 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1871,Z6220,Z1871,Z1871⟩,⟨Z2776,Z7309,Z2776,Z2776⟩⟩,⟨⟨Z531,(R (R Z4016 u8 8) u72 72),Z531,Z531⟩,⟨Z1383,Z4956,Z1383,Z1383⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6496,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2979,(R Z7449 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4339 u103 103),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1493 93),(R Z5334 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R Z6788 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,Z7534,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,Z7736,(R u1 Z101 1)⟩,⟨Z1065,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1065,Z1065⟩,⟨Z1788,Z5988,Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z7125,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3854,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,(R Z6292 u64 64),Z1948,Z1948⟩,⟨Z2810,Z7344,Z2810,Z2810⟩⟩,⟨⟨Z551,Z4055,Z551,Z551⟩,⟨Z1405,Z4987,Z1405,Z1405⟩,⟨(R u44 Z2198 44),Z6564,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7477 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z787,Z4422,Z787,Z787⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5391 u20 20) u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),Z6840,(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,⟨Z3366,Z7564,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R Z7640 u88 88),(R u1 Z18 1)⟩,⟨Z921,Z4546,Z921,Z921⟩,⟨(R u93 Z1591 93),(R Z5524 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3677,(R Z7790 u64 64),(R (R Z166 u8 8) u20 20)⟩,⟨Z1119,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z1119,Z1119⟩,⟨(R u44 Z1827 44),Z6084,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2680 u124 124),(R Z7191 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z3974 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1336,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨Z1998,Z6380,Z1998,Z1998⟩,⟨(R Z2861 u64 64),(R Z7402 u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z573,Z4195,Z573,Z573⟩,⟨Z1440,(R Z5032 u103 103),Z1440,Z1440⟩,⟨(R u44 Z2251 44),Z6676,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7499,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R Z7674 u88 88),Z35⟩,⟨Z968,Z4607,Z968,Z968⟩,⟨(R Z1655 u80 80),Z5653,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z7059,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R Z7841 u64 64),(R u1 Z195 1)⟩,⟨Z1155,(R (R Z4813 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1851,Z6156,Z1851,Z1851⟩,⟨Z2757,(R Z7282 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4002 u8 8) u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1358,Z4935,Z1358,Z1358⟩,⟨(R Z2054 u8 8),(R Z6448 u64 64),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2893,(R (R Z7426 u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z605,(R Z4262 u20 20),Z605,Z605⟩,⟨(R u29 Z1469 29),(R Z5288 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R Z6752 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3304,Z7518,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z7706,(R u65 Z67 65)⟩,⟨Z1029,(R (R Z4736 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1736 u42 42),Z5781,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2587 49),Z7089,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3816,Z283,Z283⟩,⟨(R Z1199 u88 88),(R (R Z4833 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1905 109),Z6240,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2782,Z7314,Z2782,Z2782⟩⟩,⟨⟨Z537,(R (R Z4027 u8 8) u72 72),Z537,Z537⟩,⟨Z1389,Z4967,Z1389,Z1389⟩,⟨(R u109 Z2122 109),Z6516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2991 106),(R Z7455 u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z747,Z4362,Z747,Z747⟩,⟨Z1500,(R Z5342 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6797,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3331,(R Z7538 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7743,(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R (R Z4772 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z6008,Z1800,Z1800⟩,⟨Z2628,Z7139,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,(R Z6308 u80 80),Z1954,Z1954⟩,⟨(R Z2835 u127 127),(R Z7361 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z557,(R Z4059 u20 20),Z557,Z557⟩,⟨Z1409,(R Z4994 u103 103),Z1409,Z1409⟩,⟨Z2229,Z6584,Z2229,Z2229⟩,⟨(R Z3051 u127 127),(R Z7481 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z802 u8 8),Z4454,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5420,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2493 49),Z6848,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3376,Z7586,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7644 u88 88),(R u65 Z22 65)⟩,⟨Z930,(R Z4558 u103 103),Z930,Z930⟩,⟨Z1611,Z5542,Z1611,Z1611⟩,⟨(R u113 Z2521 113),Z6948,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,Z3690,Z7804,Z177⟩,⟨Z1131,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1131,Z1131⟩,⟨Z1831,(R Z6100 u64 64),Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z3983 u8 8) u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1344,(R (R Z4894 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2003,Z6396,Z2003,Z2003⟩,⟨Z2867,(R Z7407 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z577,Z4210,Z577,Z577⟩,⟨Z1447,Z5049,Z1447,Z1447⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6688 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R Z3183 u61 61),(R Z7504 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R Z7683 u88 88),(R u1 Z39 1)⟩,⟨Z980,(R Z4627 u103 103),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5668,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,Z7846,(R u65 Z226 65)⟩,⟨Z1170,(R (R Z4817 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1860,Z6184,Z1860,Z1860⟩,⟨Z2764,(R Z7293 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4007 u8 8) u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1368,(R Z4941 u20 20),Z1368,Z1368⟩,⟨Z2068,(R Z6464 u88 88),Z2068,Z2068⟩,⟨(R u113 Z2928 113),(R (R Z7432 u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4306 u20 20),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5318 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2332 45),Z6765,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7523,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z7711 u64 64),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),(R (R Z4740 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u106 Z1753 106),Z5956,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2591 49),Z7093,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3823,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1210,(R (R Z4839 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1924,Z6256,Z1924,Z1924⟩,⟨Z2786,Z7318,Z2786,Z2786⟩⟩,⟨⟨Z542,(R (R Z4032 u8 8) u72 72),Z542,Z542⟩,⟨Z1393,(R Z4971 u103 103),Z1393,Z1393⟩,⟨(R u106 Z2172 106),Z6528,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7460 u64 64) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z768,Z4378,Z768,Z768⟩,⟨(R u29 Z1505 29),(R Z5357 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2440 44),(R Z6820 u88 88),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3339,Z7543,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R Z7758 u64 64),(R u65 Z125 65)⟩,⟨Z1095,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z6024,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2651 u20 20),Z7160,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R Z4862 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1963,(R Z6328 u80 80),Z1963,Z1963⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7376 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z561,Z4079,Z561,Z561⟩,⟨Z1413,Z5002,Z1413,Z1413⟩,⟨Z2233,(R Z6600 u64 64),Z2233,Z2233⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7486 u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4475,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5433,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2498 49),Z6857,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3386,Z7597,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42468 ok42468)
