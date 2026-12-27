import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s15780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900825484228100160) (lf 57349) (lf 57349)) (lf 11584834534455200006170) (lf 62129856946257) (lf 117660831105108)) (node (node (lf 30238650343447) (lf 9529720846) (lf 30238650343447) (lf 30238650343447)) (lf 40136939708425) (lf 3547567) (lf 900803493458673688)) (node (node (lf 100616656707719) (lf 108864805060676) (lf 100616656707719) (lf 100616656707719)) (lf 9076798001593970114710) (lf 3318163) (lf 810740297004122152)) (node (lf 16443154611) (lf 7315693637) (lf 1008913530189774888) (lf 8265006131814288850990))) (node (node (node (lf 13355786375) (lf 1080973869248512072) (lf 13355786375) (lf 13355786375)) (lf 4228243487) (lf 16443662515) (lf 8855148807692109463576)) (node (node (lf 118209782210711) (lf 13959299104) (lf 118209782210711) (lf 118209782210711)) (lf 8560226109437932765320) (lf 3277089) (lf 1008889885857841176)) (node (node (lf 57727112224777) (lf 135255903092846) (lf 57727112224777) (lf 57727112224777)) (lf 598041) (lf 3424633) (lf 8855446054063609479208)) (node (lf 135802102669491) (lf 16577847527) (lf 1080959579020197934) (lf 8855446057362144362542))) (node (node (node (lf 110512261111943) (lf 117653516222542) (lf 110512261111943) (lf 110512261111943)) (lf 141300197744825) (lf 135805928259798) (lf 1008889885857513496)) (node (node (lf 86441664369572614550798358) (lf 1071965570347876384) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 100949364644900102929465414) (lf 3359031) (lf 8855220868584682405918)) (node (lf 11068532865973856059428) (lf 6376054815) (lf 864780748853870616) (lf 963875879145439276)) (node (lf 4362543159) (lf 1080992019110461608) (lf 105564055699520) (lf 98961281613876))) (node (node (node (lf 95668115988614) (lf 91268592222216) (lf 95668115988614) (lf 95668115988614)) (lf 46734412128261) (lf 210014640652350) (lf 7896017195049270280216)) (node (node (lf 1351843) (lf 135250937036836) (lf 1351843) (lf 1351843)) (lf 16175079633) (lf 3293509) (lf 86867056361502)) (node (lf 1071961176664227982) (lf 106994141370981130044981282) (lf 107212987596830) (lf 7084360467899201519662)) (node (lf 106115288719513) (lf 7584211051) (lf 1080973869248479299) (lf 900819986669961270)))) (node (node (node (node (lf 1335431) (lf 963875879145537600) (lf 1335431) (lf 1335431)) (lf 12752142506) (lf 1657386792662138960) (lf 1008923970718318659)) (node (node (lf 84023517546404981246148614) (lf 17181032462) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 57729259986953) (lf 3244303) (lf 8265042148516679974936)) (node (node (lf 127005338427527) (lf 17181474884) (lf 127005338427527) (lf 127005338427527)) (lf 5839167513) (lf 3514795) (lf 7379562412976084877352)) (node (lf 1499191) (lf 15638241477) (lf 105557613084716) (lf 8265042160611307880494))) (node (node (node (lf 11208417415) (lf 963880277192114248) (lf 11208417415) (lf 11208417415)) (lf 12953575599) (lf 16443662517) (lf 7084306412609045069848)) (node (node (lf 1253401) (lf 16509747232) (lf 1253401) (lf 1253401)) (lf 5302231115) (lf 3440941) (lf 8855446045267516456984)) (node (node (lf 828755251310133384) (lf 9076843020541638803512) (lf 828755251310133384) (lf 828755251310133384)) (lf 12765570287955020955674) (lf 3416479) (lf 1008901980485435436)) (node (lf 7010591510958326464662) (lf 16577781927) (lf 1008913530995081268) (lf 8264961099116549947444))) (node (node (node (lf 110512261243017) (lf 1080987063388209230) (lf 110512261243017) (lf 110512261243017)) (lf 17181450430) (lf 1112522164304265398) (lf 7379481339386699038744)) (node (node (lf 122056462221454) (lf 1071971067906097184) (lf 122056462221454) (lf 122056462221454)) (lf 44535523156041) (lf 3391803) (lf 7379517371482252951582)) (node (lf 1351139265865949220) (lf 15101321431) (lf 107212584943640) (lf 963880277192015916)) (node (lf 35737953542169) (lf 13355938164705535279146) (lf 1008913531800387648) (lf 963869282075787316))) (node (node (node (lf 13959807112) (lf 114358336749576) (lf 13959807112) (lf 13959807112)) (lf 125357748953282) (lf 17248952545) (lf 7379517368183718068248)) (node (node (lf 29140078370853) (lf 114360350015526) (lf 29140078370853) (lf 29140078370853)) (lf 7718215763) (lf 3457357) (lf 1008893184392724510)) (node (lf 3557187603) (lf 1876163) (lf 1008913529518686238) (lf 7084369475098456277038)) (node (lf 106115288604825) (lf 62129856700463) (lf 5637767235) (lf 100060793241654)))) (node (node (node (node (lf 106663500726406) (lf 1008911876090347584) (lf 106663500726406) (lf 106663500726406)) (lf 1564735) (lf 132507192107217) (lf 711652306961285144)) (node (node (lf 100615985504407) (lf 135249997512726) (lf 100615985504407) (lf 100615985504407)) (lf 57729259970569) (lf 3277079) (lf 963853888912982040)) (node (node (lf 8486322024707295297670) (lf 17181491270) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 712729) (lf 3391851) (lf 900812290088566824)) (node (lf 65424767508503) (lf 15906676901) (lf 810743601377476654) (lf 1008901980485681198))) (node (node (node (lf 9740061028098481635332) (lf 8855446071655795523656) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12819226783) (lf 974963) (lf 783709901133545496)) (node (node (lf 12416393367) (lf 140749836845088) (lf 12416393367) (lf 12416393367)) (lf 12249052440094493458500) (lf 3408175) (lf 86866519228446)) (node (node (lf 1044936279962468488) (lf 8560181070686570725444) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6510321741) (lf 3441023) (lf 963869282075574316)) (node (lf 9076653869361651826838) (lf 7584161893) (lf 1008906383028650038) (lf 8265006135112823734324))) (node (node (node (lf 43432789794823) (lf 8855446079352376918102) (lf 43432789794823) (lf 43432789794823)) (lf 614467) (lf 958569) (lf 7895990173451506008088)) (node (node (lf 35736342749209) (lf 140753461166112) (lf 35736342749209) (lf 35736342749209)) (lf 53331750395977) (lf 3350935) (lf 8265006123018195828766)) (node (lf 61026049777679) (lf 1843297) (lf 1080947480969109528) (lf 123151745384492)) (node (lf 3825639449) (lf 1941613) (lf 109964249645128) (lf 1080962874132299828))) (node (node (node (lf 1728659) (lf 17180983304) (lf 1728659) (lf 1728659)) (lf 47834058006599) (lf 141303352131776) (lf 8855256894083166552088)) (node (node (lf 98967322140834) (lf 107764488110136) (lf 98967322140834) (lf 98967322140834)) (lf 12544308438262509879364) (lf 3539279) (lf 900812289283031080)) (node (lf 16308936883) (lf 1892547) (lf 783718705078321192) (lf 819750795330633774)) (node (lf 864792845495894168) (lf 132507192090799) (lf 123151745384515) (lf 963870381587464246)))) (node (node (node (node (lf 4764852231) (lf 8855446067257749012544) (lf 4764852231) (lf 4764852231)) (lf 532543) (lf 132507057856721) (lf 711652309108768792)) (node (node (lf 100615985488019) (lf 11140382752) (lf 100615985488019) (lf 100615985488019)) (lf 128106595147913) (lf 3473695) (lf 963853888912998424)) (node (node (lf 57727112241189) (lf 135255500439656) (lf 57727112241189) (lf 57727112241189)) (lf 696345) (lf 3457393) (lf 1008898681950814248)) (node (lf 93696104730989123407855638) (lf 16040927463) (lf 95662746656814) (lf 963865983540953134))) (node (node (node (lf 11342520455) (lf 131948912214092) (lf 11342520455) (lf 11342520455)) (lf 11806208975238779568160) (lf 7986667575) (lf 900803493190008856)) (node (node (lf 221203) (lf 1107993268392067104) (lf 221203) (lf 221203)) (lf 12249124504285802504260) (lf 3375413) (lf 7379481342685233922078)) (node (node (lf 3020251147) (lf 1153052362060709992) (lf 3020251147) (lf 3020251147)) (lf 794719) (lf 734173610880778264) (lf 100061195714604)) (node (lf 31339772813353) (lf 132506789388489) (lf 105564055633984) (lf 900818887158333492))) (node (node (node (lf 10671480967) (lf 140750642249755) (lf 10671480967) (lf 10671480967)) (lf 1663171) (lf 2097396) (lf 7084360455804573614104)) (node (node (lf 1297089471455674392) (lf 114360215797796) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 12396716473473078755400) (lf 3506497) (lf 7896107270340352737310)) (node (lf 855780147877691534) (lf 15101313232) (lf 900806791725080606) (lf 123151745450028)) (node (lf 3825541145) (lf 16175177963) (lf 963880277192015939) (lf 7379562420672666271798))) (node (node (node (lf 12080840850) (lf 8781532959386884407304) (lf 12080840850) (lf 12080840850)) (lf 1035945575395639430) (lf 3293443) (lf 864774696976515096)) (node (node (lf 1368103) (lf 129754720993336) (lf 1368103) (lf 1368103)) (lf 999917328870719638) (lf 3424599) (lf 7379481348182792060968)) (node (lf 11363464596172608782372) (lf 1925283) (lf 92369916117032) (lf 864786791067549742)) (node (lf 499755) (lf 131957436268718) (lf 117653516173379) (lf 8855401025763917086774))))) (node (node (node (node (node (lf 286731) (lf 7896107289032050409536) (lf 286731) (lf 286731)) (lf 1564851) (lf 13577312605488510992464) (lf 123151745450051)) (node (node (lf 47830836387863) (lf 882783596853854222) (lf 47830836387863) (lf 47830836387863)) (lf 5436416071) (lf 3211529) (lf 900803493592891416)) (node (node (lf 127005875314855) (lf 114362363281476) (lf 127005875314855) (lf 127005875314855)) (lf 6510272597) (lf 3375457) (lf 8264952085320225423400)) (node (lf 16443187381) (lf 6778560549) (lf 1080956280485314600) (lf 900815588086579246))) (node (node (node (lf 10134610055) (lf 109956800561224) (lf 10134610055) (lf 10134610055)) (lf 516143) (lf 1108019665060905138) (lf 756688303235072024)) (node (node (lf 118209782145159) (lf 15570108448) (lf 118209782145159) (lf 118209782145159)) (lf 1044945627757707400) (lf 3375401) (lf 1080947480969510936)) (node (node (lf 10920940896786378440740) (lf 17181818990) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 761931) (lf 3449251) (lf 819750793317302316)) (node (lf 105015777091751) (lf 16040911047) (lf 864790095440904244) (lf 7084369478396991160372))) (node (node (node (lf 11342651529) (lf 123151745450062) (lf 11342651529) (lf 11342651529)) (lf 12953567416) (lf 135805928259766) (lf 1080947480969183256)) (node (node (lf 86441664369572614550798350) (lf 1107994367903711264) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 100949364644900102929465358) (lf 3408183) (lf 7379508364282998194206)) (node (lf 1351139264859291684) (lf 778319) (lf 900803493190197272) (lf 1008911876090232876)) (node (lf 3825655849) (lf 1049465172316979368) (lf 105558753960000) (lf 963869282075770932))) (node (node (node (lf 1171593) (lf 101164197019656) (lf 1171593) (lf 1171593)) (lf 97926681079912863791333380) (lf 210014640521278) (lf 8264952076524132401176)) (node (node (lf 1368227) (lf 17181212708) (lf 1368227) (lf 1368227)) (lf 131956429430984) (lf 3342661) (lf 1008893184392658974)) (node (lf 8781505959233624260750) (lf 1892581) (lf 963857187447791646) (lf 7896017207143898185774)) (node (lf 101717107875993) (lf 7584211047) (lf 1080973874818842696) (lf 7896107283534492270646)))) (node (node (node (node (lf 1597575) (lf 1008911876090331200) (lf 1597575) (lf 1597575)) (lf 4362575925) (lf 1657386792527921232) (lf 1008923977362178134)) (node (node (lf 87421443301523) (lf 6789140491931134230550) (lf 87421443301523) (lf 87421443301523)) (lf 5436416069) (lf 3260687) (lf 8855337958876459368472)) (node (node (lf 6715398561535624495238) (lf 114362497499206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 794711) (lf 3539297) (lf 8265006128515753967656)) (node (lf 31339772796967) (lf 15638241445) (lf 109955995164716) (lf 8855337970971087274030))) (node (node (node (lf 13355901063) (lf 1008916274136907848) (lf 13355901063) (lf 13355901063)) (lf 12953575583) (lf 16443547829) (lf 756688305382555672)) (node (node (lf 1677910025) (lf 2097184) (lf 1677910025) (lf 1677910025)) (lf 5167996939) (lf 3457325) (lf 7379454321087469649950)) (node (node (lf 1044936279962468516) (lf 9076897063737167347768) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1827027) (lf 3359103) (lf 900818886352863276)) (node (lf 9076653869361651925158) (lf 15503777959) (lf 100060793167926) (lf 7379562419573154644020))) (node (node (node (lf 1171471) (lf 1008923970718318676) (lf 1171471) (lf 1171471)) (lf 17181450424) (lf 974965) (lf 783709903146827800)) (node (node (lf 122058542669974) (lf 1107999865461932064) (lf 122058542669974) (lf 122058542669974)) (lf 53331750412365) (lf 3440955) (lf 8264961087021922041886)) (node (lf 1433647) (lf 15101321375) (lf 1008895936929988632) (lf 1008916274136809516)) (node (lf 4362543157) (lf 16040960235) (lf 1080969474624847936) (lf 1008905279020580916))) (node (node (node (lf 1204243) (lf 127552476479496) (lf 1204243) (lf 1204243)) (lf 125357748953282) (lf 17248952513) (lf 819738700165857304)) (node (node (lf 55528357437477) (lf 127554489745446) (lf 55528357437477) (lf 55528357437477)) (lf 102158438002440724053245970) (lf 3490125) (lf 8265105202209998159902)) (node (lf 7717953587) (lf 1876131) (lf 1080953531370700830) (lf 7379517380278345973806)) (node (lf 864792845495992488) (lf 7449960527) (lf 13086916684) (lf 1008906378532192310)))) (node (node (node (node (lf 4630814725) (lf 963875879145603136) (lf 4630814725) (lf 4630814725)) (lf 4362592311) (lf 141303419363561) (lf 6420178589958019465240)) (node (node (lf 118208171548823) (lf 11006148640) (lf 118208171548823) (lf 118208171548823)) (lf 7047094345) (lf 3359007) (lf 1008889885857775640)) (node (node (lf 1384489) (lf 17181573200) (lf 1384489) (lf 1384489)) (lf 794709) (lf 3285391) (lf 8265042157312772997160)) (node (lf 65424633258023) (lf 16443547845) (lf 864786796906020910) (lf 95663149400110))) (node (node (node (lf 9740205152083657170950) (lf 5637783628) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 864796144030826654) (lf 974951) (lf 810731499300421656)) (node (node (lf 12416393353) (lf 891820483057057824) (lf 12416393353) (lf 12416393353)) (lf 12249124497688531386436) (lf 3457327) (lf 86867056099358)) (node (node (lf 1044936279962452104) (lf 8560226106682844512324) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6241820749) (lf 3473791) (lf 1008905279020367916)) (node (lf 9076653868811560468630) (lf 7584161865) (lf 900825489529700416) (lf 8855301945472603127860))) (node (node (node (lf 43433863667727) (lf 262171) (lf 43433863667727) (lf 43433863667727)) (lf 680003) (lf 860217) (lf 8264925054926368129048)) (node (node (lf 53328528793625) (lf 91270471270436) (lf 53328528793625) (lf 53328528793625)) (lf 62127843418185) (lf 3375425) (lf 900806791993557022)) (node (lf 11142328850567594852390) (lf 6510223393) (lf 756694358199435294) (lf 117653516173356)) (node (lf 35737953443865) (lf 59930564993069) (lf 109962102210632) (lf 8265105214304626065460))) (node (node (node (lf 1253523) (lf 7305793433487435923464) (lf 1253523) (lf 1253523)) (lf 118210990497927) (lf 3162371) (lf 7379562404179991855128)) (node (node (lf 1026919682362613922) (lf 108863999754296) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1761367) (lf 3244369) (lf 92364614238248)) (node (lf 12282388627) (lf 1892515) (lf 819747502097350696) (lf 7896026214343152943150)) (node (lf 864792845361676440) (lf 132507192058031) (lf 123158389325900) (lf 1008906378532257846)))) (node (node (node (node (lf 2617434119) (lf 109956800544840) (lf 2617434119) (lf 2617434119)) (lf 4228309039) (lf 141303419314385) (lf 711652309242986520)) (node (node (lf 118208171532435) (lf 12348489760) (lf 118208171532435) (lf 118208171532435)) (lf 128106595131529) (lf 3490079) (lf 1008889885857792024)) (node (node (lf 57728185999399) (lf 17181769832) (lf 57728185999399) (lf 57728185999399)) (lf 794697) (lf 3482023) (lf 963862685006069800)) (node (lf 93696104703966975552176150) (lf 16577798375) (lf 1008901980485435427) (lf 1008901980485746734))) (node (node (node (lf 13490004103) (lf 1008923970718318668) (lf 13490004103) (lf 13490004103)) (lf 1441187619047702560) (lf 7986667575) (lf 83567984345112)) (node (node (lf 221195) (lf 140750642249760) (lf 221195) (lf 221195)) (lf 61028331806791) (lf 3391797) (lf 783713201681711134)) (node (node (lf 15772016811) (lf 1153052362329145452) (lf 15772016811) (lf 15772016811)) (lf 6510338079) (lf 756694357796782104) (lf 963870381587218476)) (node (lf 31339772813337) (lf 132506789388457) (lf 105558217089088) (lf 7896107282434980642868))) (node (node (node (lf 11745222791) (lf 1071971067906097179) (lf 11745222791) (lf 11745222791)) (lf 1728707) (lf 2097388) (lf 7379508360984463310872)) (node (node (lf 303139) (lf 127554355527716) (lf 303139) (lf 303139)) (lf 132506252353737) (lf 3522881) (lf 8265042151815214858270)) (node (lf 1071961176664260774) (lf 17181712606) (lf 900827138461597726) (lf 1008923970718318636)) (node (lf 106115288719541) (lf 16175177957) (lf 963880284506996808) (lf 8265006136212335362102))) (node (node (node (lf 1237015) (lf 7674737322161552801800) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 3326211) (lf 7896071238244798824472)) (node (node (lf 30239724216359) (lf 130854232637496) (lf 30239724216359) (lf 30239724216359)) (lf 1108007568553951382) (lf 3359067) (lf 8264925063722461151272)) (node (lf 11363716799950966136882) (lf 1990851) (lf 963862690173468712) (lf 864786791201767470)) (node (lf 516147) (lf 131957436235950) (lf 117660831105102) (lf 8855446061760190873654))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265042170506912530496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564843) (lf 1657386792662171752) (lf 123158389325908)) (node (node (lf 47832447000599) (lf 6789140487533087719438) (lf 47832447000599) (lf 47832447000599)) (lf 7047028807) (lf 3227913) (lf 900803493995544600)) (node (node (lf 100617059360903) (lf 127556503011396) (lf 100617059360903) (lf 100617059360903)) (lf 5839167561) (lf 3408225) (lf 7379517376979811090472)) (node (lf 16443154597) (lf 15906709733) (lf 95668450738220) (lf 900815588220796974))) (node (node (node (lf 11208351879) (lf 963880277192065096) (lf 11208351879) (lf 11208351879)) (lf 516127) (lf 2007157) (lf 6641584554839210524696)) (node (node (lf 6715326495144419672198) (lf 15838576672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1044949476249747592) (lf 3375405) (lf 8265105198911463276568)) (node (node (lf 128105521160359) (lf 17181868148) (lf 128105521160359) (lf 128105521160359)) (lf 761883) (lf 3187075) (lf 95663149137964)) (node (lf 105015777091735) (lf 16040911015) (lf 900818886352986164) (lf 819754093328646196))) (node (node (node (lf 13490135177) (lf 1008923970718318670) (lf 13490135177) (lf 13490135177)) (lf 140750441922744) (lf 135805928128694) (lf 6715398552731947221016)) (node (node (lf 86441664369572064459407374) (lf 140750776483872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 100949364644899552838074382) (lf 3424567) (lf 8264952079822667284510)) (node (lf 1351139265865949226) (lf 6375989279) (lf 83567984533528) (lf 109956397858860)) (node (lf 3825655833) (lf 1080992019110232232) (lf 107215269298240) (lf 1008905279020564532))) (node (node (node (lf 1712271) (lf 107761266884616) (lf 1712271) (lf 1712271)) (lf 97926681115941660810297348) (lf 210014103650366) (lf 8855247886883911794712)) (node (node (lf 1400995) (lf 101166210285606) (lf 1400995) (lf 1400995)) (lf 1728595) (lf 3375437) (lf 963857187447881758)) (node (lf 1466419) (lf 1925349) (lf 1008895937332641822) (lf 8264952088618760306734)) (node (lf 106115288703145) (lf 7584211023) (lf 5235114051) (lf 8265042165009354391606)))) (node (node (node (node (lf 1335443) (lf 1080969471202000960) (lf 1335443) (lf 1335443)) (lf 4362575917) (lf 132507192107241) (lf 1080981565829988419)) (node (node (lf 118207768879251) (lf 91269531746326) (lf 118207768879251) (lf 118207768879251)) (lf 7047028805) (lf 3211543) (lf 83568118824984)) (node (node (lf 8486322024707362447522) (lf 127556637229126) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 6510272537) (lf 3195235) (lf 900812289551695912)) (node (lf 31339772698647) (lf 16443613413) (lf 5235040300) (lf 95663149383726))) (node (node (node (lf 13356032135) (lf 1080973869248577608) (lf 13356032135) (lf 13356032135)) (lf 12819292335) (lf 134706416615604) (lf 756688305516773400)) (node (node (lf 2214797321) (lf 1044936275599491104) (lf 2214797321) (lf 2214797321)) (lf 15705137346) (lf 3522861) (lf 8264898036627138740254)) (node (node (lf 1044928033423917192) (lf 1153056756886061112) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14899888330) (lf 3383707) (lf 98961281417260)) (node (lf 9076653869361651925142) (lf 1908841) (lf 100066497560630) (lf 864790090139303988))) (node (node (node (lf 25840603750411) (lf 1080981565829988436) (lf 25840603750411) (lf 25840603750411)) (lf 565315) (lf 974953) (lf 783709903281045528)) (node (node (lf 122058542669966) (lf 140751447654432) (lf 122058542669966) (lf 122058542669966)) (lf 62127843434573) (lf 3506491) (lf 7379562407478526738462)) (node (lf 25841409253391) (lf 14967038111) (lf 1008889885857701912) (lf 1080973869248479276)) (node (lf 31339638497305) (lf 15906726091) (lf 1080969471201927232) (lf 1080962874132250676))) (node (node (node (lf 1237139) (lf 130851011411976) (lf 1237139) (lf 1237139)) (lf 15302435010) (lf 17248821441) (lf 819738700300075032)) (node (node (lf 29140078338053) (lf 135251071254566) (lf 29140078338053) (lf 29140078338053)) (lf 16309215443) (lf 3539277) (lf 8855401012569777553438)) (node (lf 12282405043) (lf 1925351) (lf 1080971123556745246) (lf 819750794793762862)) (node (lf 864792845495992472) (lf 7449927759) (lf 117653516156995) (lf 963870381587415094)))) (node (node (node (node (lf 1105927) (lf 1008911876090396736) (lf 1105927) (lf 1105927)) (lf 4362592303) (lf 141303419363537) (lf 7084261376612771282968)) (node (node (lf 118207768879239) (lf 828752495148040224) (lf 118207768879239) (lf 118207768879239)) (lf 5436416009) (lf 3408159) (lf 1080947480969445400)) (node (node (lf 31338833174565) (lf 129757942218856) (lf 31338833174565) (lf 31338833174565)) (lf 6510256153) (lf 3375473) (lf 8855337967672552390696)) (node (lf 65424633159703) (lf 16443547813) (lf 95668450983982) (lf 963865983540903982))) (node (node (node (lf 9740205152083657170948) (lf 117653516173388) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1581121) (lf 974935) (lf 819738698689380376)) (node (node (lf 101165338640520) (lf 936856480001851424) (lf 101165338640520) (lf 101165338640520)) (lf 12249124504285802504266) (lf 3506479) (lf 963857187447603230)) (node (node (lf 1400875) (lf 8560226107782356140102) (lf 1400875) (lf 1400875)) (lf 1826911) (lf 3506559) (lf 1080962874132037676)) (node (lf 1515577) (lf 7584161833) (lf 900825483422752832) (lf 900818886621462580))) (node (node (node (lf 9961448981879698046982) (lf 130849265942555) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1614019) (lf 1693418338862825528) (lf 8855220865286147522584)) (node (node (lf 53330676293663) (lf 101166076067876) (lf 53330676293663) (lf 53330676293663)) (lf 62128917192781) (lf 3408193) (lf 900806792127774750)) (node (lf 11142328850567594852366) (lf 12986944728738600452128) (lf 783715955963707422) (lf 123151745400876)) (node (lf 4362543145) (lf 62129722662989) (lf 109956800512067) (lf 8855401024664405458996))) (node (node (node (lf 1482899) (lf 7674728314962298044424) (lf 1482899) (lf 1482899)) (lf 963880284776317062) (lf 3195139) (lf 864774696439644184)) (node (node (lf 125355601207458) (lf 114361557975096) (lf 125355601207458) (lf 125355601207458)) (lf 5839052823) (lf 3195219) (lf 963862685005742120)) (node (lf 8929043885775664726162) (lf 1990891) (lf 864783498371137576) (lf 8264961095818015064110)) (node (lf 516157) (lf 131957436268774) (lf 131948912148547) (lf 1080963973643927606)))) (node (node (node (node (lf 10134560903) (lf 963880277192048712) (lf 10134560903) (lf 10134560903)) (lf 4228309023) (lf 7986896979) (lf 711652309645639704)) (node (node (lf 100615985488007) (lf 13153894432) (lf 100615985488007) (lf 100615985488007)) (lf 1044949476249747652) (lf 3178785) (lf 1080947480969461784)) (node (node (lf 57727112241161) (lf 130857722298476) (lf 57727112241161) (lf 57727112241161)) (lf 6510157849) (lf 3506545) (lf 1008898681950863400)) (node (lf 93696104730989123407757334) (lf 15638257863) (lf 1008901984982138926) (lf 8265105211006091182126))) (node (node (node (lf 92919001325703) (lf 1080981565829988428) (lf 92919001325703) (lf 92919001325703)) (lf 1441187619047669792) (lf 135805995245751) (lf 83568118562840)) (node (node (lf 1302559) (lf 936857579513495584) (lf 1302559) (lf 1302559)) (lf 44535523106831) (lf 3424565) (lf 783713202218582046)) (node (lf 128654538793122) (lf 6376054863) (lf 783715955561054232) (lf 1008906378532012076)) (node (lf 3825655861) (lf 132506789159081) (lf 105564055650368) (lf 8265042163909842763828))) (node (node (node (lf 11745353871) (lf 9127067656) (lf 11745353871) (lf 11745353871)) (lf 46734412161093) (lf 1999084) (lf 810731500911099928)) (node (node (lf 352291) (lf 129753378816036) (lf 352291) (lf 352291)) (lf 15101206729) (lf 3547567) (lf 8855337962174994251806)) (node (lf 1071952929991475342) (lf 140752589668560) (lf 107212987547678) (lf 1080981565829988396)) (node (lf 101717107974313) (lf 131957302051044) (lf 1008916278633300040) (lf 900819986133090358))) (node (node (node (lf 17044108140563) (lf 8560181037701221892104) (lf 17044108140563) (lf 17044108140563)) (lf 4899528773) (lf 3449251) (lf 8265006119719660945432)) (node (node (lf 100617059377319) (lf 135252279214136) (lf 100617059377319) (lf 100617059377319)) (lf 1108003719927611542) (lf 3391835) (lf 6715425583125804515368)) (node (lf 11363716799950966136868) (lf 1990819) (lf 1008898681950502947) (lf 864786791604420654)) (node (lf 516139) (lf 131407344877742) (lf 123151745400899) (lf 900825483691229248))))) (node (node (node (node (node (lf 1204359) (lf 8855337980866691924032) (lf 1204359) (lf 1204359)) (lf 1466539) (lf 1657386792662171728) (lf 131948912214083)) (node (node (lf 30238650327059) (lf 135249460641806) (lf 30238650327059) (lf 30238650327059)) (lf 4899528713) (lf 3211535) (lf 7896107267041817853976)) (node (node (lf 127005875364007) (lf 130855037943876) (lf 127005875364007) (lf 127005875364007)) (lf 712789) (lf 3490145) (lf 8264961092519480180776)) (node (lf 1098979476296319140) (lf 16443580645) (lf 98966985670700) (lf 900815588623450158))) (node (node (node (lf 13355835527) (lf 1080973869248528456) (lf 13355835527) (lf 13355835527)) (lf 12953575607) (lf 7852433461) (lf 6715371531134182948888)) (node (node (lf 7896026202252887867526) (lf 15972810784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1044949476249731208) (lf 3391789) (lf 8855401009271242670104)) (node (node (lf 128104447385737) (lf 17181884534) (lf 128104447385737) (lf 128104447385737)) (lf 778267) (lf 3219847) (lf 963865983540641836)) (node (lf 135802505339063) (lf 16577781959) (lf 1008905279020490804) (lf 819754093462863924))) (node (node (node (lf 13490266249) (lf 1080981565829988430) (lf 13490266249) (lf 13490266249)) (lf 140750441922744) (lf 135805122822326) (lf 7084333434206809341976)) (node (node (lf 104464276177038) (lf 1044949469739221024) (lf 104464276177038) (lf 104464276177038)) (lf 1712209) (lf 3359035) (lf 8855247890182446678046)) (node (lf 11068532865973856059428) (lf 778271) (lf 83568521404440) (lf 109956800512044)) (node (lf 35737953542185) (lf 1080992018976014504) (lf 1008911880586788928) (lf 1080962874132234292))) (node (node (node (lf 1712265) (lf 108860778528776) (lf 1712265) (lf 1712265)) (lf 13423386818) (lf 1720439936224313406) (lf 7084369463003828371480)) (node (node (lf 1466531) (lf 108862791794726) (lf 1466531) (lf 1466531)) (lf 5839167571) (lf 3391821) (lf 1008893184392675358)) (node (lf 3691421747) (lf 1990885) (lf 1008893184392585246) (lf 8855247898978539700270)) (node (lf 106115288703129) (lf 7584210991) (lf 13086867532) (lf 8855337975369133785142)))) (node (node (node (node (lf 1597587) (lf 963875879145553984) (lf 1597587) (lf 1597587)) (lf 4094074925) (lf 141303419363565) (lf 1080987068958376032)) (node (node (lf 87421443301511) (lf 101165136543766) (lf 87421443301511) (lf 87421443301511)) (lf 4899512329) (lf 3227927) (lf 83568521478168)) (node (node (lf 8486322021408760414342) (lf 130855172161606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 712777) (lf 3309923) (lf 900812289685913640)) (node (lf 65424767508519) (lf 15906676933) (lf 123158389325868) (lf 963865983540887598))) (node (node (node (lf 7305658333200028598407) (lf 8855401035659521736776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819292319) (lf 2023543) (lf 8264898033328603856920)) (node (node (lf 10268893321) (lf 1071957873766367264) (lf 10268893321) (lf 10268893321)) (lf 59928820162629) (lf 3359023) (lf 900806791724892190)) (node (node (lf 8560118005452542083208) (lf 7674737355146901635140) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6510321749) (lf 3408255) (lf 98961684070444)) (node (lf 9076626847213796245654) (lf 7584161895) (lf 963870386754863158) (lf 7896071253637961613364))) (node (node (node (lf 43432789794827) (lf 1080987063388209236) (lf 43432789794827) (lf 43432789794827)) (lf 581699) (lf 974905) (lf 783709903683698712)) (node (node (lf 999903581552427150) (lf 1071986461069115424) (lf 999903581552427150) (lf 999903581552427150)) (lf 62128917192783) (lf 3522875) (lf 7896071241543333707806)) (node (lf 61026049810471) (lf 123160269340830) (lf 1008913529116033048) (lf 117653516156972)) (node (lf 3825639465) (lf 15906726059) (lf 109956263641155) (lf 963869282075836468))) (node (node (node (lf 1466515) (lf 135249057988616) (lf 1466515) (lf 1466515)) (lf 1630279) (lf 141303419248833) (lf 8264961083723387158552)) (node (node (lf 55528894341157) (lf 17181229094) (lf 55528894341157) (lf 55528894341157)) (lf 14430134419) (lf 3457359) (lf 8855446048566051340318)) (node (lf 12148170899) (lf 1990887) (lf 92369915838504) (lf 819750794927980590)) (node (lf 833265998702641304) (lf 7449731119) (lf 123156241842252) (lf 1008906378532208694)))) (node (node (node (node (lf 1543626759) (lf 8265105220901695832128) (lf 1543626759) (lf 1543626759)) (lf 4362592287) (lf 141303419347177) (lf 7379409281792660979736)) (node (node (lf 118209782161559) (lf 1071946878649925664) (lf 118209782161559) (lf 118209782161559)) (lf 7047028745) (lf 3440927) (lf 83568521494552)) (node (node (lf 22542605918217) (lf 130857453863016) (lf 22542605918217) (lf 22542605918217)) (lf 696393) (lf 3408241) (lf 1008898681950797864)) (node (lf 93696104730989123407855654) (lf 7986864231) (lf 95668451000366) (lf 1008901980485697582))) (node (node (node (lf 10268778631) (lf 123151745400908) (lf 10268778631) (lf 10268778631)) (lf 1441187619047702584) (lf 974903) (lf 864774695634173976)) (node (node (lf 253979) (lf 1071964470836232224) (lf 253979) (lf 253979)) (lf 12249124504285601153092) (lf 3522863) (lf 1008893184392396830)) (node (node (lf 3154485291) (lf 9076870055333542608976) (lf 3154485291) (lf 3154485291)) (lf 6510338127) (lf 3539327) (lf 900819985864507436)) (node (lf 35737953558581) (lf 132506789404841) (lf 900827140743299136) (lf 900818886755680308))) (node (node (node (lf 9961593105863866925062) (lf 16509747227) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1630403) (lf 17248985325) (lf 6715425574329711493144)) (node (node (lf 53330676293657) (lf 108862657576996) (lf 53330676293657) (lf 53330676293657)) (lf 12396716465226540220488) (lf 3473729) (lf 900806792530427934)) (node (lf 96218744414351) (lf 141302345490641) (lf 864780749256523806) (lf 117653516222508)) (node (lf 4362543129) (lf 62129722466349) (lf 109964249694280) (lf 8855446060660679245876))) (node (node (node (lf 1482905) (lf 8560172030501967134728) (lf 1482905) (lf 1482905)) (lf 1035937878814244998) (lf 3219847) (lf 864774696573861912)) (node (node (lf 125356406513826) (lf 127555697705016) (lf 125356406513826) (lf 125356406513826)) (lf 103367511432038389123694614) (lf 3375445) (lf 1008898681950535720)) (node (lf 1482805) (lf 1925315) (lf 92369916100648) (lf 7379562416274619760686)) (node (lf 499763) (lf 1080995317913796782) (lf 5637783619) (lf 8265105215404137693238)))) (node (node (node (node (lf 11208302727) (lf 1008916274136842312) (lf 11208302727) (lf 11208302727)) (lf 516151) (lf 16577896691) (lf 8264852997332330070040)) (node (node (lf 118208171532423) (lf 13288128544) (lf 118208171532423) (lf 118208171532423)) (lf 936859236700815496) (lf 3244321) (lf 963853888913047576)) (node (node (lf 57728185999397) (lf 135255768875116) (lf 57728185999397) (lf 57728185999397)) (lf 794649) (lf 3252619) (lf 8265105207707556298792)) (node (lf 101717107957927) (lf 15638257831) (lf 1008901980485607470) (lf 8855401021365870575662))) (node (node (node (lf 110511187370119) (lf 1080987063388209228) (lf 110511187370119) (lf 110511187370119)) (lf 1441187618913452064) (lf 135805189939383) (lf 83568521216024)) (node (node (lf 18144022421519) (lf 1044943972181000224) (lf 18144022421519) (lf 18144022421519)) (lf 61028331806735) (lf 3473717) (lf 8264925058224903012382)) (node (lf 1351112876580225060) (lf 778327) (lf 819744752580083736) (lf 900825483422728236)) (node (lf 35737953558553) (lf 1080992019110461640) (lf 105558351306816) (lf 8855337974269622157364))) (node (node (node (lf 96217938911367) (lf 90169080578056) (lf 96217938911367) (lf 96217938911367)) (lf 55531042086981) (lf 210014640652382) (lf 810731501045317656)) (node (node (lf 417827) (lf 130852890460196) (lf 417827) (lf 417827)) (lf 16174948553) (lf 3227973) (lf 86866653708318)) (node (lf 1071961176664260750) (lf 17181712592) (lf 86867056287774) (lf 1080987063388209196)) (node (lf 106115288719529) (lf 1957999) (lf 1008916280780783688) (lf 900819986267308086))) (node (node (node (lf 17044108140551) (lf 8560226073697495678984) (lf 17044108140551) (lf 17044108140551)) (lf 57729259987013) (lf 3482023) (lf 8855301930079440338968)) (node (node (lf 96218610196615) (lf 17181376568) (lf 96218610196615) (lf 96218610196615)) (lf 1108007568553853078) (lf 3490139) (lf 7084360464600666636328)) (node (lf 12416622771) (lf 8929278100447367282850) (lf 1008898686447255592) (lf 7896071250339426730030)) (node (lf 417835) (lf 1974385) (lf 117653516222531) (lf 900825483825446976))))))
set_option maxRecDepth 524288 in
private def p15780 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26c251cc33f142d28de10c8462946328c436b4525844e149251ac9dd0d9128ce0ef824294630c4c36d4a2f8672278a516ca15100928ae18388029453089450b4a27929a25661a2822512b128961f3846494470d1c4f14a21846e134c4a689e0943f14ac2014a1d81f2065a4f6c43708c627b422a493f859a24fa50dc11711d528662348a00942f10d42314a1586262002509c5b701aa177a508c1e9007a02d2507c0fb032d28360b3843701f6065c262853113c5275e17089d6941710d421b87e294130aa41614a0787ce261a502c3e707ca1e12501c46f14030b841af49ff8d120c4c34249fd863220aa4c3c98708c927ee1a5850693bf08c44ef49f9844a118c4fbc94f018527d627782c093e70d0c4f8c2a913d127be1f7846493d3119427782c293af0b744f4807713ad27b623e853093d7134429a44cd899a14d24f4c46d136b116422d838d136a0f724f3c2290491279621d846293c7087c4f0c43708c5277e02e81a689e307a412544b7896e13c24eec2270491276e156832c93af275c34589d9862e1a8a4ebc321078d275611381db0485274e03d842f0359274607e8158939f0e2c0794247844e07841234163845a27040b149cd871603d24abc02312ad13de4d6842c85e313dc178417580de05d24e5c4c7097205ea4e4c975002126d61ba842c884310840ba498f8d3a0b2c3544977827a08221b2c37506ca10b24b4c38304c514b6114894a89e70e642794529899e1182293c47309860662292c1e10485148e1e7813c848b089c122451f82760dfa250c4a10915146e11582488a2726044d5451187320e1420683c085af137c16b450f8452091a279c413077d046e08d88d489bf13cc26f450986960322280c02104e913fe116897689fb081c0d943a193060e8227dc46f0495046e46d811b11a513d611a89b489d70b2c4b440c3816e030a062c0b70189030605b80c0899b142426644d18a1213aa23dc4d108f511e6280847889d3146c27444bd8a4612f21e4c5290791132e29484ca88e714a423944e78a52139a194c52d0651130629684c08943144c25044f38a3e13ca24fc51f093d0bae29382ea800b149400243c98a220f221b0c50f06c10ca627d8328899b13fc19444cb89fa0ca2175c4f505d5080626682008993132c100447389920802002c473000911e623c800488f711ec002427784ae09da23bc34508ed04f6072813c821b038c08642ad84b20ab24a0c0d5128103de07080f681e7038407940f581c203d2085c0e30215099e12a826684db0954136417581ce05d2016c02d131d271e10382050355271604580109387008413c43ab80420eaa134c38f04d127060cf820887430e8422049a5867226924c8c02d132109961268264898f14b42638200937f08ac06349bd883e110a4c6c0e31319266e1a6822b019909a612a826882ff05fc104450d8a4e14341b0410f81c6043a01ac183085900ce1e583dc800300cc0008034865702c44cd42ff8276082217ec3a112fa0dd41fb426b85fa0cac17f4203805a0eaa0d8c25504d506be0d78203036126ee1c383c28913147c24444918a26124213bc02704ed26e61a48358931b00b44c649b781260d3417d49b5838e1372078c0e101e113760ec81d50cb112ae28d84aa895b137425641a7869603320d0c1a7034208224d8c22d0351129e4d884a6936701b403c44478d360fbc3294445888a0dbc22349b18a5214ba088c0e307520442267c5370402137426749af833214c4262c5230989268612a839304d9267e1a583589257267c4d044538452090a228c45108a624aa4d6c16d041126ae1cc83c08a43085411b447d88fa1482131c24d04c526a644988a3023222624d3c8070dba0344345496985520cc41584507845e25a226cc0b7043a02040604477816e088402980c286470d5411d82b98a0e142426c42b385660c8c15c4475800a11dc23a49a586aa11944d1c94d0a05268647b844f1231267e229844d11f926760b681aa933701b405344e18a0213824ccc06f041109d612b82749327095c13b43ab84ae0eaa249c9930925258e1ef815e893311fc24c44ef92c613ba4cbc3cb07e90eae1d58276932b038c08849938a5a140a13cc25704f1264612b83ab04f1263e07183ab022126361d5810e88ff11fc277498b8a52129a27cc47d09f126261da80e911b5261e2958406878f0c6441643c5878a0d8c1e3498581d222524c1c36f06ea0fd24c0c36306ca0fd24bfc34312b125f61d084428a5714ac29685148a3311fc28c497b83d2090a4bcc1e7048525de0d9820702c525d607280e7041125ce0e5834304320f944b8c23912df2514232494987ca25224b6c4d5097714a425d496b84b2096c19646178c2e01dc36149698122032a135c39304d50fee231894503e90fe61fc836d07f5259e29b84db846e120624084da896f120425b496587ce10dc230445f87ca0d0c21b845e92c7146c299496188ca257e0aa85330967146c259495d87ce256e1a3846492b30f9423244af8a5a12ba4abc06d0021255626989538a5a124a4a8c345016e0f9411284650186253e29a849b8a12126a4a6c52d0a55252e0f28242929308641a18465128f08ec4a2c52b0a5a134a4a1c2cf066e0d5211fc37506ca117411ec077085907d611f81f50479250605b833b042e030249fc3e9081124f60df82130479) (q (ReplayFast.packedGroup 6 0x8bc04880c689db0d3404980c889930d3404980ca85c7088c1f78960829308bc04e80c6828705240fc8142806710440194097812e143c29380d10d02143c29380d1012e1a14183861705c6143c29380d1012e1a1c34142e3812e143c29380d10c72132427682e307ae11a44d346878a1e132404b84ed05c6149c068868706921c344d386d385c20d6230bc50f0a4e034404b86810a1e149c0688097099213b417186830c720d7c16382e11496269a2eec0fd03e500e601c80688a4f132404b867306322002276c0d301aa19ca171c80501a21a2204bc4c90a1e025c5098a2d01aa0b8c3a5821700ee1ef40e58425041a17740f180730022149c38984ed12f1149e01b82170396083408087e502ce05ec276c4bb09aa08da171c2e314590e560e58a3085c703543a582e3072912b61068a52872b01dc22e87bd07a2072c0fe42e381aa01dc3de84271055078e1ca80f68203078c080812882c30b8c034415d82c208140ae438b868228a204bc5270992025c03b85b70b6601cc40087fd00221b4c01b83330e7e1eac10782c705c2201c3ff83d705520ad427684ad14a61ddc30b870901fe04c6098838b02511b6e21281fc835f271c0ad40978e2a0c1c2878217068e025c23181af0a6d0eae04a80b4835f1b6c10581cb09b5025e2878527042e1b6c10581cb085e10dc0d78097104a0eac11b438b871603da1d5c4d3129a25fc50c882e812f26e416380970fba0b843ef8a4b0fcd06be39b8749012f025c13580b5075606ba38aca19105a206c3a388230e1f0f5c386c2cd14891b6e03b87b900ee0c1c3dd89b9058e0b8438a86da8a4f01dc0da84c90a1e149c10b870d137229043878359066a1e243a4882f07ae2072387c70d1372149c5208359066a085c0da87890f7620bc412881d059a1c3a3c4c789060e1d1a3c4c20d142d1d3621a82e705520ccc26684628e1b0b84293878907a2085c22e84250e1a1c5639587bf07ae1ed2386c1b5041608dc26984d5129a12ec0bd81670e1a1d344bf87448e1b25e438683d70fce078c38a470d8fba078c38647898a4e0b1c36d870f8416085c0da8347046e134c26a84d7129a262c28c846508c610dc38787e70e9a078c49c87148e1f0f9420587df076a078c38746db8f7e29143db45279002149c369c9b91455149e1708807058e1cfc3fe87ff07ae0aa419982b5144e139227dc3ef12be119a264c50f0a4e1b4c36d84fb00ee1e240da81e1140602dc3a68715105a1efc3f38225068e083c2138979086e059c25c84bd099225342608135026e119c0cb878b07be03e4114815a8f1311b412543a98752043236dc81f09f61b6c418831310591b6e235824b03ce149422c845b07a20f6c216841f0db61ef43f286c30e251b6e36d83130fc11b6e21b892689f707a436d874d09f6207a36dc1e90f121b6c03b87be8f131e2423684f08f1308943c486f90676083c05b895b0f1604dc29284cf0fcd256e0f486da8f1302dc1128347041e1be429287890fca04dc267493981d2052237cc22912f51bc623682488da7149c28786d30df20ffc23689e709e20fe41e286f1140a24e237cc9e1048e279c278895b0df20874110876a92b712cc299895a92730ed449c46f993ce28144f383ff07f20ffc1e28939076a1be4387813700a605524f0c46d0da5256e502893b844a256a369c6d3103f1d2c18987468da71b4c1eb881b0626207a369c6d300ee1ee418987bc8da7083c49d86d314a612944a6895d844225724bcc20f01d2073c0be493b82ee0ffc22981e9078a03c44c4871106261c4a369c78906261e1a25bc2d5130d0b0e0298155096e0b0a32dc22912f1149e28785270cb6034c4fe86d31275258e236845a8da711b4369493b8a4e143c32d80d313fa11b41ff89e7140a0fe449d8459071a00d61ee8375006a092a267c43702ce133c231465b93fe18e4112846d13ce1a0c502864912fe04dc029895e8a4f143c293846d13ae0d7a293c65b10621a243a58225016e11ac22c89e7049609243c481b50306089c09b87bd0fca083c21b808102ce149a32dc0b701a618e4345822508d611644f3824b049219240c18227026e196c334820f13c2059c26746d98096258a25ac4b502a91b4e1e8845a8d87083c0b381b901d205e452881488d570e4407944b5893612d230bc3ff02260ed40e78a3c8a1f1b6436686af0da6083c36186170a1e079436b824b08da1aaa36dc46b0495143e35786d3041e1b0c36c86cd0a1e1b7435cc46b08b2060c125450f8d5e1b4c10786c30db21b3436b861707fe143c355c3150db5143e23684590306143c36e86b9149e1aac1e283b507f224e2369c6d90da628d42978a3f0db61b3423689dd0d92087c21b824904521ae42308a4f87de1b524f0c33913c128d635786d90d9a139c51a846d08d61b6c36e833107ae0b545274a53826e051251ac459084a12ec36c86cd049606d40c186c302f6059c51a4a49929a25fa518c42703fb08340fe46d98db228c20feca4909aa08dc0fe81fb028a05ec528c4bd095129264c584bb1491293e15a82a90da9293615482b48db31abc526835906921b6418386d6949b1b5416382e10da61b74525c3d714890d761a4835c949305140ff817a948f0e340194a4584320f94521c343130d2906234835e942f08dc269894d142d28fe18986d6947b0f1447b4a3b820a) (ReplayFast.packedGroup 6 0x29fa474c869022e23a2409c9050502243213fc86b10ca09fc43341fb83f60d52191c33904320c8a33dc21913490c0612d837b06e2110c180467980f609aa186c67b0cf20c34409467b862a0c0c33d45eb86620cbc2f54a898a4e1172543c0e1150d174e18d83130ba52a1e0718128871f0e3c136469f863e0c2c189869e950b0c2c189881295070454449416f92ea05bc1044021804201a2540c31f0c3b0c4c30e4a7f81a61502249c33b042e0d5424980c294fb0c7c53e4a1586362852507c21b141d29f6189867894f708644b38a3894f30dec1b4842c894f294c2538100915b22544e788ac947f28fc2994a4788b2291c22d4a77826e054a53ac6fb0e0e12c61f38347016e059c10f8a77026e14bc24a84b108ce03040ca8152943b059c53b419f8412067c0ac49e3943a278c3d849a781f6070c4d38a0e941b259c3dd49f186860f944f841b98372088c506409d843e027225ac22d096929ce39080e90ebd299e0748892942f054447749e3846a29ca24bc20b02f5053e4a68a17029d0c9e4a68a67064e278a085c10b092e131453a4a77826e083c2394a75886e0ea250dc6870f510ea60b381bb07512796107882a8f7b089450d8a38835708b407e8225068e1ef44f281aa94e728740eb866294e30d0c3734a618472288e4a28a22935f26bc53087b0935f072c0de87da92e308644b84085843e027421d8085135d1b664a9894d0db1211619f8343108929be1058a649467089c519409d867e0272533c16714cd29b607080e3025529ae1f2879692f708ac4bd4a69810a296a0d6c1730359299e21b814e94b329642694a6584322972531c4d3129a28e2415c437105528760e581d10cf920ae10f81bd02ce02dc1a3881d1056133c298804b026a131450e815885eb0bd40604a6183821ea252fc04b014308bc050441f883e0dbc2214207845609220efc0fd09fd06be11680fd03be081c24d8535103a24ec21783df035d081e0ef8225068e137c060804b00f6067410387bc94bb072c11c4a5b843e10ec4d787ba94b3254c26f44b592a6253425a82070db1295e10982388db3089436c4a5582ce14bc25d817a949f25342178a36945b10dc51648eb91d6134a525c2290491292610c897e948b08340a243fb842610dc1a183fa840308040854a25868e089406044df844a137a4feca2514891a26344832113f91a2635083170d1128964e88a24948b27443ed4a4187be012c0ae4023820a28ec011815c947f146420249f7927608941a389f6947b1a1c39e409d8876119a04cc09d0132004251ac18308b1212e18c884a93ff27fc2f949c585de0cb22f9c20d047517be2f785f3002112d61a3822512a625344e240a78056029a1c8c1370969080624d820081eb061c1c880f489f70d0c27d41338a6a119a00fc12b0266007c4ca4a1b8a6a126c04148eb929a20721a0c223095e0d02469c22311a5053e10d894d0982053c26348db88ce0fbc3aa481f87ce088c4af810082ab0abc40f40cf84460f9c0aa40a1869a028406748d393de1d5225ac3e90969047e08f88ea90bf11c422d41218306117208ec11d11b6286c435411d90be047409088d293d30d0c4f4442388461c2c0ec867c85fb22a417e88a692cb2534438c21b12c9218643888ef022e238a42fc85f023221824f2c42f00f62792294c39b0a52110a4e9c225068e274c49d4a3187ca2342516c4350fed28a610f8a48835305b40d448818d0e1f6a0c5c89911020544453414d83160532513c223147114a61b383c0829b086c0c7814d0a51007600e80a6944b071433e4111826604ac00f8110875302040cc410b868e1362016c3a9005a042c014826a942f0c9c2314a1381f6239421b83a911f9281e1fc88a688c30f9c1fc88d0829f053c2304a0587a205124ffc715095927e61da88a293df0d0c4f7496992d214da4f6c09504e609aa4f2c81d13a7253c06049c5903a274c06046d992761b6426f43418682054a0ffc08f1389053e0ff814f032d017e02f801093c301d400849d183ae0704337442383aa075c317412f840e147a020c0ff008204ba0b8c171084503d607a818682df05bc00844b588ee088425a49cd81fe017c0ae451f92ea147c10449c3842e084c36542a7854e270c14e49a783fe054a4d1c1d7116125a624082389287120423241d383a607d21bfc3f107e60dfa49cc223140d20c610f89ec8203088c512403d807a040201cc05b0071185e165861690570d1c4fc42eb84a60baa40ec34710391eee10f87ba903f004c4b444518456069a226c44d08a110861c880f6830306042104127824e273217dc22512a6253417d44c98456132217dc347103a0304217807b05f5207611284628f7b03f44d847bb867e2792232c1d703e90d064a6846508c20c9c0c984c681070d0404180c0849311ac12441fb9346118a0cec22d13a1066e0ce81fb0335108603784208707004c1c182648f6f007403680af014d1ed60f481288d030e1434047ab81a603442e444df868e030a131c4df04c51e264aa82388e2b12ac26b4687868e288c4a784d88d0b01141e14681882e0f02241c943144e140a018c48300610a8602383bd0541027e10b82388137026c04f8010830b06140f14617866229321edc3db07b20dfa293c42908560dfa287c22f069a0284065436f86de0d8c2164279854e0a7c1ce82788123))) (q (ReplayFast.packedGroup 6 0xdf41b98443022608ac0718009001a03842eb8119022a152443088ff124e246c0f38435137602942d7829904d51526089822706e60dac07180e10482046c2a483c1083611bc47a83530b61175e1be822706e6110c07188ef11da090422788e48ba3039c0708187048224922e4c047077d1576021855c8b8b0dac1be842d08ba0de41b5845908d60f722dbc20f099d16a610780b7068e04dc267458f81c2038c08d81130b030dcc1b583c08adb01740ac456981c2238a2b0c8d510c6045c472455d81c603843da455b93de2514290454f80f6296a2a4c89b01c6038454188988a4f0b34504451f81fa2672167c351059e263c34a42cf859e0b5434643a584561bc2060c78901810426084815c871f0e941c787fa87b708c402e80c6879b255423b43cb8416204a1d2c7f5060e1fe44dc82dd062e1f9a1c9c34b03fe0164064438f86261fd21afca4f09a5064616e835e831b06440c688ec831f22440c7888c807f00fc00843818696069c00580ca86ff009c13a436d871e09b41c9845c86d30f34156400b8016255a1b1c00b151105be005816e861b002c4f04099801602620ffc00b03fd017e005805e85b3002c28f412f801604ba13cc00b06fd026e005809a84b7002c1ed42578016149a12ac00b1391049e1c082d90f09047e07481428023002c00840f781ee18a40e5862481ef07440eb86fe80270c34007c815102e0c2433e400b8026002c007827904a901264f7894f08ed003e093800f002617ac005400f8026002c07b800f04b60d8c02482c706aa140c4a9894d04ae0db2024c049023d0ae60e582b8801f047c009800f00150d8e009800b06d203dc06a8362824f049c08f4369823e003e007836881ef004c00580f7062617121bdc34d0171095e10c8257146e10bc135807b128215744bf856c86ef012c0c543718446295a14ec889142e248a131c88711da054449040f781ee047e00982630015046e08d829d022a047a1b6c01300160da6189836c86c70c4c2b04301859a24e217ac8e911b10a76472811911ed028602e80a084ab0c4c2eb40b980ba02e2024c25704aa0a7c1b8836904ae0954024829c84e309c416042b9857208e216dc2cb06a90af616f82a1808a01a2131c31f0626152212dc33706761572005c00b0b920bd407bc07714f2116422e846b0579002e005896b069a096a007c257069a024c28783008017002c2d4823504c615a403b87ab0a9d002e0e5837706d2003c005858f0bde03dc30783dd07ae1b6c22e40f781ee0a8413c85de81ef05dc1b480f70b1e072c11a858101d20b6c0f988d486af03a446a426384c60bd630283190a9d098e13182db84f2049c2ef42bd86ee0da41ee42a7859a2932131c00f001617bc307837706d2163c1ee83d71149091610c826283b7076c12242a185be0a82131c20b14c6299212dc605060e182a093c25704aa0b7c1e54013824e004c16d835f08d2049a009c27904b6267c009425b85c2049e093837106d2095c12a83bf05ba0e9414f404980920f0212cc94d1491049e50c825704aa049c16e829c824f09e41bb837104b2096c2f185d107ea0f9409382a704c6025a153c35711a1049e13c85e30ba20f941bb837107ea267c04b82bd024e2322009c0970025042e10e810a84f30bd414182a704f20954481427984f20d5c18d83170c090bd612a82a704ae2402153c27904fa0a34145827b06e20da412b890b054e243213cc25704aa2422131c34b0659033613e828510ed02e611880cc8027180400980b906b20d2413c40b981720ddc1b885e3057a098c1fa85d107ca232215ec5e306ee0dc412b83f50ba20f9446042638172096412d832d0696049a009c60100260d7a093c5d10ab60af415d89f68027180405c825704b2095412d846f00260bd419683490bb60dec21a88b91196179c46140138c02004c12b8255053e049c14e401388de0ffc05c835104ae09541b182f5053a105c20988c9116e233c44b801304c50bd605c825704b2096c2db899f04320cb42ad8335069224ec2ed837b0a6a10d424d82f511850d8e12b889f04b2095412d878b06c60aec196834906f617ec21a88b88f1702e445085e7857617443c582af0bcd1e2e12b825904aa096c1968349053a0dec2fd8417086a247a300c2e105ba02e41bb83710bc60d5c2e883f5146102e645a878b06ae095c1458601017122d63c5825704fa23123c5c36304ae095414188b28c0309ec1b8836904ae180445e82a71189180613e827b06e20da412a88bb116a0a9e20d83be81bf037406f847284f30dc41b4800b04aa0a9c1d282788797011414f42a184ae0954150436387960d8c1abc35712d50f2e12a88b486f70dc41bd8440874b011c1e0436d861618021b1c2551175068e0d189c082bf0f2c1e7815e85130d8c1b683dc84ff0a2413f40b98172231c14288bc81730a4c14188be800b02e405d800487030fbc1f3882685b30f943c54263855e0e0413182d887330e641d2812c82670d1c111847707de126c0994a5787ce26921c8c053072124460e08a569213244413e8908951b04544774a7394e61f5a545c0e9039a23520fdc33903f51c4e12e871294d311b422c4a5d82ce29a252cca5903e9204e0e58a7a8523082c52e40c5844a0312144c81305220a244804845867221124f7c22313dd133e10f84ce8a73035c29c4a7f81aa) (q (ReplayFast.packedGroup 6 0x60e039800c82ff0d2c04c80ca82df083411b415580e20cb208dc3ef1349045e1068322822b0a2422d411380ba0572073c2cd14920f9450f400980120e4a01fc009007d002e004800a81cb00241b140e380120c3204cc0090131038600481fe80bf002402f40b3801209e204dc00901350296004825a8023002412b400d80220026071817f022a003408980b306e61a0407080a503e60394004836b078609ec2c084130836224c08b88a1114a229c14d8299113a055444f40e381c603960bf846901cd038e006811301c2038c0598115014a07cc4d480098236029405980e50012061c117816e8237045405280b3001a044c0f84115801a02cc08a81d503b202942a04115801a044c20080e301c2046c1b9836b07860a6414d827b02fe0f04209841b082e235447c88f511f623c408a815585760552059c00d03060754071800d01c202cc08d811306e60dac34284008307029403b85a301c6003407080b30236044c1b9836b078601140e78400816701dc0bf800d02260dcc07180e101660474340836b06fa10b422e4117801a038c07088931132045c42e417f814a0034089837306d6038c07280e10306062c0ca81f303e215a443081a102fe0f0c14c81a504d5060e006811306e60df40c5819503e6060c49284410895065600680e301c202cc430418b8a92003208ac00d01c6038446b88e7022a23ca0a6c22312c10036006814d01c603844ba80e7045e08c40c5845b0aee11a40958129077a104c03181b0831705340738195001a25d4118822f014a038c070823d031629b409685af008e018c22c840f0363174c1b9837d0886038c2ce82630b61062e0738195014a105c20c84590b5e22ac47f891306a627f2006c14d01ce00340c58195014a28040c3418b829a00340738195014a11a40c3c5390aad003600680e786f225d2006c14d032a038c00680e100f2039c094812d0242105c51a40e7801a065403c80a501c6039c07081e70256061c1de81b100c6062c22d840d02ba08ec4d182328477038c2e085b90b66164c12e83771105062e07180e1025611a4209815d0466062c18f859c8317038c0c5423381c6062c29e41e792ea02940718121146a0774207823300c605720cac36b01c60df40708077085a117422c8417008604b20c9c439115105360a680a50476214c2ba819503ce15c410a856f026e17cc26984c701c622641b9837d12ea08bc2b98193088622a211ec34b0da508ee11d80a50ae908ee2a98195042e0534071823b09a6254c4a6844f0ae201242bc4195841a15ba0a6c14d014a15d40ca855301a214ec4ba8379047a11a422c4195829a0d2c3698379070105360a680a50ac105360a6804b032a15d40f385710ade15e421dc137042a152a0a6c14d0aea06561158974829b15fc1b980e306fa035c10c853b03ce065404884ed0ae215cc224857b08761eec443885711da14dc0a684da8a9727bc1f7895e8a7314e42b2855714fe03442a544d989b2255449e45ad81a213622d0c137019d15862ba855301aa15fa29cca7f0a71155e2ab8a7f0b8d100607180e10ac10b5e10c896712fd0abe1ba83dc82ab0abc0aa840105ad033614380cc8b2f06ec52e438192ea0e02062c347018904be102812e8b2b06f452a414d82a205320cfc22d033d164610d89a6829f086c0a7458f842a27fa249c0d509250fee0e083fa89f7088c27d43a9843a0ea22c3c2270491161625a84d288ab115404f419580ee06522c1c437029d15ae16e899e87ef139c1534379814a163c1bc85910ae90de62b5858f07ee079c1bc836b07ba11742c185770b89160e2a980d1047a14ea2bbc45d06d6161a1fbc37906e60fdc2c7858506d616442c183e70ade0f742bb83d7123916462e2837906d60f7422e836b06f20f742c3c37d0b9116161bc836b0b4215c42e2858507ba16540da845d02420f5c21281fd0b2115ae2c7856b045e0de41b981e707ee02942cb8587114d165e2d6837906d60df41ee85d1113515ae2c7837906e60dac07185bd07ea165c0ae804b114e15ac03283dd1142100445245ad8bae16b22cbc37906e60fd4071800900c2062c1bc837307ea165c45345bd814a155c2de85db0b960de41b980e307ea08cc0ae804b12a1176e11680490b2515ae2b5858314b2175e0da85c48b2f16841f285968ad3038c2b488ef0232246a2c7c37906d60df42c783dd0ba311742e4c121085917161b9836b14da17245434497836e059c24b45af830607b211ec36b06fa08f22d6c1c10ae5161e2e583e70b251046208815c84c710dc131456d87ca157616689868aab0ed4202453f947e24ea28fc1dd0a3d11562698953129a113e26f8a411275079e07180e5046215b20cac20b041a161a0c7c13707ce0d02057c42f08a902961be8975044e0dcc221844f0b8a08a41158009001a02bc0f281e7014a063c21b80e311da224407d8555010214f20c7c5530a76063621b8081112102be1be8975044e0dcc221844f0456038c29f8a87015e15740c6818f111d06360ca818d11c9157647e818d112102be004800d015e029229fc37306d624ac125846b0781113e2e28975044e113c2b9855d0b5a0c6429f454981c603844718a8d11fd113e113837306fa039c0708443089e15240c385d10482112e2258926889f089c1be83730886038447088e30482113c46a4549844e) (ReplayFast.packedGroup 6 0xf5c32683c192b227ac30b427985b6034c0c0827887171954069825b0d81060606b825b03010b0e09b822105520fa41614181950206041b14337844e104c4cc807885430cdc16d429d853a035c12d82a105b6034c13c829d81ae081c06b846b0492092c113845b08b228d41ec836f0716001c1fe806105390cde0698a8085db0bb4271432f8446287215dc4e105750b6e20582db01ae0f0419b832f1066012418f825b0c310cde111840907de0cdc4d2440b85b6035c205864b040e1aec235868713ba1db2205c2db01ae081c23584210092102a210c68d0dbe1a1c4ee87e886e30c7c189863e863b080c33c42db81ae0b6c23588aa85b70b6c1988421085a088c4d2812707de0c741b8442d863e0c6c324442185a20b5418f868a85b7101c16d4337863e0b3a16dc0d7066e0b6c16f88cc85b7146c16d433781ae11ac16d825b01ad0b6e18f8331084210b41b88503066e0b6a216c94d084227bc1b844218c261934241865487630b341d8441b81a2136216dc33105b5068611a81a08827089c4d6440d841a25220c9c2f303250f56116851e86ef086c2c140c1842e030208dc04b0299035e1ea83a702360ddc06b80d50c31102618f868c86ef046c20483768817186418a86e08813102418f811b0092192a204c11b074e0f5435d824f0d61046e08d840785960d8a1eac11b063e0f52200c01108b10f5633a82cb0ced0f0e128867682370c7c08d82a18626193a13cc613062a1af208dc31f02350936130825f0541046e08d83a704f209341e1833100921a321e1c27902360e9c126833b06aa142c24083bf0926014c31e424d8c320cc4126861a87830c7c32543bf842a17ca1b8c3710d390ec61f483d7080d046e33b86470cea09e4198822302350eae0e08a2f128a0da6106852084f329f406a80d7074e1872131c34d00ea098a0aac34d08b60da40aa8278874f0d3413c807502aa025604a836906c90e4e21b86668717001c4ca4387858a0efa1c2ca2f0cd90df60f7824286f309cc017411991de246c08c88e286ef0c4c419423b867208ea0ffc093069a07fc4db4291842e0a421b2c36508b9061e1bc818706ed0de60c381d70396195a1bbc66703a21e8a1b9c1d503e90dae0b681b2812b0bbc4ed408d812a023215cc20b05720d521b1c31f06261a5a157c4370b21070e0e18a0e811b0234006425384e60a7a0c0c22100a6094a01fc00d007e0eaa0bac18102ea11741b382ae800f001c03c436180de25da0f1c1e3084211721adc69f10961a92191c3130ead0c361d883d508150bc621b87f684bb097415842a185420aea02fc1ab0de9001602f800485db017c23d42bb80be0d8215bc05f0a190a8602f847884f7017c23a4257809601ec284417f845e05fa129c3ef059627ca128c34507d2014c23b84990a4d040610c89470201093e10c820d128e27ba126c2cb07de19ea11dc3550a16120453741ab82da07740d5423381d20766078889282e30bb40b8408381a229ba02fc23b0106180c18c854d00be159c03b85a7084e08cc126825303b20bc202fc23b0106180c18c83070a9a1824049834d00e6017a0ecc0b703b1017e04180c90bfa0d0c041824f04a2012c02f82570b3d08ee19c827b056e0a8415d83130bd20c6c0c18331047617541b68037012a09cc508846b054609ac17cc39b05ef0b141e042a186260adc13d824d049e0c6c2ea82a103060db413988b2858b0e1c1c2845c85770c4c2e142b786160c4c2ff42a181aa157c14dc4ed00e608c213dc31f04f50a6609b814c84f70c4c2a34279869a098e118809b019108ee126825304a2116422d89a107a2216411d425b869a266c115800b0195095e1f789ef09de0b1211dc32909ca0ada119c0830466180c19985f084670cbc19885e88463016400641a5801a052602c8148810708c40d2808304660c5c2ec4233860e08c60d285ff01060c3c2ea41d984a609440ec41a5834a06c61a48230834b0d241ac82c70362020c12685b50b760b842c485cd0b7e0f5c1d983e505660694201423188da0d6a0d8c231062e06c42f44231810606c42e741ff85f20e9c13b41b183fe08c40d88083062e08f42f041ff83fe08c60d88a190c0d07fe128825303fe02dc19983470652134c0418317012e0c64537854300ee16920ffc083062e15620ecc3470651064e0c48192838b10dc1c741b1838a085c0d881d9049a094412981c5068e02dc19484e5056207141a380b704a2094c19484d3042e02f404182d3012e17cc2c541e787a2109422e41c5838a0e04118822f042206c42cc85ab0b1a04dc1f383d7041a294c1a084a48363093c12882cd068606c44bf41c58106156418b855e834b134428e408385ba26e40414193888a064a041c083133e158c183855e832b132c0d24191859a27a2041c083032a1792041c2dd032a0d1c127825103220f944ac85310a6613e423f82c5010602fc4dc85ed04a6093c21a82f681070b744dc819107ca2564128824f068e14cc23f82c5009606541508535093608940414191832211a40ca85f48107151404185ec832b06442348347016e0b744dc81e7038a18341c5852f032a0ccc30341e7868e02dc2fc838b0a5e06540ecc3330bed07161a3824f04a20b344ac81b187ca27d20d2c52f1471068627a80f6832b094412984ca83171024295893a830f07040e281bd0cb1)))) (q (q (ReplayFast.packedGroup 6 0x38c090804083cb0f5c1a3821903b607940fa82c705ba019c0328987012e099c1ef815d040609fc1cf838683eb0f5c38681f505d6072c01c80e30cbd07d61eb870d041a29ec4dc8698834306d40f181a1030e03f4034812b02ba011c16284f283cb0f5c17941db83b61a5431d8619026e0f9c1a3829c83b706cc11181db03ca190c31e811387ce0aa4166811283cb0d1c09b83d703c9076e1a381ad026e076c0f2c69d03bf0fbc029814c83b70d1c4ae89390a5e0b344c584ad0ced06ce31086150c221c3c30d41ad8c8618dc386863c832b1c541b44143828606541038032832b050c0198249044e19bc21b86410c3e0d1c108846b0496292c32981950cc6079431781ad00ba119a0d6c1430066292c2234195828600cc12482270cde10dc52586530c3e0d1c10880b7065e14bc0ca846683530cf415482c904e106561f7869a828719f4320820d04321a6c1a181430cde2744510418180b600e407f81808287050c34d83430d260aa40fd867d04321904106861f016e1a84199806b0d4a065429b8481046e08b433e81b50396108c33180fd01c6028c0d44195927620741ef842f00de05c40a8c0e300b60572037c22d00f226cc0d6806f0bba06ca0a1c0330c82194c34d867d026e08341a189ef07de14dc0a6848100a6148430f810713f9044e02989e880bb14cc2598531098a0aba019c6930d521a6c166814302a208a4121864107ae065402e837b07b607ec35284450f6e0cac21a80690052247c0898981006506561f283430c3e064e112898682a3190432986a90d260f5c0a181510c3e096c34d8845060105463548693068e1a6c16682c282970b341a282c2828719f435486930c820f5c386869a81730d1c05b80b905f503ae01c80e280d70b9c0ca405780d6286402b406b80ae01ac52580dd0c3e01ac103805681bb1904329806b00ae11ac06e866303b619bc21b81330d3503763298221016e161c33781bd02ce10dc1a3832f0a5e1254261846709be05440cb406b80d6015a044ca2314dd01ae33e8641041a01ac0a58089020e19bc48884d3129a0aaa044c67d0c82083430f8217011219bc4fe8a6081a725a451b40898c3e01ac33e8641041a022433181ab02e2108c22a40898cfa034c537406b8cfa01ac083866f07f61a6a035c6530c3e012434d405780d6015c044825b04be1a940c9866e8113015c30f86930d5219041eb869b12b214bc27382a706661a82035c8ab08e2015e02b803594d2258c1c6846d0069015e02b864300d6195433f824f0d3901ae02b867f13be18840358953129a289426f893b103a01ec02583df085e10dc338822d03be13fc08280e303e606b2035c2190c86134c2f9405780ae01ac32383e7011218540bf839305f902261e1867480d7015c035864b0c76083410a83bf09a612bc4a6813707ce0d0451c895d0b4219ac3488a5f0c3101ae02b806b0c620f9c503406b80ae0f5c2c782f280af015c31b89df0c2a0d1c112867507ae15b433b4057856a277c02b8611081a186a02bc21900ae17cc53781f506e618cc0e08623035618d202bc2190296134c26a84d712a625344c58519144a137c5248a391276207400b83e107c610c421b863d07ae29140a180dd026a04e402b848709160adc24880eb01de0c3404482c700d6003401c862707d21892010c99304ee0082179c6470e1a1932175c70d03aa18b2172c66d038219da167c2a903210ad631d840d0d190aae1bd82b50f760aac33742b58d4a277c32842ab93be1912130c9b307b5097e0a481fb066e148c09e80e306c908ee0ae800b06d506b64d981ad00f1067e113819f0485086e1448996820f041c0fdc09907b50716208841508b5004617f815d07e60042083c22f02920034071836107b20d92069c10709a5000e001831f06261a3a05cc2e506510046200840f01c9000e001834d0172034a001ca8100060c7c1b8801107ae0f041b1418985121a02008c3130d45000e00180d31496035453e4003863e00440014117938a01e2001c2cf022e140c069850509ce253440e833106e2000c1c284830389000e4a6881d12760e5c4a984df144a005c227833b016e0cc40a582f303120414006806b0112123424784890006015c24184eb0aa21a8c130827a8007000c155832905620ad420e82eb04be0f4c15b411786760cc416783548023034c10d831f080e0044112833b06620d540fd8503020e045c1c9401186620044165863c802318dc112833b06aa07ec11d8503086e18cc00886348437292c069413b81fa06740ae813b0436271a1f4c22d13590e2e02d800c862b03f427e819c85b705b4150c2ff08e209e622d8289080105c608280e2820f25344a9844f096a041407e80e303e500464a68953045a1b6440e844f027610bc083801102e2029407240f783e622c407b81cd09b9086e21f83f4830310540ae40d784360a82069c2db01ae060413c864b01a6096c35d427981ae096c13c42a181f629da13cc0d70542060430c80b704460ce431d813704f21a541f3829d829a014c34642798c7611ac124824b08b2089c0da8a35084a19ac32e8167041e272a0c0c181053a0b6c06b838b05aa09e4287899b00960c5432283e90c990c564cd804b0a1e0ff419c83e50a4e11fc299845f062a1dc21fec3150f250fa610f89f084f3035c16d829d03020e2c13c86130c62) (q (ReplayFast.packedGroup 6 0x12c4329410b8eea042c3b2414d81ee27540a6419d87ce29aa0a6c0f7146600cc0a689e7033a06260ec80e90f8a0f5c1da88a50312228a0cec3190e39053607b8a33029a1d9411986fa829b0e444ae852f1316055441b82f3029903de04c867d0da2220407b80990da205b4061822d0541030e04c80c281ef0264368867d0f6203dc08587da81ef026412a867d0da211c407b80c310220f944a888d113a6012c4c1898100f60674097843f05a5030e061878084ab1b4433e87bd102d079e188835a81870e4440840998132030c41f418f856a1d520aac1e70d890136027804d0f2d053637d83910e31047e0f98894820305ec0bc80e9084e1c7204cc0c301321d42063c11f01d2040204cc20d02aa030c10c82590dc602643f581bf04ee05bc41d84d306f6063c3c84099845e143c0a48099018e20dc422825507b6012c1f289990f2204d40a64259818608340aa80d1129220da0fec77507221fba0f3c76507221f2a0aac23503ed04060f3817c818708d40fb80a9018604044fe81fd0ff6055437741fd846a07dc054810113fa030c0fe873d0d6e0556238843708b2055422285af125907f611a847107ae07dc08080c308b6116414489bd08b208d405489fd04e205542d7892d06220bc2080c0c3046a11c412c810103fa1bba12cc23508e2030c35b81fd8292038c4da410187ae08d423880c303ee075c22d8459084a0e341ee804103fa0dd41e78101032b1afc1f486c4820308bc27b4041841a0102061c23503ee034406181010d0e1fea080c23503ee03440618a3d042e17cc269834712a616b420687ee81870bac11a81f701a211c4061875f10921f5c127816d0f4208b413c40c3846a07dc06880c30eaa29244a18536818708d40fb8101068e11c410b80d10be6134c4a980c3009608b422d8459071a057c1ee4101842e03440ca820d0be6075c08084d304b21e5a13cc2ff04f10bce1eb811e85d708d40bb825685a708b418a4101868e02f415a8101109106a602487ca813b027427781a883ff07fc27642b5879a064a109c52109a625344f786e6823705dc0788356819b0bac0fb811b0286033415a814303ee046c17580cd01fd076e1068a7b0dd506b65388a3681ff03fc03b82030d8903fe16980770426083421b803911d6076a066c0ff0eb2060c0d6803700b612fc03484e905be1d54066874a81ff05dc4d7803903d605dc1b680f1030600dc02d806905be23c41ab87130e3900e60c1805b030200e407f841108b50bae0a181f7038a046a172c585047107160c1803700b6041403481c502b9046e0a1811b05ca0b9e3ba843700ee1e6c3b28427092e0c1c25c879d129a0a6c40e86be85cb050c15b80770ec90ade10c81770e5208343cd81e30306109c01e86fb027625b44bc411b8286046c15b82e3856a0b4c03b89af041a10dc53d83690fa6134c14d894d103a1b12169c0770f510ade08d82b705871cf40db816704160ddc25c81ac856f046c157c20b03960da4269894d13de0c9c3f741a589760692155c0490ea9069626a83688237050c08d82af055601dc0d286c4855f1adc0d2c07303490aae09b820b02ee085403981e30306069401e86ad01d20aac09f411b8286046c15782b580ee1cca157c143038f01dc0e342ab9316135409d41c781d61f2a08dc1770416046c0f18183007a1bdc0e3852109a62534469411b82ee078c0c1803d039604dc105836909aa262c09f80e901d61c62048c50701220cd408d429d81d2237a13fc2e7099a027213dc3e700bb017443842778432283207ac45701e909c638686e684bb012c035425788e226d20fbc1f70285080e07083da83ef11c40d041f58f02052c40841e5806e00320edc13b0e050756399876502961f2a0d9c481039605ba018c27b006106b63ac873d084e125a0d0c077136906563aa82510e51064e04f8239042a1afa0a1c1430046280c01180350285064609b82e283170d243694023804628640a1413b83aa08da075c137068e077a073c4451241033e0e088710a6e120429984b30a62131421b852103f207dc0678257033101ae15483e50321015e16983b30805008e0a1802300ae277c3218655026e19fc1068381045e1a741c783ef03820d04269836880af277c02b86750c76192c1068215026e0f9c035866b0682134c0e0816e80d7277c325850f045e1a440d3833f0235015e02b89df0c8e0f9c111863707ae19dc1668a4280af277c02b83d70c62088c1f3863d07f20aa416689ef13d214cc0258519034e24fc11783b30c6a18e421b82dd1372111449b405793be06b41798215070208bc10682f314a6262c26a851702de0ec41724041832a294a011c1db0082192c30c86750d2a085c31d868d149214dc240816f036a072c0ea81c10cba18ac33580e302da0f5402d802302760e82020c0570286010434e862100d60b744ec809680d70aa41a380b70cfe0864351806b13721a9a066c33305520b2412e406b866601aa020c14300ae010431b83d70cee0b341f28615068e064a020c1b303b607943188347043218f415482cd12fe0f94299847f0582010416e8067012e099c1d980e707a2116c066828704fa0b1427988788083086431e897f0a6e120416683e5055227a402581ad07a2116c02081d5034203ac311404187a211740c28219046e062c10583ad07660ed431980970c46) (ReplayFast.packedGroup 6 0x279c37c865b00620f943e587ef01d210dc01d805d139e14a4470405d876a24541eb8836807703a4355898911c20e6c34040318036003c019801d0a4a1be432d80310076273c289829d123a0f5c3e2403b876a245c4c0898301e625f44c48919086e1ea2018c3b507a200c420287a90f9628a428a40318d560a7428889888037003c0198453036a007429286f90452196c0548707086e00c429884c5003500c63dd881d0e3e1324356401b8e0e087c21b80750afa1c0c0cb819901f201ec00d83db0d5a03bc043813502b2056c4c0898312fa03cc01888e08067007403b8063003a003c01d81e1015a003c00e803b03c206d403180330df61dd41da8437010a017435f408589920fe40ce80e680bb1dd404287648067003c00e803b03c2018c09b803300ba09ec3d4405d801e018c00e803b03c204dc01983f9033a078c14e403381de0fe4019403b80c600740078525048608ac056805d0eca1bec01d80ae80bb04dc1f380ef00ba031c077c6ad0e061c1c05b83470b6d031e0e780af81d20ed407b40ad8e521bdc13d873c810b0d1c41884270f3501d638181670e0d018e00e8077001e0074028c1e9040100ee3b281bd0ee900ce0ce86f70df61c1c0428718803b003c01980510456252c12d825f01c601d41b68059137e00ac00e868905460bdc1218289024100ce0078033045201444ea852d08a6038c090805b07a20a240af82f707ba0d9c221803b076a246421b86cb0a7e0f943f7403b8d5a1c1c38b871d044a0d1c21b833308c614bc27382a70e3100ce0198051015e038c344803b07f206740564031827203b4018806310dd021609b8437124213ec063844480bb01743d4405180a200cc18c875880a3003c042822908a601441bd83db01de07bc0f1817506561edc17f813d139903be028825f001d014600780af010a114c114805103de06d401981e302ea0bfc07786c50f5208941a38081086e118c2988535098a126c0cd80c501f2012c0ae8321012e011c09ec39907e903be0078085045201440ba8209026a00cc107811501de0f9409e40ef841e0c8407782cd027b1fbc06186e681df0f5c10780ef0dce1b2c1a1845f099e14bc19283f681df0f5c10780b7127608941a3852f0a66037c23984cf1316139c28c816b0fde051c15382b308060aa407680ef066609941d783c90575045637187eb018702dc1a384ce80a302140f1805107ca1f2c0078a330e3220dc074898907ae237402bc28905ed01460f1800f1466014436287c50f9608941a383d70ab90146028871701d2030c4c4405187ae014407488df04362372028c3d7041e1ab42be8719016e24ec11282cd0a5e14cc167898b09ce14640258051009e0a9c1598057033e0ccc09a814708e603b41c1816905d9030e16289ab11bd0216007808504be030c007808504560df2063c04b1335030e0078085045628cc0ba82090a460d9409e40ad815a21b2042c033001e021435b86c50d7e1b8c107813707ae0f9c06186ad01d205044c585170aa9030e1eb820f14661b2c0dd8327094a294a042c0850ea21ca411081130ea902160428033033a24ec29785330a3212ec4c580c30eca1bec10781d1018d030e06187c50e060f5c2aa40c38976262c10781d1018e294c1eb8716810b00cc0078a330186067404240c38e661ca439e8871086e14c426283a8810b00cc0078a33010a24ec21b8531098a0ea40ea87c4810b1dd43f7814b0fd5003e0fb8099010a1ec40618263001d021604c81150fb6030c33e81bb02ce021404c8743041e1e04405874307ae20441a184a6822b030c04c850f001d030e04c80c3022a217c14487db13fa11c421b8459146a052208ac67d0fb61ec40dd847103da10dc22c8115029326f449640c3818608b416d8256818702643a1880b03ea1b42057c0c3015e098c07181490245030e05780c3029a13242928122829b07dc061c0af0186053412d8122829b02bc12f80c2810b0dec408881707ca0212061c0af04c202643c0847108c102be06180990e8602bc0c4865b02990626061873301321d0c05786b703121be422985250dee06d439e83b5068e06be41884270eb10626061814d829a1ada061c0af00ee030a091c445145a22a2061c0af0132030c36886c502461afc37c81d90d59048e36281890d5a0ed407481cf035e078436580fb02462594251418983d2226c51981bd0d95030e05780c303ee08a44f386f90a4a07f40c4870283fb083c0fe81d9876a076453341fd90561c1a0fbc0a903ed07664e788a2818702bc0ec80c30342062453a870282ab04f4291823e8187076405780c303d205541fc81fd037a067445742018086078c0948183005202d20ecc0af0a4a030a0d7c0e9039e0ed445640f791ee273c46a40af81ee1adc05780990e8619044ea8a3c815f19040a68a3d0ea202643a181af0dee0ed432087bd0eb61ccc0e883470eaa0f944ac82a9059a274c298853300f611f423f85190582100c13783d108ba1094057826a829b0aac39440f781ee187c085c3190dd103de07b81d902160534019822913ce090c296812105121a0434389f90e0d07660a681430d0e07f2085c14d01ee042c0ec8a1b045205d4104813503b2089405b820f04aa059c100425583b208ce18c87f283b308a433189e50cdd042e0a681d902160e441f389d301021fba0ecc6630cde))) (q (q (ReplayFast.packedGroup 6 0x52002c005001e1ae40088005000e005413180a90025004600a8007002202a44fe820d000a098c53d835a8023041c0074007800a003c00380170f02004422c845b01c610ac214805b014a02cc0844011800e005c3c080110fb61b4421b8347043a001400784630a6214d4262849b0036008c4fe80810332066c062816501f2038c025818102ba07c407a83f107e6039200dc0770009005e00380110fb61b4421b821d002a02041a38463102214d4029849b0189005600280770285004600386d1000a05b400780e3002a1e04116817100b6004200ac137068e077c4084007800a01dc00389fd004600cc4e1820d0472134c26a894d002a25342738953041a02dc34384df144a207449d80df0fd6005c03e843308621fcc3f7833305520afc027801e800f001c0118005001e006c22c845b085610a4052801d084600c40b880b302a100c635f80d10061006e002836d000e003c10c816d0046006c211803101a2038c0ed86bf00b60414051815d1476103c0904031800a086410681770472134c4a68031032a1b9c35f8205068605c44b8846307be10bc11d4031841a08e426a84e709a625344a98005016e0d1c06084df1276207406f807f00fa00c40b8845480630e5c3c8879b0f2e0134218833305520afc00fc3eb049a0ac200dc01b01a2038c0c086be8037083400d86e70d7e075c1a183d506be08e200dc1dd041a02dc0d583470f221e6c2cd879703ae0ccc154819312e2030426983ed07d601fc03e89530652137c174804d049a23c2003c0230432006c1a183ef12de001a00dc6e701a2006c232401d83ba040c1db81850255006e269894d13de006a003c20d03ae1482002c007001e0014399801d040e11ac125824913ce149435b84f1036a0844394873d0dee03ec1a38167086e065c262853111b50076002800701521d0c0668750802b1b2c21b81ac800b001c007800508d6092c4ad845b13ce149422c81b507a210941b7841f021a00543d487650e0610dc07d88ec802b00543ba86c30df50056107801d02ce0054080401d841e1c1c4bc801594a2294a002c007001e007400287b101fe0b8c3b24005800e007400a803b000e02a400e8031135e001401e4015800e003c00e89af015200e40f5811b003d001610f8167041e060c00a80a9026e030c06c849d008e0a6c21b8845029e118c25c852f02f20cbc06d80ed0009011e08a80cd0da100f600380a9001e00740188123053600f401c803b0b520abc368403d800e078c00e89af015207ac4c2801e80770b9c3c0401d801e041c00e40318fb603343f5401d83c6001c00781c5003a1b140e38764803b02a40078183007a007c0e28037041e007409b80e9039e04fc25484bd02fa109422c845d11aa105c29181a30239007e38580cd0e2d007615b8780800f003c00e8143003e001c39e82070d6e0204235845900f2107c036803a803f007c007801d000e050c235820713ce116422d841f049610941e889b3036a00c40c686c4807710dc4484031841e059c0bd84b9097e13042558a530d7e10dc1d4401f800e08cc0a1401d800e007432087330e7a00c400f837b0b2e1d6a00fc007003d00c600e8733000e1d0c1618728803f1cf439986410e861adc0688088803b0074130800703c6008c0f689fd003e00c43d4870314261d92018c031041e0d5c0248075034a040200fc00f000e27f400f803b008e1ea200fc00f000e078c0f6845906de007c1de86888077003c00389fd0076011c3ed403b841e003c00389fd0076011e0f68437008e117420f88fc808f07b40f18457082e0444226892880771dd42ad87ee803b0074003802300761ec406886c48077083c01987db0da2205421b84270b2a2072018ca8b0e15007600389fd03da226a003c00f0b0e00ec00e87430f62001c38580e90cfa0734018822d03f6078c0f986d100f226cc0b98999111626c40ab80bf110900ee00e87430f62001c38580e90cfa07340f1811e803b00c401d8641003a03440fd86b6803b00c401d800704321ccc1058641039207cc00e82e501421ada01dc00703e6108c01d803103f6078c02380d1004500ee1068031000e07ec0f1842303e608641728046806300c43a187b1000e1c2c33e81e303e62a2a018c007084600ec018802280931d941ab86fa8077001c0f98423001e078c083803b0e661ca435b820b031d00ee023820d032600ec26940478d5a0d5c362403b92a6137c01d835703521d9201dc6fb00a61c62019c0d10215001e0078007045a03f40fd81e300de01e40b9807105fe0ab4196834f087e10f416c83bb025a011c344401d8e6609143ad400793c6003c0838023003a00c4405881105521e041f786d100a6088c003806113d20b1c1648069008e2012018c00f020e034435f86b7041a084a00ec00f020e00743c086d10092204200ec01d0d7e1adc12786e6803b037400e83190f350076024801b8632210a007c00f00ee006a007c00f0fae1d7c04c8819003600743908a73039e00c43fd816700661e8401d86ef09920f6c2a788508077059c21b81cf041e207429784bb02f100ce0b38437041e04dc0e184c3131604fa018c00f01322064292801a803b0264007881900a2006e00786a90632213a007c00f003a00cc32d86f908a614940da801b0e661bdc39e83b50eaa0d0c0d7401b8036003c019801d0a4a) (ReplayFast.packedGroup 6 0xde01b8023006726e4019403d86ba00ca01bc02305c21f9c3ef840d0e6d00ce2228a0b115100c64ef8002805f0d1c20d401380260a54149828310f9004e0098297050e24d2016c2510ffd003e007882e803700b400d800f1079006e00d89b905ba013a016c01b101a06c441e83071071003e188802b0796003a015c0770049002610c80d28003000c1ff8029003200041f38009001a09d44ef83f9122e0f14021890f050e21b2014c003003200ac10a802d005e00a401880cf0fc60c243f04029800600a40048046806308540678668805f026c014402d8006277c1ff8127000608bc0d3804b0a1e00640168825067e0a643a2402d800608bc0d3804b00320d0c0c8850f13f61d1c3a483090c7100ae0088029005619cc04d880306122002015c0110052024c4018307100100a601480030696032402580cb045e084400c802b00d629241a18537103e12040fc823703821f72015c0cf0fbd00a6001834b0192012c065821100221ffc03587fc801b00240ff82ef0019007e0048182800327ec008801907660ed400087090e0a007610a80ce80030ecc02183ff13be049c1da80a907f202f4453886d0002121424f801e80330044005c00b13be006400e864f0efa1e6410c802b0ee208bc0d380290f2500ae10c81bf0f7614dc240816f0e49007600c89df0efa002c00c801d13be193a00ec9df0a1e1dc44ef81bf04321e4c00a872480330064183801d0016098c1a58079012a045a00ec00b13be194410c8727003a00543ca401d837e05fc3b940198032143c4ef83070efd00664ef834b0ed20064064804b0ef600f43bc40198032277c005864704c60c243bf40199366002e00589df00320a6c3c7401993be0074182856b0f05002e4fd89df00161dbc00887690e1e1c8a005c9df07fe0fe4005801905361e5200cc9df07fe0fe4005856b061e1e12005c21f0032002c12e845080330aa41a183e5059a087c00e8333015202f4524870f00d614cc025847f09da0b0400c802b04fe02ec42a801f09420152015c9df0e4d002e1f282cd043e00744ef802b00161dfa015c2a906860ccc04e827f0eee0b7442d401d93be1e4c4ef801d13f61dc410f830f0f3213b4014c04b00d61e3200ec56b13be1e1a00bca190005004612d8017137e01640c18010802f0384008c025074a0042007c01d001e1b1c00283a50f65001600b80a9001e1b1c00e89df13661d9c28487350f9a012c21d400380060012012c0030285008e00187e4803f000c06c401d80061f5a00dc003107d005e3328017001e1b1a00bc0030fae1f442b5829b0f7e0c143ea400f8fa2003c3ea80030fae26e43e882dd062e1efa007c225068e02dc00787c6802b25fc29b848102dd003e3a687cc8007000c00b400b84ba13b2001c00b00060c4c359833b00361cbc024800f08d6292c12384f10e4a1ce40dc86f2801f002c024801b0046007a005c0490036007429283130056011416f82bd001e005400581e901e20094014830b0e3500ae024801d06260c2c026801b00a614940f1895b149611ac22d8183006600b408c8419006e00a607482f506a6224a005c04500150076024801b003a008e022836d034200fc039800d004607840f480b1048205d41048155071600c4151802f073e0bda011c073001a0db40f18045016a00a401582a302520bdc02b836f08b900760118073001a00dc19c801d06a20f5c16a89390626014418d878680a30e2c0b0403386361c42007c04505be060c007827304da0ee41524025804a00ca027c839062e2082024c049150a00fc50a4049809e0cc4024801b00a200fc02e831300c20b44165882280c3085c06a833b05710176189805386361ee2028c049000600fc189831b0dad00fe0c18037011a01cc1b689ed001e00fc139829f0546019417c812506f1013e0c1836d003601241a88257001e0072024c30b00360d4412b836d00920136189831b105101260c1803705be0a7c01382bc807708644bf81b30a6d005618587ce80070a6c0018a8500e60034118801480070a6c1018313009a08d4001801b06a2095c083803b00920f2c3f8404d86161e62024c137041606dc0d28369092e1354212898b140a1172023c08b001900f610f806a80770c2c1914039903a2894227842f0639007e189801e80672634087839f054900c64c8815d02b2260c4c083a3025d008e189831b1059007e18d87468017002c05a401d86260c6c40d40038046007400180770ec2132401c401d8076000c01e80310992011c024803313de14cc25983ef044604dc00e809112f6007a024c30b0fa9011e11187cd0e5a00743e040038062000a01dc0310046011c01d403d807a00c402484c906160c4c3e74049807a00c4011804785361ebc18187ac807b081c01dc03100460c7c32c403180ee098c34f40238036008c018829b00730c2c3b14023804608d41a88471034200c600d800380060c7c18586608047006c0118031053627bc29b84810a6612cc1f782150066083409b83ab06d204ec0a980910dfa06d407c8043026100ce18587308063041c39683ab0f4d008e00d823500060c7c3308a270a6e041c240818706d218ca00fc7a501ae1c0200ec33907ce0f5c25b401b80ee005e001869e802b023c4df401390fe0a1443d40118152079a007c03705be094a003c2250225001600287590632)) (q (ReplayFast.packedGroup 5 0x1c00086cf068e089400b88090e820f5c2b64001802e001c404874107ae0ffc018800100220f9c0bf800b0a121edc036806907f2029c16e891d10da243c1348023120d002e00380170022088c404804b00d6203a003c017000e00ac009800b07ae1c3c3e483951081002e00b800700561d4c398820b03960b5a003c013002e002c3a980070d6a00440bf801d0e75001e5248537090214d424d800701a20134041872703a61cec02f87308017086411a820d07ae1c3c0eb816f09a613544a6898b008205140058795026a1b94068802f14b224ec44d87ed00960f7c0b14013906a005c3a780130076075c01587c2802f005c4268319004a005c426807303ca007c37681830eba211c075879f00b601a416e8038804f01cc0f2400d804e0a7c023800c809b0d142d640498066006c4324047871209b2021c2dd000500fe280837f00d100062b58000800b0a3c002403d851a001201cc317000900de14a800480670a1c002402d850a0012014c2830009008e1408004803709f40024019852e001200ac2930009004e10c80148017002c00140118032000a007c28b000900361528013000900261908005800a003404b80110006002411e8806801b003c00287ff001e00340028009100e000c3bb801b0316200a00dc005086a04cc11e86cc801b001400787fd001a000a007c003001e089c378400f8012000c4eb80328013000c00483ff000a11b40078037012d003e002800908da1ff41ff800f0eee00dc01686cc801f0024002846d0ffa00364ef86cd100200fc515400987fe291c014809707fe001446883e5024e279c3ff4005800a0864021800d0be6134c4a6840d001200ac0148a3900061a0c36a803910490036004802b000a010c395820b12e61d12004c00300120d240eb80050052010c1ac8067001a083420686d510ba0d1c05580c0801b0c643a34009800a00a4004803d0d5d0026021820d081a002441240058006286402180030036209c154800f0692003436e83c7004a20b419980b909a60a4403b8004801b003c0018043046a277c287812707f2008c006868b037e22bc13181ec801b003400140459372000a021c043012e000c1a580290da6003a021c3a7012d00e605e809713720b84033808d016a06d402184d312a6253449d8039024d010e05e8097013e29bc106872a807f0d2405e80970e7e2004199835905c21ffc40382a907ae02e427282a6807b02f404b87bd0e9100de014880680130cfc21a81d70011008e0118037012e00a411e87e6806f00f401b87d8807b004404b8023007e11bc170803c807f008c3f38029012e11b44f3876b0fba00a436482510fbd) (ReplayFast.packedGroup 3 0x1004a0014013800b00050006002804506220002001c2670006002400280270022001a001c005001e001400e8003007d0016002800d00860e1c1ce801300ce005a002c01300ce010c00240138086099a002c019120a001443540078026001a007c00f002a007a007c01b0052003c498401b9266006c49a401f805a00f449740038692000a00ec3590005006600c803d10c900060008002802f005c0248900802f01240028866802700dc014800f10e500461ce8020801b0b84001400b80d200340c1400980120092003c00710ea00cc497400790d2008c4854001802e0ffc01a8007101e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15780 : (runProg 6 (evenMask 217) (s15780,get4 s15780 0) p15780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s15780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5710 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u29 Z1483 29) u61 61),Z2843,(R Z4652 u106 106)⟩,⟨⟨Z518,(R (R (R Z7070 u24 24) u80 80) u88 88),Z518,Z518⟩,Z1822,Z3339,(R Z5012 u102 102)⟩,⟨⟨Z970,(R (R Z7643 u24 24) u88 88),Z970,Z970⟩,Z2241,Z3756,(R Z5343 u102 102)⟩,⟨(R u74 Z1343 74),(R u49 Z2528 49),Z4296,Z5537⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5757 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1567 29),(R u113 Z2928 113),Z4933⟩,⟨⟨Z557,(R (R (R Z7426 u24 24) u80 80) u88 88),Z557,Z557⟩,Z1867,Z3472,(R Z5037 u106 106)⟩,⟨⟨Z1005,(R (R Z7683 u24 24) u88 88),Z1005,Z1005⟩,(R u60 (R u44 Z2262 44) 60),Z3860,Z5408⟩,⟨Z1390,(R u113 Z2612 113),Z4406,Z5577⟩⟩,⟨⟨⟨Z177,(R (R Z5817 u103 103) u106 106),Z177,Z177⟩,Z1639,(R (R Z3046 u124 124) u127 127),(R Z4961 u86 86)⟩,⟨⟨Z747,(R Z7457 u80 80),Z747,Z747⟩,Z1998,Z3572,Z5231⟩,⟨(R Z1117 u24 24),(R u45 Z2395 45),Z4078,(R Z5458 u86 86)⟩,⟨(R u60 Z1420 60),(R Z2676 u124 124),(R Z4526 u106 106),(R (R Z5617 u102 102) u103 103)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6806 u24 24) u88 88),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1730,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4985⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7510 u24 24) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u72 Z2076 72),Z3639,(R (R Z5278 u102 102) u106 106)⟩,⟨(R Z1199 u88 88),(R u49 Z2505 49),(R Z4228 u106 106),Z5510⟩,⟨Z1445,(R u63 Z2789 63),Z4575,(R Z5665 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5719 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R Z2865 u24 24) u64 64),Z4675⟩,⟨⟨Z536,(R (R (R Z7117 u24 24) u64 64) u88 88),Z536,Z536⟩,Z1828,Z3385,Z5016⟩,⟨⟨Z981,(R (R (R Z7651 u24 24) u64 64) u88 88),Z981,Z981⟩,(R u44 Z2246 44),Z3763,Z5363⟩,⟨Z1360,(R u113 Z2551 113),(R Z4327 u86 86),Z5546⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5768 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1581 93),(R u126 Z2979 126),Z4941⟩,⟨⟨Z565,(R (R (R Z7432 u24 24) u80 80) u88 88),Z565,Z565⟩,(R u45 Z1873 45),Z3530,Z5047⟩,⟨⟨(R Z1036 u88 88),Z7721,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R u45 Z2312 45) u61 61),Z3875,(R Z5426 u86 86)⟩,⟨Z1407,(R u113 Z2616 113),Z4452,Z5593⟩⟩,⟨⟨⟨Z187,(R Z5828 u103 103),Z187,Z187⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z3051 u127 127),Z4969⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z7464 u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2031,Z3591,Z5248⟩,⟨(R (R Z1121 u6 6) u24 24),(R u109 Z2409 109),(R Z4096 u106 106),(R Z5467 u86 86)⟩,⟨Z1425,(R Z2705 u61 61),Z4536,(R Z5626 u103 103)⟩⟩,⟨⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z6821 u24 24) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,(R (R Z1761 u66 66) u102 102),(R u126 Z3304 126),Z4992⟩,⟨⟨Z894,(R (R Z7570 u24 24) u88 88),Z894,Z894⟩,(R u45 Z2089 45),Z3675,(R Z5293 u106 106)⟩,⟨(R u29 Z1260 29),(R u113 Z2509 113),Z4236,Z5521⟩,⟨Z1456,Z2797,(R (R Z4595 u102 102) u106 106),(R (R Z5672 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5727 u103 103),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1553,Z2869,(R Z4922 u86 86)⟩,⟨⟨Z544,(R (R Z7341 u24 24) u88 88),Z544,Z544⟩,Z1834,Z3427,(R Z5023 u102 102)⟩,⟨⟨Z988,(R (R (R Z7659 u24 24) u64 64) u88 88),Z988,Z988⟩,(R u60 (R u44 Z2252 44) 60),Z3803,(R Z5375 u106 106)⟩,⟨Z1370,(R u113 Z2555 113),Z4370,(R Z5554 u102 102)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5779,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u93 Z1593 93),(R u63 (R u60 Z3000 60) 63),(R Z4952 u86 86)⟩,⟨⟨(R u74 Z594 74),(R (R Z7443 u64 64) u80 80),(R u74 Z594 74),(R u74 Z594 74)⟩,(R Z1946 u6 6),Z3538,(R (R Z5213 u86 86) u102 102)⟩,⟨⟨(R Z1040 u88 88),Z7735,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u45 Z2331 45),Z3883,(R Z5437 u86 86)⟩,⟨Z1411,(R u60 Z2639 60),Z4494,Z5603⟩⟩,⟨⟨⟨Z318,Z5853,Z318,Z318⟩,(R u49 (R u1 Z1678 1) 49),(R u60 (R u44 Z3066 44) 60),Z4973⟩,⟨⟨Z783,(R (R Z7485 u64 64) u80 80),Z783,Z783⟩,Z2041,Z3613,Z5263⟩,⟨Z1167,Z2435,Z4105,(R (R Z5476 u86 86) u102 102)⟩,⟨(R u60 Z1429 60),Z2734,(R Z4560 u103 103),(R Z5634 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1770,(R (R Z3315 u124 124) u127 127),Z4998⟩,⟨⟨(R (R Z930 u66 66) u86 86),(R (R Z7633 u24 24) u88 88),(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,(R Z2161 u10 10),Z3688,(R Z5317 u86 86)⟩,⟨(R u93 Z1287 93),(R u113 Z2513 113),Z4258,(R Z5525 u106 106)⟩,⟨(R Z1464 u124 124),Z2817,(R Z4603 u102 102),(R Z5687 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5743,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u63 (R u29 Z1557 29) 63),Z2878,(R Z4928 u102 102)⟩,⟨⟨Z550,(R (R (R Z7411 u24 24) u80 80) u88 88),Z550,Z550⟩,Z1854,Z3464,(R Z5030 u103 103)⟩,⟨⟨Z993,(R (R Z7676 u24 24) u88 88),Z993,Z993⟩,(R u60 (R u44 Z2258 44) 60),Z3829,(R Z5392 u103 103)⟩,⟨Z1383,(R u113 Z2602 113),(R Z4391 u103 103),(R Z5566 u106 106)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5798 u102 102) u106 106),(R u72 Z173 72),(R u72 Z173 72)⟩,(R Z1629 u64 64),(R u60 Z3009 60),(R Z4956 u86 86)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z7451 u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R Z1950 u6 6),Z3563,Z5225⟩,⟨⟨(R u29 Z1050 29),(R Z7839 u64 64),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u63 (R u45 Z2385 45) 63),Z4054,(R (R Z5447 u86 86) u106 106)⟩,⟨Z1415,Z2666,(R Z4518 u102 102),(R Z5610 u106 106)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z6565 u64 64),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u113 (R u65 Z1704 65) 113),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4980⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z7504 u24 24) u88 88),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,(R Z2056 u8 8),Z3618,Z5271⟩,⟨(R Z1195 u88 88),(R (R (R Z2483 u80 80) u108 108) u110 110),Z4215,(R (R Z5489 u86 86) u106 106)⟩,⟨(R u60 Z1433 60),(R u126 Z2762 126),Z4567,Z5653⟩⟩,⟨⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),Z6844,(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,(R Z1817 u103 103),Z3325,(R Z5005 u106 106)⟩,⟨⟨Z936,(R (R Z7638 u24 24) u88 88),Z936,Z936⟩,(R Z2237 u108 108),Z3719,Z5330⟩,⟨(R Z1328 u10 10),(R u113 Z2517 113),(R Z4282 u103 103),(R Z5533 u102 102)⟩,⟨(R u29 Z1470 29),(R (R Z2837 u103 103) u127 127),(R Z4627 u103 103),Z5694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5711,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u93 Z1489 93),(R Z2861 u64 64),(R Z4655 u106 106)⟩,⟨⟨Z519,(R Z7072 u80 80),Z519,Z519⟩,(R u44 Z1823 44),Z3352,(R Z5013 u103 103)⟩,⟨⟨Z971,(R (R Z7644 u24 24) u88 88),Z971,Z971⟩,(R u44 Z2243 44),Z3758,Z5347⟩,⟨(R u74 Z1349 74),(R u49 Z2532 49),Z4298,(R Z5542 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5761 u103 103) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u63 (R u29 Z1568 29) 63),(R Z2942 u125 125),(R Z4937 u86 86)⟩,⟨⟨Z558,(R (R (R Z7428 u24 24) u80 80) u88 88),Z558,Z558⟩,(R Z1868 u108 108),Z3508,(R Z5038 u106 106)⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u45 Z2299 45),Z3861,(R Z5419 u86 86)⟩,⟨Z1391,(R u113 Z2613 113),Z4426,Z5587⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5818 u103 103) u106 106),(R u72 Z184 72),(R u72 Z184 72)⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z3047 u124 124) u127 127),(R Z4962 u86 86)⟩,⟨⟨Z748,(R Z7459 u80 80),Z748,Z748⟩,Z2001,Z3574,Z5237⟩,⟨(R (R Z1118 u6 6) u24 24),(R u63 (R u45 Z2396 45) 63),Z4083,(R Z5459 u86 86)⟩,⟨(R u60 Z1422 60),(R Z2678 u124 124),(R Z4527 u106 106),(R Z5619 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R (R Z6818 u24 24) u88 88),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,Z1735,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4986⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z2077 u102 102) u103 103),Z3641,(R Z5280 u102 102)⟩,⟨Z1200,(R u113 Z2506 113),Z4231,Z5515⟩,⟨Z1447,(R u63 Z2792 63),Z4576,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5720 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1501 29),(R (R Z2866 u24 24) u64 64),Z4676⟩,⟨⟨Z539,Z7309,Z539,Z539⟩,(R u44 Z1829 44),Z3386,Z5017⟩,⟨⟨Z983,(R (R Z7652 u24 24) u88 88),Z983,Z983⟩,(R u60 (R u44 Z2248 44) 60),Z3764,Z5368⟩,⟨Z1362,(R u113 Z2552 113),(R Z4331 u86 86),Z5547⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5769 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1582 93),(R u126 Z2990 126),(R Z4943 u102 102)⟩,⟨⟨(R u44 Z574 44),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R u44 Z574 44),(R u44 Z574 44)⟩,(R u45 Z1880 45),Z3531,Z5198⟩,⟨⟨(R Z1037 u88 88),Z7730,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2318 109),Z3880,(R Z5433 u86 86)⟩,⟨Z1408,(R u113 Z2617 113),(R Z4483 u103 103),Z5598⟩⟩,⟨⟨⟨Z300,(R Z5838 u106 106),Z300,Z300⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R u60 (R u44 Z3055 44) 60),(R Z4970 u102 102)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z7466 u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2032,Z3593,Z5253⟩,⟨Z1148,(R u109 Z2412 109),Z4102,(R Z5468 u86 86)⟩,⟨(R u60 Z1426 60),(R u113 Z2708 113),Z4538,(R Z5627 u103 103)⟩⟩,⟨⟨⟨Z406,(R (R Z6823 u24 24) u88 88),Z406,Z406⟩,(R (R Z1762 u66 66) u106 106),(R u126 Z3305 126),(R Z4993 u102 102)⟩,⟨⟨Z896,(R (R Z7572 u24 24) u88 88),Z896,Z896⟩,Z2107,Z3677,Z5298⟩,⟨(R u29 Z1261 29),(R u113 Z2510 113),Z4238,Z5522⟩,⟨(R Z1461 u124 124),(R u63 Z2801 63),(R (R Z4596 u102 102) u106 106),(R Z5675 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5732 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1554 29),Z2871,Z4923⟩,⟨⟨Z545,(R (R (R Z7399 u24 24) u80 80) u88 88),Z545,Z545⟩,(R u44 Z1835 44),Z3460,(R Z5024 u102 102)⟩,⟨⟨Z989,(R (R (R Z7666 u24 24) u64 64) u88 88),Z989,Z989⟩,(R u60 (R u44 Z2254 44) 60),Z3823,Z5377⟩,⟨Z1375,(R u113 Z2556 113),Z4378,(R (R Z5559 u103 103) u106 106)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z5789 u102 102) u103 103) u106 106),(R Z166 u8 8),(R Z166 u8 8)⟩,(R Z1604 u127 127),(R u63 (R u60 Z3004 60) 63),(R Z4953 u86 86)⟩,⟨⟨(R u74 Z605 74),(R Z7444 u80 80),(R u74 Z605 74),(R u74 Z605 74)⟩,(R Z1947 u6 6),Z3540,(R (R Z5215 u86 86) u106 106)⟩,⟨⟨(R Z1041 u88 88),Z7742,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u45 Z2334 45),Z3884,(R Z5438 u86 86)⟩,⟨Z1412,(R u60 Z2645 60),Z4514,Z5604⟩⟩,⟨⟨⟨Z320,(R (R (R Z6301 u24 24) u80 80) u88 88),Z320,Z320⟩,(R u49 (R u1 Z1679 1) 49),(R u60 (R u44 Z3072 44) 60),Z4974⟩,⟨⟨Z784,(R (R Z7489 u24 24) u88 88),Z784,Z784⟩,Z2042,Z3614,(R Z5268 u102 102)⟩,⟨(R Z1170 u24 24),(R u44 Z2453 44),Z4190,(R (R Z5482 u86 86) u103 103)⟩,⟨Z1430,Z2744,(R Z4562 u106 106),Z5638⟩⟩,⟨⟨⟨(R u78 (R u74 Z486 74) 78),Z6839,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,Z1800,Z3317,Z5002⟩,⟨⟨(R Z931 u86 86),(R (R Z7634 u24 24) u88 88),(R Z931 u86 86),(R Z931 u86 86)⟩,Z2189,Z3691,(R (R Z5320 u86 86) u106 106)⟩,⟨(R u93 Z1292 93),(R u113 Z2514 113),Z4266,Z5526⟩,⟨(R Z1465 u124 124),Z2820,(R Z4604 u102 102),(R Z5688 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z5754 u102 102) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1564 29),Z2883,(R Z4929 u103 103)⟩,⟨⟨Z551,(R (R (R Z7423 u24 24) u80 80) u88 88),Z551,Z551⟩,Z1860,Z3465,(R Z5031 u103 103)⟩,⟨⟨Z998,(R (R (R Z7677 u24 24) u64 64) u88 88),Z998,Z998⟩,(R u60 (R u44 Z2259 44) 60),Z3830,(R Z5397 u106 106)⟩,⟨Z1384,(R u113 Z2603 113),Z4401,(R Z5567 u106 106)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5802 u102 102),(R u72 Z174 72),(R u72 Z174 72)⟩,(R (R Z1630 u24 24) u64 64),(R u63 Z3018 63),(R (R Z4957 u86 86) u102 102)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z7452 u64 64) u80 80),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1983,Z3564,(R Z5226 u102 102)⟩,⟨⟨(R u93 Z1083 93),(R Z7845 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2386 45),Z4058,(R Z5448 u86 86)⟩,⟨Z1416,Z2667,(R Z4519 u102 102),Z5611⟩⟩,⟨⟨⟨(R u72 Z332 72),Z6613,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u113 (R u65 Z1705 65) 113),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4981⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7506 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2073,Z3619,Z5272⟩,⟨(R Z1196 u88 88),(R (R (R Z2484 u80 80) u108 108) u110 110),Z4216,(R Z5494 u86 86)⟩,⟨Z1440,(R u126 Z2771 126),Z4568,Z5658⟩⟩,⟨⟨⟨Z512,Z6848,Z512,Z512⟩,Z1818,Z3327,Z5006⟩,⟨⟨Z941,(R (R Z7639 u24 24) u88 88),Z941,Z941⟩,(R Z2238 u108 108),Z3733,Z5335⟩,⟨(R Z1330 u10 10),(R u113 Z2518 113),Z4290,(R Z5534 u103 103)⟩,⟨(R u29 Z1473 29),(R (R Z2838 u103 103) u127 127),(R Z4628 u103 103),Z5698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5712,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1490 93),(R (R Z2862 u24 24) u64 64),(R Z4656 u106 106)⟩,⟨⟨Z522,Z7084,Z522,Z522⟩,(R u44 Z1826 44),Z3353,(R Z5014 u106 106)⟩,⟨⟨Z979,(R (R Z7646 u24 24) u88 88),Z979,Z979⟩,(R u44 Z2244 44),Z3759,Z5353⟩,⟨(R u74 Z1353 74),(R u113 Z2549 113),(R Z4314 u86 86),(R Z5543 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5762 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u63 (R u29 Z1569 29) 63),Z2946,Z4939⟩,⟨⟨Z559,(R (R (R Z7429 u24 24) u80 80) u88 88),Z559,Z559⟩,(R Z1869 u108 108),Z3527,Z5042⟩,⟨⟨Z1024,(R (R (R Z7686 u24 24) u64 64) u88 88),Z1024,Z1024⟩,(R u45 Z2301 45),Z3866,(R (R Z5424 u86 86) u106 106)⟩,⟨Z1392,(R u113 Z2614 113),Z4431,(R Z5589 u102 102)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5823 u103 103),(R u72 Z185 72),(R u72 Z185 72)⟩,(R (R Z1654 u88 88) u94 94),(R (R Z3048 u124 124) u127 127),Z4967⟩,⟨⟨Z750,(R (R Z7460 u64 64) u80 80),Z750,Z750⟩,Z2003,Z3575,Z5242⟩,⟨(R (R Z1119 u6 6) u24 24),(R u45 Z2397 45),(R Z4087 u102 102),(R (R Z5465 u86 86) u103 103)⟩,⟨(R u60 Z1423 60),(R Z2679 u124 124),(R Z4528 u106 106),(R Z5620 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R (R Z6819 u24 24) u88 88),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,Z1736,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4987⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7567 u24 24) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2083,Z3671,(R Z5286 u103 103)⟩,⟨Z1254,(R u113 Z2507 113),Z4234,Z5516⟩,⟨Z1450,(R u63 Z2795 63),(R (R Z4591 u102 102) u103 103),Z5667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5721 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1502 29),Z2867,Z4679⟩,⟨⟨Z542,(R (R Z7320 u24 24) u88 88),Z542,Z542⟩,(R u44 Z1832 44),Z3424,(R (R Z5021 u102 102) u103 103)⟩,⟨⟨Z984,(R (R Z7654 u24 24) u88 88),Z984,Z984⟩,(R u44 Z2249 44),Z3767,(R Z5373 u102 102)⟩,⟨Z1368,(R u113 Z2553 113),(R (R Z4339 u86 86) u103 103),(R (R Z5552 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5770 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1590 93),(R (R Z2996 u106 106) u124 124),(R Z4944 u103 103)⟩,⟨⟨(R u44 Z583 44),(R Z7438 u80 80),(R u44 Z583 44),(R u44 Z583 44)⟩,(R (R (R Z1920 u69 69) u102 102) u103 103),Z3534,Z5203⟩,⟨⟨(R Z1038 u88 88),(R Z7732 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3881,(R (R Z5435 u86 86) u103 103)⟩,⟨Z1409,Z2628,(R Z4486 u106 106),(R Z5601 u106 106)⟩⟩,⟨⟨⟨Z314,(R Z5839 u106 106),Z314,Z314⟩,(R u49 (R u1 Z1669 1) 49),(R u60 (R u44 Z3060 44) 60),(R Z4971 u103 103)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7467 u64 64) u80 80),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2033,Z3595,Z5258⟩,⟨Z1160,(R u109 Z2421 109),Z4103,(R Z5469 u86 86)⟩,⟨Z1427,(R u113 Z2713 113),Z4539,(R Z5628 u103 103)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6825 u24 24) u88 88),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R (R Z1763 u66 66) u102 102) u106 106),(R u126 Z3306 126),(R Z4994 u103 103)⟩,⟨⟨Z900,(R (R Z7576 u24 24) u88 88),Z900,Z900⟩,(R u109 Z2121 109),Z3679,Z5299⟩,⟨(R u93 Z1281 93),(R u113 Z2511 113),Z4240,(R Z5523 u102 102)⟩,⟨(R Z1462 u124 124),(R u63 Z2804 63),(R Z4599 u102 102),(R Z5681 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5733 u106 106),Z88,Z88⟩,(R u29 Z1555 29),Z2874,Z4926⟩,⟨⟨Z547,(R Z7400 u80 80),Z547,Z547⟩,(R u44 Z1836 44),Z3462,(R Z5025 u102 102)⟩,⟨⟨Z991,(R (R Z7673 u24 24) u88 88),Z991,Z991⟩,(R u44 Z2255 44),Z3826,Z5378⟩,⟨Z1380,(R u113 Z2557 113),(R Z4386 u102 102),(R Z5560 u103 103)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5790 u102 102) u103 103),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1606,(R u63 (R u60 Z3005 60) 63),(R Z4954 u86 86)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7445 u80 80),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R Z1948 u6 6),Z3542,(R Z5216 u86 86)⟩,⟨⟨Z1042,Z7770,Z1042,Z1042⟩,Z2382,Z3885,(R Z5439 u86 86)⟩,⟨Z1413,(R u60 Z2646 60),Z4515,(R Z5608 u102 102)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z6333 u80 80),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u113 (R u65 Z1695 65) 113),(R (R u60 Z3074 60) u64 64),Z4975⟩,⟨⟨Z787,(R (R Z7501 u24 24) u88 88),Z787,Z787⟩,Z2044,Z3615,(R Z5269 u103 103)⟩,⟨(R Z1172 u24 24),(R Z2459 u64 64),Z4198,(R (R Z5483 u86 86) u103 103)⟩,⟨(R u60 Z1431 60),Z2746,(R Z4563 u106 106),Z5639⟩⟩,⟨⟨⟨(R u78 (R u74 Z491 74) 78),Z6840,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,(R Z1813 u103 103),Z3319,(R Z5003 u102 102)⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (R Z7635 u24 24) u88 88),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,(R u44 Z2198 44),Z3699,(R Z5321 u86 86)⟩,⟨Z1304,(R u113 Z2515 113),Z4270,Z5527⟩,⟨(R u29 Z1468 29),(R (R Z2834 u103 103) u127 127),(R Z4607 u102 102),(R Z5689 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z5755 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1565 29),(R u49 Z2907 49),(R Z4930 u106 106)⟩,⟨⟨Z555,(R (R (R Z7424 u24 24) u80 80) u88 88),Z555,Z555⟩,(R Z1865 u108 108),Z3469,(R Z5032 u103 103)⟩,⟨⟨Z999,(R (R Z7678 u24 24) u88 88),Z999,Z999⟩,(R u44 Z2260 44),Z3831,(R Z5398 u106 106)⟩,⟨Z1385,(R u113 Z2604 113),Z4402,Z5572⟩⟩,⟨⟨⟨Z175,(R Z5803 u102 102),Z175,Z175⟩,(R (R Z1631 u24 24) u64 64),Z3041,(R (R Z4958 u86 86) u103 103)⟩,⟨⟨Z724,(R Z7453 u80 80),Z724,Z724⟩,Z1984,Z3566,(R Z5228 u106 106)⟩,⟨(R (R Z1091 u69 69) u86 86),(R u45 Z2393 45),Z4066,(R Z5449 u86 86)⟩,⟨(R u60 Z1417 60),Z2673,(R Z4522 u103 103),Z5612⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1723,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z4982 u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7507 u24 24) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u72 Z2074 72),Z3620,Z5273⟩,⟨(R Z1197 u88 88),(R (R Z2485 u80 80) u110 110),(R Z4224 u103 103),(R Z5495 u86 86)⟩,⟨Z1441,(R (R Z2783 u86 86) u102 102),Z4570,(R Z5663 u102 102)⟩⟩,⟨⟨⟨Z513,Z6850,Z513,Z513⟩,(R u44 Z1820 44),Z3333,Z5007⟩,⟨⟨Z967,(R (R Z7641 u24 24) u88 88),Z967,Z967⟩,(R Z2239 u108 108),Z3735,Z5340⟩,⟨(R Z1333 u10 10),(R u113 Z2519 113),Z4293,(R Z5535 u106 106)⟩,⟨(R u29 Z1474 29),(R (R Z2839 u103 103) u127 127),(R Z4631 u103 103),(R Z5708 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5713,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1493 93),(R (R Z2864 u24 24) u64 64),(R Z4659 u106 106)⟩,⟨⟨Z524,(R (R Z7116 u24 24) u88 88),Z524,Z524⟩,(R u44 Z1827 44),Z3384,Z5015⟩,⟨⟨Z980,(R (R Z7648 u24 24) u88 88),Z980,Z980⟩,(R u60 (R u44 Z2245 44) 60),Z3762,Z5358⟩,⟨(R Z1355 u94 94),(R u113 Z2550 113),(R Z4318 u86 86),(R Z5544 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5764 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1580 93),(R u60 Z2962 60),Z4940⟩,⟨⟨Z562,(R (R (R Z7430 u24 24) u80 80) u88 88),Z562,Z562⟩,(R Z1870 u108 108),Z3528,Z5043⟩,⟨⟨Z1031,(R (R (R Z7687 u24 24) u64 64) u88 88),Z1031,Z1031⟩,(R u45 Z2305 45),Z3868,(R Z5425 u86 86)⟩,⟨Z1393,(R u113 Z2615 113),Z4451,(R Z5590 u103 103)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5824 u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,(R (R Z1655 u80 80) u94 94),(R (R Z3050 u124 124) u127 127),Z4968⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z7462 u80 80),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z2030,Z3589,Z5243⟩,⟨(R Z1120 u6 6),(R u63 (R u45 Z2398 45) 63),(R Z4095 u106 106),(R (R Z5466 u86 86) u106 106)⟩,⟨Z1424,(R Z2680 u124 124),Z4534,(R Z5621 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R (R Z6820 u24 24) u88 88),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,(R (R (R Z1760 u66 66) u102 102) u106 106),(R u63 (R Z3237 u61 61) 63),Z4991⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7569 u24 24) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2084 45),Z3672,(R Z5287 u103 103)⟩,⟨(R u29 Z1255 29),(R u113 Z2508 113),Z4235,Z5517⟩,⟨Z1451,(R u63 Z2796 63),(R (R Z4592 u102 102) u103 103),Z5668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5726 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1505 29),Z2868,Z4696⟩,⟨⟨Z543,(R (R Z7332 u24 24) u88 88),Z543,Z543⟩,(R u44 Z1833 44),Z3425,(R (R Z5022 u102 102) u106 106)⟩,⟨⟨Z986,(R (R Z7656 u24 24) u88 88),Z986,Z986⟩,(R u60 (R u44 Z2250 44) 60),Z3773,(R Z5374 u103 103)⟩,⟨Z1369,(R u113 Z2554 113),(R Z4352 u86 86),(R Z5553 u102 102)⟩⟩,⟨⟨⟨Z139,Z5775,Z139,Z139⟩,(R u93 Z1591 93),Z2999,Z4947⟩,⟨⟨(R u74 Z593 74),(R Z7440 u80 80),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1936,Z3536,(R Z5212 u86 86)⟩,⟨⟨Z1039,Z7733,Z1039,Z1039⟩,(R u45 Z2330 45),Z3882,(R (R Z5436 u86 86) u106 106)⟩,⟨Z1410,(R u60 Z2633 60),Z4490,Z5602⟩⟩,⟨⟨⟨Z315,(R Z5843 u106 106),Z315,Z315⟩,(R u49 (R u1 Z1675 1) 49),(R u60 (R u44 Z3062 44) 60),(R Z4972 u106 106)⟩,⟨⟨(R Z776 u77 77),(R Z7479 u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,Z2038,Z3596,Z5262⟩,⟨Z1161,(R (R Z2433 u103 103) u127 127),Z4104,(R (R Z5475 u86 86) u102 102)⟩,⟨(R u60 Z1428 60),(R u113 Z2714 113),(R Z4555 u102 102),(R Z5632 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z6827 u24 24) u88 88),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1765,Z3310,Z4997⟩,⟨⟨Z901,(R (R (R Z7577 u24 24) u64 64) u88 88),Z901,Z901⟩,(R u109 Z2122 109),Z3684,Z5303⟩,⟨(R u93 Z1286 93),(R u113 Z2512 113),(R Z4254 u86 86),(R Z5524 u103 103)⟩,⟨(R Z1463 u124 124),(R u63 Z2807 63),(R Z4602 u102 102),(R Z5682 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5738,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1556 29),Z2877,Z4927⟩,⟨⟨Z548,(R Z7407 u80 80),Z548,Z548⟩,(R u44 Z1838 44),Z3463,(R (R Z5029 u103 103) u106 106)⟩,⟨⟨Z992,(R (R Z7674 u24 24) u88 88),Z992,Z992⟩,(R u60 (R u44 Z2256 44) 60),Z3827,(R Z5385 u102 102)⟩,⟨Z1382,(R u49 Z2586 49),(R Z4390 u103 103),(R Z5561 u103 103)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5791 u102 102) u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,(R (R Z1628 u24 24) u64 64),(R u63 (R u60 Z3006 60) 63),(R Z4955 u86 86)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7449 u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z1949 u6 6),Z3543,(R Z5217 u86 86)⟩,⟨⟨(R u29 Z1044 29),Z7813,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2384 45),Z3886,(R Z5444 u86 86)⟩,⟨Z1414,Z2661,Z4516,(R Z5609 u103 103)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6485 u24 24) u88 88),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u113 (R u65 Z1701 65) 113),(R u126 Z3195 126),Z4979⟩,⟨⟨Z796,(R (R Z7503 u24 24) u88 88),Z796,Z796⟩,(R Z2053 u8 8),Z3617,(R Z5270 u106 106)⟩,⟨Z1186,Z2469,Z4210,(R (R Z5488 u86 86) u106 106)⟩,⟨(R u60 Z1432 60),Z2750,(R Z4564 u106 106),Z5643⟩⟩,⟨⟨⟨(R u78 (R u74 Z497 74) 78),Z6842,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,(R Z1814 u103 103),Z3320,(R Z5004 u103 103)⟩,⟨⟨(R (R Z934 u66 66) u86 86),(R (R Z7637 u24 24) u88 88),(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,Z2215,Z3707,(R Z5322 u86 86)⟩,⟨Z1307,(R u113 Z2516 113),(R Z4278 u102 102),Z5532⟩,⟨(R u29 Z1469 29),(R Z2835 u127 127),(R (R Z4623 u103 103) u106 106),Z5693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z5756 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2921 113),Z4932⟩,⟨⟨Z556,(R (R (R Z7425 u24 24) u80 80) u88 88),Z556,Z556⟩,(R Z1866 u108 108),Z3471,(R Z5036 u106 106)⟩,⟨⟨Z1004,(R (R Z7680 u24 24) u88 88),Z1004,Z1004⟩,(R u60 (R u44 Z2261 44) 60),Z3854,Z5403⟩,⟨Z1388,(R u113 Z2605 113),Z4403,Z5573⟩⟩,⟨⟨⟨Z176,(R Z5807 u102 102),Z176,Z176⟩,(R (R Z1632 u24 24) u64 64),Z3045,(R (R Z4959 u86 86) u106 106)⟩,⟨⟨Z729,(R Z7455 u80 80),Z729,Z729⟩,Z1987,Z3568,Z5230⟩,⟨(R (R Z1116 u6 6) u24 24),(R u63 (R u45 Z2394 45) 63),Z4074,(R Z5454 u86 86)⟩,⟨Z1419,(R Z2675 u124 124),(R Z4523 u103 103),Z5613⟩⟩,⟨⟨⟨Z343,(R (R Z6794 u24 24) u88 88),Z343,Z343⟩,Z1729,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4983 u103 103)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7508 u24 24) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u72 Z2075 72),Z3635,(R (R Z5277 u102 102) u103 103)⟩,⟨(R Z1198 u88 88),(R (R (R Z2487 u80 80) u108 108) u110 110),(R Z4227 u106 106),(R Z5499 u86 86)⟩,⟨Z1444,Z2787,Z4572,(R Z5664 u103 103)⟩⟩,⟨⟨⟨Z517,Z6857,Z517,Z517⟩,Z1821,Z3335,Z5008⟩,⟨⟨Z968,(R (R (R Z7642 u24 24) u64 64) u88 88),Z968,Z968⟩,(R Z2240 u108 108),Z3739,Z5341⟩,⟨(R u74 Z1336 74),(R u113 Z2521 113),Z4294,Z5536⟩,⟨(R u29 Z1477 29),Z2840,(R Z4651 u106 106),(R Z5709 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15780 ok15780)
