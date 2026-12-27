import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s17889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130534358420930582) (lf 57349) (lf 57349)) (node (lf 7046733833) (lf 8560181053094384680996) (lf 7046733833) (lf 7046733833)) (lf 1549291054346977352) (lf 3227943)) (node (node (lf 4899086345) (lf 1130517868967493702) (lf 4899086345) (lf 4899086345)) (lf 101717107957927) (lf 1876131) (lf 10939924496)) (node (node (lf 114908697059465) (lf 7969930263337716285448) (lf 114908697059465) (lf 114908697059465)) (lf 12027736542807803314182) (lf 7584194605) (lf 85772107743256)) (node (node (lf 10330573011789929414664) (lf 101166076067876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16040730823) (lf 16577798329) (lf 12886376500))) (node (node (node (lf 1597579) (lf 14496784472) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 8560172056890246201400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1827027) (lf 3211601)) (node (node (lf 5033287691) (lf 1130534363923857512) (lf 5033287691) (lf 5033287691)) (lf 106115288719513) (lf 7852630117) (lf 13087506460)) (node (node (lf 10182728842672787832836) (lf 114358605185036) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 44535120453641) (lf 62129856946281) (lf 117657945423896)) (node (node (lf 1302683) (lf 17181229094) (lf 1302683) (lf 1302683)) (lf 1712329) (lf 1153056760108089528) (lf 123158724870216))) (node (node (node (lf 10000343173) (lf 1130511269750145062) (lf 10000343173) (lf 10000343173)) (node (lf 16174817453) (lf 1153040265016705092) (lf 16174817453) (lf 16174817453)) (lf 1843423) (lf 3211625)) (node (node (lf 10537279629) (lf 101164197019656) (lf 10537279629) (lf 10537279629)) (lf 1126003272882405530) (lf 7449944167) (lf 1597622)) (node (node (lf 10256777027746147745798) (lf 6125057700878335901710) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 110514274869385) (lf 16175177961) (lf 963864888861179948)) (node (node (lf 303139) (lf 135253218738246) (lf 303139) (lf 303139)) (lf 132506252353681) (lf 3285391) (lf 1130533257969762312))) (node (node (node (lf 4764917767) (lf 1130534360702631992) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 1153051261475323992) (lf 64325255864357) (lf 64325255864357)) (lf 141302345474257) (lf 3252619)) (node (node (lf 11745239183) (lf 7969741112153366380552) (lf 11745239183) (lf 11745239183)) (lf 1630403) (lf 16577781927) (lf 7895891089861657165840)) (node (node (lf 7895918115861830975622) (lf 135249863294996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8560226109437932765320) (lf 16443547829) (lf 109962706092076)) (node (node (lf 1324114368157466630) (lf 17181818990) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 135804250415303) (lf 3244303) (lf 1130494775867523092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11007123492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1153051257985663012) (lf 15772000427) (lf 15772000427)) (lf 14564384969) (lf 3178821)) (node (node (lf 84122371432581) (lf 1130531063107223622) (lf 84122371432581) (lf 84122371432581)) (lf 100617327796375) (lf 1892515) (lf 774708756306296856)) (node (node (lf 14026940553) (lf 1153040260990173192) (lf 14026940553) (lf 14026940553)) (lf 15503794375) (lf 132507057823917) (lf 864785696656031768)) (node (node (lf 119307280507017) (lf 118758262374436) (lf 119307280507017) (lf 119307280507017)) (lf 14966907023) (lf 17248985273) (lf 109964049170504))) (node (node (node (lf 1089541) (lf 16846258284) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 1153035866164822072) (lf 16040452263) (lf 16040452263)) (lf 1728667) (lf 3293529)) (node (node (lf 765696608578928779) (lf 1130534364192292972) (lf 765696608578928779) (lf 765696608578928779)) (lf 12953526453) (lf 6778560549) (lf 109961766567971)) (node (node (lf 86321931657349) (lf 7231862344203410636812) (lf 86321931657349) (lf 86321931657349)) (lf 48933703852101) (lf 1657386792662171728) (lf 10604478492)) (node (node (lf 156136825397268) (lf 129754720993336) (lf 156136825397268) (lf 156136825397268)) (lf 16174948553) (lf 25502318684) (lf 1130484879457419272))) (node (node (node (lf 11074117765) (lf 972868789379727398) (lf 11074117765) (lf 11074117765)) (node (lf 131954281660588) (lf 7969930297422576746566) (lf 131954281660588) (lf 131954281660588)) (lf 1826975) (lf 3162479)) (node (node (lf 11611119757) (lf 118756383326216) (lf 11611119757) (lf 11611119757)) (lf 12685058221) (lf 7449927751) (lf 131954281570416)) (node (node (lf 87421443301511) (lf 7969732108252646506510) (lf 87421443301511) (lf 87421443301511)) (lf 128106595147913) (lf 17248952553) (lf 109963377885256)) (node (node (lf 1400995) (lf 135253889826896) (lf 1400995) (lf 1400995)) (lf 1089988771729391762) (lf 3416479) (lf 140754333794312))) (node (node (node (lf 11208302727) (lf 891820488761327684) (lf 11208302727) (lf 11208302727)) (lf 99517816152213) (lf 1153045214564942040) (lf 3449251)) (node (node (lf 11745222791) (lf 7674674271766769500168) (lf 11745222791) (lf 11745222791)) (lf 1459205866317692932) (lf 7584161865) (lf 7379472327789397770256)) (node (node (lf 7896026205551422750854) (lf 108861718052886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 14832771269) (lf 16577880279) (lf 100067639148596)) (node (node (lf 1035927981531652258) (lf 6789149506826970382372) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 135804653068439) (lf 3162391) (lf 1130531059751780372)))) (node (node (node (node (lf 1335429) (lf 12349300792) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1153029267886997542) (lf 1417261) (lf 1417261)) (lf 14564270233) (lf 3293509)) (node (node (lf 684626317392527492) (lf 1130531063778312272) (lf 684626317392527492) (lf 684626317392527492)) (lf 1107986675685277846) (lf 1990851) (lf 10939990040)) (node (node (lf 10134659219) (lf 78074720927756) (lf 10134659219) (lf 10134659219)) (lf 8486466154191170060422) (lf 1648379043718709350) (lf 11678187544)) (node (node (lf 119309428007061) (lf 134151425392676) (lf 119309428007061) (lf 119309428007061)) (lf 130855843971214) (lf 17248887001) (lf 14362787926))) (node (node (node (lf 4630585349) (lf 16510050422) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 7674737355146901635140) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 761885) (lf 3408225)) (node (node (lf 9887652990688889487364) (lf 140754334629998) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1548467) (lf 15638241445) (lf 131954482856048)) (node (node (lf 6641530511650192507012) (lf 1153029266142167052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 48933166948361) (lf 16175194349) (lf 100067236347932)) (node (node (lf 990878240020267148) (lf 114362363281476) (lf 990878240020267148) (lf 990878240020267148)) (lf 16174948497) (lf 17248952513) (lf 1130493675550572552))) (node (node (node (lf 13221798021) (lf 1130538757541249062) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 1153040265150922822) (lf 12282405043) (lf 12282405043)) (lf 1585320401457348688) (lf 3457393)) (node (node (lf 1215980696489771014) (lf 135249057988616) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 12953559225) (lf 16040927463) (lf 1080973874818842696)) (node (node (lf 118209782161559) (lf 1153011674090078222) (lf 118209782161559) (lf 118209782161559)) (lf 119310502109321) (lf 16577896691) (lf 963880282023968840)) (node (node (lf 99517413499013) (lf 135254426697816) (lf 99517413499013) (lf 99517413499013)) (lf 48934106488855) (lf 3211529) (lf 140754333827084))) (node (node (node (lf 13355835527) (lf 1130522266879852612) (lf 13355835527) (lf 13355835527)) (lf 103915996881045) (lf 843877) (lf 3416479)) (node (node (lf 9346855575561) (lf 7674728314962298044424) (lf 9346855575561) (lf 9346855575561)) (lf 15369576645) (lf 16175145189) (lf 98965710602256)) (node (node (lf 48929945346069) (lf 135249997512726) (lf 48929945346069) (lf 48929945346069)) (lf 15906513037) (lf 16577650871) (lf 13423198280)) (node (node (lf 3825524773) (lf 1153012775078117412) (lf 3825524773) (lf 3825524773)) (lf 9076798002144061571222) (lf 3375389) (lf 140754333892628)))) (node (node (node (node (lf 1335431) (lf 13288824902) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 1153049059096592422) (lf 11611185293) (lf 11611185293)) (lf 1827037) (lf 3260743)) (node (node (lf 900803498022609030) (lf 1130534362850115672) (lf 900803498022609030) (lf 900803498022609030)) (lf 3825639449) (lf 7315726437) (lf 107214061928476)) (node (node (lf 14161207443) (lf 91268860657676) (lf 14161207443) (lf 14161207443)) (lf 57729259987013) (lf 16040943791) (lf 12215058456)) (node (node (lf 7969822186296669536392) (lf 114360350015526) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 62128917192777) (lf 1153056760913527000) (lf 14362869846))) (node (node (node (lf 2483200005) (lf 891802896575283236) (lf 2483200005) (lf 2483200005)) (node (lf 12953444497) (lf 7969930296323065118788) (lf 12953444497) (lf 12953444497)) (lf 1826911) (lf 3514795)) (node (node (lf 10537246859) (lf 81372987424776) (lf 10537246859) (lf 10537246859)) (lf 1466539) (lf 16443547813) (lf 1425571)) (node (node (lf 810733704834072708) (lf 114358739402766) (lf 810733704834072708) (lf 810733704834072708)) (lf 57729796874249) (lf 17248952559) (lf 109961632350236)) (node (node (lf 87421510402190) (lf 17181474884) (lf 87421510402190) (lf 87421510402190)) (lf 15101206673) (lf 3187075) (lf 1130512367248523272))) (node (node (node (lf 1543626759) (lf 1130517868027969592) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 8560262142076933308496) (lf 16308953267) (lf 16308953267)) (lf 141302345490649) (lf 3309941)) (node (node (lf 96216999387275) (lf 7969732104954111623176) (lf 96216999387275) (lf 96216999387275)) (lf 1597507) (lf 16577847527) (lf 711652313672122384)) (node (node (lf 100615985488007) (lf 90169885884436) (lf 100615985488007) (lf 100615985488007)) (lf 128107132035209) (lf 2007157) (lf 11678351404)) (node (node (lf 1026919682631049378) (lf 17181769832) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 135804250415315) (lf 3244301) (lf 10403086356))) (node (node (node (lf 7305658333200028598407) (lf 1130534361507938372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9002857885867424759956) (lf 1892581) (lf 734170311808974864)) (node (node (lf 1225023080250851340) (lf 7674737322161552801800) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1026930679425286276) (lf 7449976939) (lf 7896107262643771342864)) (node (node (lf 31337759285257) (lf 1153011674626949142) (lf 31337759285257) (lf 31337759285257)) (lf 120960239304844) (lf 17249001705) (lf 16107552880)) (node (node (lf 7046897703) (lf 7969876235535350530084) (lf 7046897703) (lf 7046897703)) (lf 1777753) (lf 3178789) (lf 1130511268676403222))))) (node (node (node (node (node (lf 155655) (lf 1130537656955863062) (lf 155655) (lf 155655)) (node (lf 7046897673) (lf 1153030367264423972) (lf 7046897673) (lf 7046897673)) (lf 1549287205854838808) (lf 3326247)) (node (node (lf 4899151881) (lf 972886381565771846) (lf 4899151881) (lf 4899151881)) (lf 101717107859607) (lf 1925351) (lf 13087408144)) (node (node (lf 14026940559) (lf 8560226073697495678984) (lf 14026940559) (lf 14026940559)) (lf 98531217821732469624815622) (lf 13429734148749317144620) (lf 774706007527227416)) (node (node (lf 10330573028832560971784) (lf 107763145932836) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 14027382927) (lf 16577667257) (lf 109963242962996))) (node (node (node (lf 1335443) (lf 16846094424) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 1153029269094957112) (lf 11745452199) (lf 11745452199)) (lf 2056415) (lf 3178841)) (node (node (lf 9597722763) (lf 1130537662458789992) (lf 9597722763) (lf 9597722763)) (lf 12953526455) (lf 7315693637) (lf 1080953531236483100)) (node (node (lf 10182836929063844724740) (lf 127552744914956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 57730333745223) (lf 62129856946257) (lf 131951596797976)) (node (node (lf 1269907) (lf 114361557975096) (lf 1269907) (lf 1269907)) (lf 1843409) (lf 1153055660596461752) (lf 131954818023496))) (node (node (node (lf 11074084997) (lf 891803996086911014) (lf 11074084997) (lf 11074084997)) (node (lf 16174653585) (lf 1153051260133146692) (lf 16174653585) (lf 16174653585)) (lf 15101321375) (lf 3309929)) (node (node (lf 11611021453) (lf 107761266884616) (lf 11611021453) (lf 11611021453)) (lf 12953559221) (lf 7047274567) (lf 131953610481776)) (node (node (lf 1252047976952643590) (lf 6789140487533087719438) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 128107132035271) (lf 17248952557) (lf 1425566)) (node (node (lf 319523) (lf 17181491270) (lf 319523) (lf 319523)) (lf 16309215443) (lf 3318163) (lf 1130534357481406472))) (node (node (node (lf 4765048839) (lf 1130537659237564472) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 1153055659521900632) (lf 64325255864341) (lf 64325255864341)) (lf 141302345441489) (lf 3277175)) (node (node (lf 10671480971) (lf 8560036922513145774088) (lf 10671480971) (lf 10671480971)) (lf 1728707) (lf 15503777959) (lf 85771570872336)) (node (node (lf 7896026205551489900690) (lf 17181081620) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 8560262138234951729288) (lf 134706416615604) (lf 117659287601196)) (node (node (lf 100617059360903) (lf 135256305746036) (lf 100617059360903) (lf 100617059360903)) (lf 119311441649815) (lf 3457297) (lf 1130504671472320532)))) (node (node (node (node (lf 1106053) (lf 16845668388) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 1153052357497307172) (lf 11745452171) (lf 11745452171)) (lf 14564384921) (lf 3195205)) (node (node (lf 110510650499205) (lf 1130534361642156102) (lf 110510650499205) (lf 110510650499205)) (lf 135801968320663) (lf 1990891) (lf 810737553325326360)) (node (node (lf 936828446616682632) (lf 1153049057083326472) (lf 936828446616682632) (lf 936828446616682632)) (lf 13490512007) (lf 15906676909) (lf 7379472332187444281368)) (node (node (lf 119309428007063) (lf 127554355527716) (lf 119309428007063) (lf 119309428007063)) (lf 16040648847) (lf 16443580633) (lf 1573046))) (node (node (node (lf 872488965) (lf 15973179502) (lf 872488965) (lf 872488965)) (node (lf 16040452239) (lf 1153040264211398712) (lf 16040452239) (lf 16040452239)) (lf 1126021967398977690) (lf 3342681)) (node (node (lf 1155085) (lf 1130537662727225452) (lf 1155085) (lf 1155085)) (lf 12416622745) (lf 15906709733) (lf 109961766568003)) (node (node (lf 99516339658901) (lf 8560027917512914272268) (lf 99516339658901) (lf 99516339658901)) (lf 57729796874309) (lf 1657386792662138960) (lf 1080950782457413660)) (node (node (lf 156136825397260) (lf 135252279214136) (lf 156136825397260) (lf 156136825397260)) (lf 14027399313) (lf 25502253148) (lf 1130485978969063432))) (node (node (node (lf 13221601413) (lf 1130522264866586662) (lf 13221601413) (lf 13221601413)) (node (lf 131953073684624) (lf 8560226107782356140102) (lf 131953073684624) (lf 131953073684624)) (lf 1843297) (lf 3244399)) (node (node (lf 6346382602072256233604) (lf 127552476479496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12685058205) (lf 7449927719) (lf 13423108168)) (node (node (lf 100615985504407) (lf 8560027918612425900046) (lf 100615985504407) (lf 100615985504407)) (lf 128107132035269) (lf 16175145169) (lf 1491102)) (node (node (lf 1466531) (lf 17181573200) (lf 1466531) (lf 1466531)) (lf 1761367) (lf 3482023) (lf 1130484879725854732))) (node (node (node (lf 13355786375) (lf 1130512371275055172) (lf 13355786375) (lf 13355786375)) (lf 103916265447589) (lf 1153045214564942032) (lf 3187075)) (node (node (lf 11745353871) (lf 8560117987306438590472) (lf 11745353871) (lf 11745353871)) (lf 11953940559313576148996) (lf 13282160193960349040712) (lf 94567664025616)) (node (node (lf 1253401) (lf 114359276273686) (lf 1253401) (lf 1253401)) (lf 15906513093) (lf 16577880247) (lf 12081020980)) (node (node (lf 1035923583015338118) (lf 7231871364596804927524) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 135804116066455) (lf 3277079) (lf 1130533258775068692)))) (node (node (node (node (lf 1597573) (lf 16845832248) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1153030367398641702) (lf 59926403915789) (lf 59926403915789)) (lf 1008925627905540248) (lf 3162439)) (node (node (lf 7379382255801213173892) (lf 1044953871208480856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1107986675685179542) (lf 1990819) (lf 13087473688)) (node (node (lf 12013707411) (lf 6051171644292049518604) (lf 12013707411) (lf 12013707411)) (lf 1646665) (lf 16175194347) (lf 963865987970154520)) (node (node (lf 119309428007049) (lf 135250937036836) (lf 119309428007049) (lf 119309428007049)) (lf 130856783577230) (lf 17248886969) (lf 15033876576))) (node (node (node (lf 1409392645) (lf 16846340214) (lf 1409392645) (lf 1409392645)) (node (lf 12953444525) (lf 7969885260326791331908) (lf 12953444525) (lf 12953444525)) (lf 1843421) (lf 3440993)) (node (node (lf 86321394720907) (lf 140754334679156) (lf 86321394720907) (lf 86321394720907)) (lf 1548459) (lf 15906676933) (lf 900827139401121836)) (node (node (lf 702645114753925252) (lf 6051207674188580175886) (lf 702645114753925252) (lf 702645114753925252)) (lf 57729259970569) (lf 141303419363561) (lf 11678220316)) (node (node (lf 990895282651873428) (lf 118760409858116) (lf 990895282651873428) (lf 990895282651873428)) (lf 15101206729) (lf 17248821441) (lf 1130494775062216712))) (node (node (node (lf 1006706695) (lf 140754334040102) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 1153049061244076102) (lf 12148170899) (lf 12148170899)) (lf 1585320401457315920) (lf 3482023)) (node (node (lf 148435143614470) (lf 17180983304) (lf 148435143614470) (lf 148435143614470)) (lf 17248559293) (lf 16577798375) (lf 14362894422)) (node (node (lf 100615985488019) (lf 1153022669206519822) (lf 100615985488019) (lf 100615985488019)) (lf 128106595131529) (lf 16443662515) (lf 14362591318)) (node (node (lf 125906229502117) (lf 17181638744) (lf 125906229502117) (lf 125906229502117)) (lf 65426915254295) (lf 3260681) (lf 1130485979371716622))) (node (node (node (lf 11208417415) (lf 1044942876092203076) (lf 11208417415) (lf 11208417415)) (lf 134702322458773) (lf 942181) (lf 3506557)) (node (node (lf 44531361898509) (lf 7969876220142187741192) (lf 44531361898509) (lf 44531361898509)) (lf 13490495621) (lf 15638241481) (lf 12886081552)) (node (node (lf 31337759301641) (lf 17181098006) (lf 31337759301641) (lf 31337759301641)) (lf 15906611397) (lf 1112522164304265398) (lf 1080973873409556552)) (node (node (lf 2617548809) (lf 8560118002699601379364) (lf 2617548809) (lf 2617548809)) (lf 9076770979996205891734) (lf 3391773) (lf 10403102742)))) (node (node (node (node (lf 1597575) (lf 16845946950) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 1153051258119880742) (lf 15906218149) (lf 15906218149)) (lf 1810643) (lf 3293511)) (node (node (lf 900803498022609028) (lf 1130537661385048152) (lf 900803498022609028) (lf 900803498022609028)) (lf 106115288719541) (lf 7852597349) (lf 810737553593761820)) (node (node (lf 7748434236364146507923) (lf 101164465455116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 40136939708425) (lf 16040911023) (lf 12886147096)) (node (node (lf 972878684850667656) (lf 118758396592166) (lf 972878684850667656) (lf 972878684850667656)) (lf 53331750363153) (lf 1153056760913526968) (lf 15033958496))) (node (node (node (lf 4630683653) (lf 972867689868099620) (lf 4630683653) (lf 4630683653)) (node (lf 16174817455) (lf 8560226106682844512324) (lf 16174817455) (lf 16174817455)) (lf 6510338135) (lf 3539297)) (node (node (lf 11610988683) (lf 1153003977105915912) (lf 11610988683) (lf 11610988683)) (lf 1466523) (lf 15369543845) (lf 131953073610864)) (node (node (lf 810733705035423876) (lf 127552879132686) (lf 810733705035423876) (lf 810733705035423876)) (lf 57730333745161) (lf 16175194321) (lf 131951865233436)) (node (node (lf 122056462254230) (lf 114362497499206) (lf 122056462254230) (lf 122056462254230)) (lf 16174948497) (lf 3195139) (lf 1130517864806744072))) (node (node (node (lf 2617368583) (lf 1130522266074546232) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 1153040265822011472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 141302345490641) (lf 3342709)) (node (node (lf 9731956875) (lf 8560027915313891016712) (lf 9731956875) (lf 9731956875)) (lf 565315) (lf 16040911047) (lf 6346364587667236257808)) (node (node (lf 118209782210711) (lf 101165002326036) (lf 118209782210711) (lf 118209782210711)) (lf 128107668906121) (lf 7852564533) (lf 98967589650476)) (node (node (lf 1026915284114751620) (lf 135255768875116) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119311441748119) (lf 3293453) (lf 16845537300))) (node (node (node (lf 1122313) (lf 1130537660042870852) (lf 1122313) (lf 1122313)) (lf 9002839869819446395028) (lf 1925349) (lf 878287698908119056)) (node (node (lf 1225023080250851336) (lf 7969885227341442498568) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1630279) (lf 16040960235) (lf 131951059927056)) (node (node (lf 48929945329673) (lf 1153022669743390742) (lf 48929945329673) (lf 48929945329673)) (lf 129756332327052) (lf 17249001689) (lf 1080981569990950998)) (node (node (lf 7046750217) (lf 8560172045895129923620) (lf 7046750217) (lf 7046750217)) (lf 53332287348809) (lf 3309861) (lf 1130522263792844822))))) (node (node (node (node (node (lf 548871) (lf 1130538756467507222) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 8560262117887677497380) (lf 11745468587) (lf 11745468587)) (lf 1549291054346862616) (lf 3350935)) (node (node (lf 79791760533807327459983364) (lf 1130522267014070342) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 135802102669479) (lf 1990887) (lf 734172511369134104)) (node (node (lf 9731940489) (lf 1153035862943596552) (lf 9731940489) (lf 9731940489)) (lf 12027736550504384708614) (lf 132507057873069) (lf 10604445720)) (node (node (lf 84122774184073) (lf 108862657576996) (lf 84122774184073) (lf 84122774184073)) (lf 16040845521) (lf 17248985321) (lf 7896107282434980642868))) (node (node (node (lf 1597587) (lf 15570526312) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 1153030368606601272) (lf 11745452175) (lf 11745452175)) (lf 1826971) (lf 3211609)) (node (node (lf 11476770955) (lf 1130538761970434152) (lf 11476770955) (lf 11476770955)) (lf 12416639129) (lf 7852564549) (lf 1080971123422527516)) (node (node (lf 99516071190675) (lf 135249326424076) (lf 99516071190675) (lf 99516071190675)) (lf 48933166964745) (lf 62129856913489) (lf 8855401009271242670104)) (node (node (lf 1269899) (lf 118759604551736) (lf 1269899) (lf 1269899)) (lf 1974481) (lf 2056435) (lf 131955757547606))) (node (node (node (lf 13221568645) (lf 1130512369261789222) (lf 13221568645) (lf 13221568645)) (node (lf 16174817425) (lf 1153052359644790852) (lf 16174817425) (lf 16174817425)) (lf 1827031) (lf 3195245)) (node (node (lf 10537246853) (lf 108860778528776) (lf 10537246853) (lf 10537246853)) (lf 12953559213) (lf 7047274535) (lf 1573027)) (node (node (lf 87421443301523) (lf 7231862345302922264590) (lf 87421443301523) (lf 87421443301523)) (lf 114912455614601) (lf 16175177937) (lf 12080889908)) (node (node (lf 1351843) (lf 118761215164496) (lf 1351843) (lf 1351843)) (lf 14430134419) (lf 3326211) (lf 1130537656016338952))) (node (node (node (lf 9597689991) (lf 1130538758749208632) (lf 9597689991) (lf 9597689991)) (lf 64324987297813) (lf 9445746397716005191888) (lf 3309943)) (node (node (lf 11745222795) (lf 1153012773199069192) (lf 11745222795) (lf 11745222795)) (lf 1613893) (lf 1908841) (lf 10604380176)) (node (node (lf 7896026202252887867526) (lf 90170020102166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8560262142083443769480) (lf 2023543) (lf 123156845821996)) (node (node (lf 127005875364007) (lf 17181868148) (lf 127005875364007) (lf 127005875364007)) (lf 135804116164759) (lf 3522833) (lf 1130522263658627092)))) (node (node (node (node (lf 1138821) (lf 11141341222) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 8560118003799113007142) (lf 15772016811) (lf 15772016811)) (lf 15101272265) (lf 3227973)) (node (node (lf 110511187370117) (lf 140754334302278) (lf 110511187370117) (lf 110511187370117)) (lf 828762948696850582) (lf 1925315) (lf 900809545872900120)) (node (node (lf 1204243) (lf 1153051256106614792) (lf 1204243) (lf 1204243)) (lf 15503909063) (lf 1080994218402152620) (lf 94568200896536)) (node (node (lf 101715094446217) (lf 129753378816036) (lf 101715094446217) (lf 101715094446217)) (lf 130856783577286) (lf 16443580601) (lf 13423263816))) (node (node (node (lf 1409359877) (lf 16846274670) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 1153049060304551992) (lf 96218744414351) (lf 96218744414351)) (lf 794717) (lf 3359067)) (node (node (lf 24740957921293) (lf 1130537662861443182) (lf 24740957921293) (lf 24740957921293)) (lf 12953526425) (lf 16443580645) (lf 109964250300488)) (node (node (lf 99516071190661) (lf 1153011673955860492) (lf 99516071190661) (lf 99516071190661)) (lf 44535120437257) (lf 1657386792527921232) (lf 783720903631798300)) (node (node (lf 103914386137229) (lf 17181376568) (lf 103914386137229) (lf 103914386137229)) (lf 16175079633) (lf 974959) (lf 10402988040))) (node (node (node (lf 11074183301) (lf 1130531060959739942) (lf 11074183301) (lf 11074183301)) (node (lf 131954281660560) (lf 1153035867104346182) (lf 131954281660560) (lf 131954281660560)) (lf 53332690018385) (lf 3285391)) (node (node (lf 1171471) (lf 129751499767816) (lf 1171471) (lf 1171471)) (lf 12684992669) (lf 7986798663) (lf 13423370312)) (node (node (lf 118208171548823) (lf 8707601871202370748430) (lf 118208171548823) (lf 118208171548823)) (lf 114912455598217) (lf 17248952529) (lf 1573022)) (node (node (lf 3557138469) (lf 127557845188696) (lf 3557138469) (lf 3557138469)) (lf 48934106587159) (lf 3514795) (lf 10403020812))) (node (node (node (lf 10134610055) (lf 1130517868833275972) (lf 10134610055) (lf 10134610055)) (lf 101716973625493) (lf 1153045214564909264) (lf 3219847)) (node (node (lf 6420178585566483398790) (lf 1153022668803866632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11953940559313576148996) (lf 16175145191) (lf 11678122000)) (node (node (lf 13745439023113) (lf 118757322850326) (lf 13745439023113) (lf 13745439023113)) (lf 14027366541) (lf 16577781975) (lf 1491118)) (node (node (lf 1035927981061849222) (lf 7969741127546529169444) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9076798002144061571270) (lf 3326231) (lf 1130534358286712852)))) (node (node (node (node (lf 1138823) (lf 13154607172) (lf 1138823) (lf 1138823)) (node (lf 11611234469) (lf 8560262118987189125158) (lf 11611234469) (lf 11611234469)) (lf 778333) (lf 3211591)) (node (node (lf 900799099506311300) (lf 1130531064315183192) (lf 900799099506311300) (lf 900799099506311300)) (lf 1107986125593821334) (lf 8929278100447367282850) (lf 107212988186652)) (node (node (lf 14161191059) (lf 81373255860236) (lf 14161191059) (lf 14161191059)) (lf 44535120453701) (lf 16175194343) (lf 1080959578282000408)) (node (node (lf 972861642219094152) (lf 17181212708) (lf 972861642219094152) (lf 972861642219094152)) (lf 130856783495310) (lf 17248755897) (lf 16107618416))) (node (node (node (lf 2483134469) (lf 2097307) (lf 2483134469) (lf 2483134469)) (node (lf 11745468561) (lf 8560181070686570725444) (lf 11745468561) (lf 11745468561)) (lf 15101304989) (lf 3473761)) (node (node (lf 95117487743115) (lf 76974940848136) (lf 95117487743115) (lf 95117487743115)) (lf 1548443) (lf 15906676901) (lf 13087637548)) (node (node (lf 810733705035423890) (lf 90169483231246) (lf 810733705035423890) (lf 810733705035423890)) (lf 57730333810761) (lf 132507192074449) (lf 1080959578550435868)) (node (node (lf 990895282651873420) (lf 127556503011396) (lf 990895282651873420) (lf 990895282651873420)) (lf 16174948553) (lf 141303352131776) (lf 1130504670667014152))) (node (node (node (lf 1543577607) (lf 1130511270958104632) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 1153051260267364422) (lf 16308936883) (lf 16308936883)) (lf 1585320401323098192) (lf 3539313)) (node (node (lf 148435076464646) (lf 6125057697579801018376) (lf 148435076464646) (lf 148435076464646)) (lf 17248559289) (lf 15638257863) (lf 15033983072)) (node (node (lf 118208171532435) (lf 1153029266276384782) (lf 118208171532435) (lf 118208171532435)) (lf 128107668971721) (lf 16309182643) (lf 15033679968)) (node (node (lf 125906229436549) (lf 129757942218856) (lf 125906229436549) (lf 125906229436549)) (lf 65426780905495) (lf 3326217) (lf 1130522263255973902))) (node (node (node (lf 13355901063) (lf 1130531062973005892) (lf 13355901063) (lf 13355901063)) (lf 6936804533563976614036) (lf 942187) (lf 3539325)) (node (node (lf 44531361898505) (lf 8560172030501967134728) (lf 44531361898505) (lf 44531361898505)) (lf 125907571875973) (lf 16175145161) (lf 1080969473349779472)) (node (node (lf 48929945346057) (lf 7231862349700968775702) (lf 48929945346057) (lf 48929945346057)) (lf 14832672909) (lf 17249001717) (lf 14362722390)) (node (node (lf 7046750245) (lf 1153022670682914852) (lf 7046750245) (lf 7046750245)) (lf 9076798002144061472918) (lf 3490077) (lf 16845553686)))) (node (node (node (node (lf 1204363) (lf 13959913552) (lf 1204363) (lf 1204363)) (node (lf 15906218125) (lf 1153055656166457382) (lf 15906218125) (lf 15906218125)) (lf 2056413) (lf 3342663)) (node (node (lf 1138699) (lf 1130538760896692312) (lf 1138699) (lf 1138699)) (lf 101717107974297) (lf 7047258181) (lf 105564056289308)) (node (node (lf 1220629) (lf 107761535320076) (lf 1220629) (lf 1220629)) (lf 48933703852103) (lf 1080995317913796782) (lf 1080969473886650392)) (node (node (lf 972878684850651272) (lf 127554489745446) (lf 972878684850651272) (lf 972878684850651272)) (lf 62128917192721) (lf 1153056760913395896) (lf 16107700336))) (node (node (node (lf 4630814725) (lf 1130537657895387172) (lf 4630814725) (lf 4630814725)) (node (lf 16174669969) (lf 1153035866970128452) (lf 16174669969) (lf 16174669969)) (lf 794719) (lf 3195235)) (node (node (lf 95117487743109) (lf 90169080578056) (lf 95117487743109) (lf 95117487743109)) (lf 2056371) (lf 9003074085041038983332) (lf 900827139937992756)) (node (node (lf 1237015) (lf 135249460641806) (lf 1237015) (lf 1237015)) (lf 119310502125765) (lf 141303419347177) (lf 100067102146604)) (node (node (lf 122056462254222) (lf 118760544075846) (lf 122056462254222) (lf 122056462254222)) (lf 132506252353737) (lf 3219847) (lf 1130522262853320712))) (node (node (node (lf 4764852231) (lf 1130531062167699512) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 1153049061915164752) (lf 1482805) (lf 1482805)) (lf 123709890961617) (lf 3211639)) (node (node (lf 96217938927759) (lf 1153011673687425032) (lf 96217938927759) (lf 96217938927759)) (lf 581699) (lf 16040911015) (lf 783709907710050320)) (node (node (lf 118209782145159) (lf 118757188632596) (lf 118209782145159) (lf 118209782145159)) (lf 8560262142083443769540) (lf 1675403390463279156) (lf 12215222316)) (node (node (lf 1026919682161262724) (lf 17181802604) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 122610110881991) (lf 3162383) (lf 738675560972320788))) (node (node (node (lf 1677860873) (lf 1130538759554515012) (lf 1677860873) (lf 1677860873)) (lf 9002857884217955877012) (lf 1990885) (lf 89620802043920)) (node (node (lf 9731956877) (lf 8560181037701221892104) (lf 9731956877) (lf 9731956877)) (lf 12027736550504451858498) (lf 1126030764565946538) (lf 783712107270209560)) (node (node (lf 48932092846101) (lf 1153029266813255702) (lf 48932092846101) (lf 48932092846101)) (lf 129757137731724) (lf 17249001657) (lf 105565331554356)) (node (node (lf 3825508361) (lf 1153029267752779812) (lf 3825508361) (lf 3825508361)) (lf 53332287348761) (lf 3326245) (lf 1130531059885998102))))) (node (node (node (node (node (lf 286739) (lf 140754333909014) (lf 286739) (lf 286739)) (node (lf 11611234443) (lf 1153040262869221412) (lf 11611234443) (lf 11611234443)) (lf 15101272279) (lf 3547567)) (node (node (lf 84122371432583) (lf 1044943975603830854) (lf 84122371432583) (lf 84122371432583)) (lf 135802102669463) (lf 1892547) (lf 107212988153880)) (node (node (lf 114908697043081) (lf 8560262102494514708488) (lf 114908697043081) (lf 114908697043081)) (lf 14430052551) (lf 15906726061) (lf 1080950782188978200)) (node (node (lf 101715094462601) (lf 114360215797796) (lf 101715094462601) (lf 101715094462601)) (lf 16040730767) (lf 17248985305) (lf 131953475846196))) (node (node (node (lf 7158066364012550996100) (lf 16846225512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 8560226100085774745656) (lf 11745419407) (lf 11745419407)) (lf 2056403) (lf 3277145)) (node (node (lf 11476787339) (lf 140754334580840) (lf 11476787339) (lf 11476787339)) (lf 106115288703129) (lf 7852564517) (lf 94568940027948)) (node (node (lf 99516339626131) (lf 17181016076) (lf 99516339626131) (lf 99516339626131)) (lf 57729259986953) (lf 62129722695761) (lf 774706007795662876)) (node (node (lf 1286173) (lf 127555697705016) (lf 1286173) (lf 1286173)) (lf 1712273) (lf 2056427) (lf 131956428636256))) (node (node (node (lf 10000375941) (lf 1130517866820010022) (lf 10000375941) (lf 10000375941)) (node (lf 105564794618000) (lf 1153055658179723332) (lf 105564794618000) (lf 105564794618000)) (lf 14967038111) (lf 3309933)) (node (node (lf 11610988677) (lf 114358336749576) (lf 11610988677) (lf 11610988677)) (lf 12953559197) (lf 7986864231) (lf 1597632)) (node (node (lf 118207768879251) (lf 7305649321597894688782) (lf 118207768879251) (lf 118207768879251)) (lf 119310502125705) (lf 141303419314385) (lf 12886392990)) (node (node (lf 1368227) (lf 127557308317776) (lf 1368227) (lf 1368227)) (lf 16309182611) (lf 3350935) (lf 1130538755527983112))) (node (node (node (lf 10134560903) (lf 140754334187576) (lf 10134560903) (lf 10134560903)) (lf 101716973740197) (lf 1013431976714764496) (lf 3342711)) (node (node (lf 10671480967) (lf 7231952413996934955016) (lf 10671480967) (lf 10671480967)) (lf 1459221259681833026) (lf 7047274569) (lf 864785696119160848)) (node (node (lf 7896026205551489900678) (lf 101165136543766) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8560262142083443753096) (lf 1684411689229664342) (lf 131952938975276)) (node (node (lf 819750800901554310) (lf 17181884534) (lf 819750800901554310) (lf 819750800901554310)) (lf 135804653068487) (lf 3277077) (lf 1044920335634071572)))) (node (node (node (node (lf 1204357) (lf 16845684774) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1153022670817132582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101272217) (lf 3260741)) (node (node (lf 110511187435657) (lf 1130522267685158992) (lf 110511187435657) (lf 110511187435657)) (lf 1107986675685277862) (lf 1925283) (lf 900803493190197272)) (node (node (lf 1543675923) (lf 1153055654153191432) (lf 1543675923) (lf 1543675923)) (lf 14430036103) (lf 1957999) (lf 100067236315160)) (node (node (lf 119307280490633) (lf 130852890460196) (lf 119307280490633) (lf 119307280490633)) (lf 122059750949006) (lf 16443449529) (lf 963880283634581576))) (node (node (node (lf 2483101701) (lf 16846323828) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 1153051259327840312) (lf 131403384938639) (lf 131403384938639)) (lf 6510321693) (lf 3318163)) (node (node (lf 9887580933094851559428) (lf 1130538762373087342) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 864792845495992472) (lf 15638241477) (lf 1597598)) (node (node (lf 99516339626117) (lf 1153022669072302092) (lf 99516339626117) (lf 99516339626117)) (lf 57730333745221) (lf 132507192107241) (lf 94568469331996)) (node (node (lf 846763051944411276) (lf 108864805060676) (lf 846763051944411276) (lf 846763051944411276)) (lf 15101206673) (lf 17248952545) (lf 16845438984))) (node (node (node (lf 13221666949) (lf 1130537658029604902) (lf 13221666949) (lf 13221666949)) (node (lf 131954281644176) (lf 8560262136579375169606) (lf 131954281644176) (lf 131954281644176)) (lf 1585320401457348696) (lf 3408241)) (node (node (lf 1215980696489771014) (lf 134149546344456) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 864795044384964764) (lf 6912794663) (lf 963880284506996808)) (node (node (lf 118207768879239) (lf 9076536752677232869390) (lf 118207768879239) (lf 118207768879239)) (lf 128107668906181) (lf 7986913395) (lf 13423067208)) (node (node (lf 88255274414894044026257412) (lf 134154915053656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 65426915254343) (lf 3178761) (lf 16845471756))) (node (node (node (lf 11208351879) (lf 972885282054144068) (lf 11208351879) (lf 11208351879)) (lf 134702591025317) (lf 1153045214430691536) (lf 3391869)) (node (node (lf 1187857) (lf 7305793433487435923464) (lf 1187857) (lf 1187857)) (lf 1459221259480481796) (lf 15638257865) (lf 7379508356586416799760)) (node (node (lf 31337759301653) (lf 127553416003606) (lf 31337759301653) (lf 31337759301653)) (lf 14832771213) (lf 16577781943) (lf 1573038)) (node (node (lf 8486322024707295297670) (lf 8560036937906308562980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8191327264458147414166) (lf 3424537) (lf 1130537656821645332)))) (node (node (node (node (lf 1204359) (lf 16845930564) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 1153040263003439142) (lf 12684992677) (lf 12684992677)) (lf 1558297154291384394) (lf 3227975)) (node (node (lf 900803497552822404) (lf 1130533263338471512) (lf 900803497552822404) (lf 900803497552822404)) (lf 1515577) (lf 1876069) (lf 878296495806578716)) (node (node (lf 12013723795) (lf 90169349013516) (lf 12013723795) (lf 12013723795)) (lf 48933166964805) (lf 16175194287) (lf 105565331324952)) (node (node (lf 972878684850667668) (lf 101166210285606) (lf 972878684850667668) (lf 972878684850667668)) (lf 1712209) (lf 15638143161) (lf 13423345736))) (node (node (node (lf 4630618117) (lf 2097403) (lf 4630618117) (lf 4630618117)) (node (lf 16174669997) (lf 1153030369411907652) (lf 16174669997) (lf 16174669997)) (lf 1810589) (lf 3490145)) (node (node (lf 9731940491) (lf 78074452492296) (lf 9731940491) (lf 9731940491)) (lf 2056381) (lf 16443547845) (lf 1080958479508570156)) (node (node (lf 810731505810817156) (lf 91268994875406) (lf 810731505810817156) (lf 810731505810817156)) (lf 48933703852041) (lf 16175194345) (lf 12886179868)) (node (node (lf 8117414155484147122316) (lf 135253084520516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14027399313) (lf 3162371) (lf 1130511267736879112))) (node (node (node (lf 4764803079) (lf 1130512370469748792) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 1153055658313941062) (lf 12282388627) (lf 12282388627)) (lf 123710025179345) (lf 3195253)) (node (node (lf 87420906365067) (lf 6789140484234552836104) (lf 87420906365067) (lf 87420906365067)) (lf 140750441906360) (lf 15638257831) (lf 16107724912)) (node (node (lf 118209782145171) (lf 82473304375316) (lf 118209782145171) (lf 118209782145171)) (lf 119311039013001) (lf 9224480056519836713138) (lf 16107421808)) (node (node (lf 810742502000967812) (lf 135255500439656) (lf 810742502000967812) (lf 810742502000967812)) (lf 119311441748167) (lf 3195149) (lf 1130485979774369812))) (node (node (node (lf 13356032135) (lf 1130533261996294212) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759972) (lf 106994141370981130044981282) (lf 3383707)) (node (node (lf 44531361882121) (lf 1153029265873731592) (lf 44531361882121) (lf 44531361882121)) (lf 15369543813) (lf 1080992019110461640) (lf 109960827043856)) (node (node (lf 48932092846103) (lf 8560027923010472411158) (lf 48932092846103) (lf 48932092846103)) (lf 129757137731780) (lf 16577896681) (lf 15033811040)) (node (node (lf 3825524745) (lf 7305793448880598712356) (lf 3825524745) (lf 3825524745)) (lf 9076798001593970114710) (lf 3522845) (lf 1130494776001740822)))) (node (node (node (node (lf 1335435) (lf 16846028880) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 7674728341350577111096) (lf 130303739076749) (lf 130303739076749)) (lf 1810587) (lf 3178833)) (node (node (lf 1006739467) (lf 140754334449752) (lf 1006739467) (lf 1006739467)) (lf 12416639157) (lf 7047258149) (lf 900827138327379996)) (node (node (lf 29139004497941) (lf 108861046964236) (lf 29139004497941) (lf 29139004497941)) (lf 57729796874311) (lf 1974385) (lf 109961363914776)) (node (node (lf 1286299) (lf 135251071254566) (lf 1286299) (lf 1286299)) (lf 1513271052884049936) (lf 1108019664322756792) (lf 117661166649416))) (node (node (node (lf 9463472261) (lf 1130504672680280102) (lf 9463472261) (lf 9463472261)) (node (lf 12953428113) (lf 8560262135479863541828) (lf 12953428113) (lf 12953428113)) (lf 15101321431) (lf 3178857)) (node (node (lf 9731940485) (lf 91268592222216) (lf 9731940485) (lf 9731940485)) (lf 1400987) (lf 1892455) (lf 12080930868)) (node (node (lf 47830433718291) (lf 17181032462) (lf 47830433718291) (lf 47830433718291)) (lf 128106595147973) (lf 132507057856721) (lf 11544018988)) (node (node (lf 999886538786652302) (lf 127556637229126) (lf 999886538786652302) (lf 999886538786652302)) (lf 123709085524113) (lf 3227907) (lf 1130531058946473992))) (node (node (node (lf 2617434119) (lf 1130533261190987832) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 1153055658985029712) (lf 31339638464533) (lf 31339638464533)) (lf 141302345474265) (lf 3228023)) (node (node (lf 10671497359) (lf 6789149491433807593480) (lf 10671497359) (lf 10671497359)) (lf 1614019) (lf 16577781959) (lf 83572547584016)) (node (node (lf 6715326495144419672198) (lf 127553281785876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7969930299079227113608) (lf 16443662517) (lf 12886310956)) (node (node (lf 8412526040113556504708) (lf 135255903092846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 122610110881943) (lf 3211535) (lf 747682760227078164))) (node (node (node (lf 40133852274697) (lf 140754334285892) (lf 40133852274697) (lf 40133852274697)) (lf 9002857885867424645268) (lf 1876163) (lf 107212988088336)) (node (node (lf 9731956873) (lf 1153030365385375752) (lf 9731956873) (lf 9731956873)) (lf 12027664485213765386246) (lf 1941613) (lf 864776900562878488)) (node (node (lf 48932092846089) (lf 91270471270436) (lf 48932092846089) (lf 48932092846089)) (lf 129757137633420) (lf 16577798361) (lf 12215287860)) (node (node (lf 7046897701) (lf 7969885242734605287460) (lf 7046897701) (lf 7046897701)) (lf 53332287234073) (lf 3162407) (lf 1130533258909286422))))))
set_option maxRecDepth 524288 in
private def p17889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179630385e48c0b18e431b45c58c0a171230dc62f0c35176e31785da8bc7194c2f144178cee105a2ebc64d0cc516fe33685d68b6f19ac2db44178c5a105a004c5bf001116de2db80088b8b17140044af380ba2bd256ac07515a92b0e1928af2956f071c55b411985c604622f6c063158508b6037822c8237068c08d45578b4a155a107c1c9041d07a60e381e8835f067c0d741b1833e06c20dbc19f036d07760e281dc83b307140ec41db838a076a27ec5a709f90c46170831084b7072c12d43c985c60f220ebc1c503ad06fe0d081be837306840dc428b80e60a2a26fc4df0bd92a760398a9c95f301bc57c41ef80ee07ba59ec05d00c6250259dc2b9051d07ae013848703d52ce607f8094966f041404840d781ae009a59ac0671667061c04b45bd830e16f2598c069038e089c0f54b2f81fe0242596c52109d52cae07f8ae0965300ec1764b27803a032a592c419071d2c8e0228096964301a414246038c0a180a58fc18f00822a4a58ec28105812c6e0768247158e0934053854304412c66022835115ad2b2e2618aca952701a404b428b838e0a2c5494b178b76185258ac3d50f1d07b60e381ed03d60a041114285838e0a12176c2db093a0bb2580c2dd16012c4e261830092db071c4b64b1181ca009a580c3d1060525b6141896c850b13841424667821e05c40a0465d831a2c0231ec389085517b6170807507d60c4223bc5711605001e26384f90ace1974333866d0c0a18f42f68477000e0502587c53709ed19163368644961b2b8c1c84661894a15722eec66b0bb9192e330864a869f12bc1a74b0b8076048a584c0c902652c1e57e8af48bab1754042447188e20c022eac5d50c0a187417fc2dd05fd11ce16d8472960b063c02080929607071c4b646658816065a314c5710525182e0c2809688e700ec20186250c5219b4317860b0cca0bb423985668c57043c0a084030bda18143154b018082025a57fc57107e50be616f82f895fb03442f0861695df182c336806315dd17a601d810f05da0504304866b0bd12bee27c850295f3089c54d4af786ea10aa57ac4c906012bce02b8ae495e30cfc27b4611838e07b22e1c5c30c212ad655a808495df18545614ae795ce0212142c28503d90d3e16f834e95db08341604ab5956a182a575c1ad02712ba60188aae869f013c1a74a9d89ae2a721a7c34f05f12b9e2ea86050c3a2b0a572c2dd099a0f3c1814ae384522a6a570c19301312b7e2a785668b732a2430a448b8b7218221efc48b0a390f6e1ef83db08552b76555863e955f0b6c25282ec87eb0b841a08aae87e70fcc21083f495b712dc5584a6785be299a56cc4cd07aa0c0a56bc18900ce025a2f0c6610bc12b56248848507c60c422f5c00f0016057a158c00b02c109fe32685ea84f709fc158827a950f111418383ec92db01dc54343ad875a059e220846a82c7059c00b816292cf259c4b6898b03fa269a4b6c201040626024b3c8cb118207fc45e48cf93ca26541328962917322e446782651179256e0e2804903ad1c5e14c871692af255c4ae89a502de25b24abc96712b605dc4ab496782fa05c44b34acd822204c2236c40d15990ef61de840d0b5e11b2569c0a30195077e071802681730b7c25d81df024e02e40134ad182220582567c47908f61472566c5b308d906ee0d0866903752b2e2dc863e9593044409b4ac7814603b253cc1a114f210aa32bc419071911be220838c837711240dd446d88de106423641b5833e06d2309c66d0cad081e0e48207004d16e62dc861306012b1600c84949587133c180c2dd06012b0616e806306052afe12882c0957b06242de4abb838e137424a411982320f6c1e44ab988820e3a55bc4dd00d207aa55ac66d0ba12ace309866b0b9d2ac616f8351155f011417c4aad838217ec0e742eb85b60baa17ec2dd05f92aae33586129553107c1bc4aa780ce024a552c2db093a0cac1754aa38882119a54cc205014e03b2334c111026504ee0d081ba826b04d4007813a8137071402184b904de077204cc09b001602622dec067013116ee00485bd0b7517be33485ee800b00140008a989543071c0f54a9d838e2a7254fc1c709c607aa54ec28303d92a6e0e384d703d508b6053822d01d9189e128828e8b831704313840283cf071c0f3464985be192232cc2df038a0144013464987420be22fec66b0c91170e2e186588227044c16045c78b8e17f2054c1a50151088e11182c09533100c32882ec952f19343134a9588660e8c1bc4a9389c207b208bc11702bd2a46088815e951f2a0c22841bd8892068407581bc9503067c54041ef838e138c0f745d98cc2176253fc19f14fd2a36091860f0bcf19342f34a8b88660de2544c66d0c152a1e27181ec950b17cc3184a838b9a18c2540c43714ff0b1c0da45fb8c2218bc2fd466f88061946305866d0c49115621b84548c9f182c33686408b9313ec286445388a619ca296c66f0a021724327852c8b97172c3284a7d818a06d253dc1c903960b022ffc5ff0cd61822338c1f5132517ce33885f294f304640dd4a7785c610aa53ac0c703a20882539c4310a0216aa538c25114df081416482c094db10c40d44a6b886216a2534c1a1029606ea533c4b705f1299608880268beb06840de45cd8ce219ba22ac19f01920b340da44538b9a17d20d9c19f0365105622a841508a5) (ReplayFast.packedGroup 6 0xe42043c05b00d2021c1898987130a29f41a48341131e262c4c184c10a4a028624e84eb093a190454482e68117193c275405b926a25fc05080cf010e0d6c4c48987010e070c02d83130bda186454b8121082e18542df8a8905ba0d241ad85b701a6022c0828917079a027c01b80af0b76069c08681328b6f2ca4326806712ca2d5c200839d132a152439281770b262602069c0870242105c267834906b6034c2db896516ae26040bb86e0882f0c4c1ad89890bda186454b8615151205ac20b818512ca175e1e88402882f25644ca803b155e16144c843cd92b22cdc48b412186a6260a069c0670241033e04380a106922612050c087130e028406780d31282252c4a489470c022cf41a88945062610441e681050ca2244a1e6c49d15de12fc48983cd0c7e2aac181864d00ce24cc0fc83d51286160c4a743cd81a213ac4a6851f03f208744a885d71285034e06780a1010e261c20b897f062618044c285ed155618fc5a880d301de2ca44c5898301a212744c684eb043a147c1e6824e81a70c4c2f686170bc2016c06945d785aa093a20bc3511311033e49a897f014218045a88987010e0c4c20b80cf0b6f0fe40438313130a2d5c2f689950c32175c2be858913262b7c4c840cf80ce193459489850bda185c2f0805b019e245a20bc087030e063420b444d893613aa20bc05b07f20c4c4c2895916ae25942f6861904fe199a068c4990a4e13aa050c97f126a021c1a38b51131201ac4c3841701421934594898b00b6245c04f84bf0c12177406843cd85aa2652090c66d012102860438187031a262c02d81c302d60b6c1898987079a02ac4b289590076181c08786090c1e16dc2f38a97014204821e6c31312ca245c1e68958882f021c1a08982879b00ec04f8676824304842028403085e06ac22683cd082e17c233bc2db021e16dc30482e88cc7112c2da465195de12fa301c65105cd177e2198376810f021c034866b15b112fe01b8aa4827f187430181e0819f027c0684089806e0baa043c93512fe021c25f80cf013203bc044898500b217b430b85e101a502260448964819f12fc043808900d6026404b80ef005200fc02081b912ca01642ef87510d5604fc067809f122d177e02c868f12fe245c5ae809f0bbe034225fc4bf130e021c3318b4d168e2d12331cb3f0df22cca25fc4bf00d219ac33180691619198e25f80690cd6021c4c38b231255002600480d0897f198c25f8987168e1e7a331c4bf0ddd180626284cf140112fe0438089130e01ac3318311097e19dc02c80970132011401f80ef13d624a404f80d10bc2180233bcb230ced1be6022806b012d021e57a8193031e27ec37c808701122d0c4c2858b04f625944ac89911692098c4c04b498f0a0f542bf8992968700fc5a1810513f12d0e0c98b52961f0b1c0d94af581121be44fd81b916ae1d424fdc087020a01ac4bbc03f01291be64c389770df127e6034809492ef2bd4043803f16911bbe58789868d5310dc0d840878dde021c0c986a912eb2c941bc46a980d6198c3358b52819f033c35480088df31be43cfc985062a260a37cc06b0cc6260c195898a80131784004467792ee0cac4ba4087926a261c0438b4d0dde19dc044898516aa1e7a245c4c30915021e4fc818d130e2ca44fd86ef0cee02241c880870df127e637789fb01120e444fc8ab784522ada4fdc6ef011201ac33589f9031a2d4a4fcc965131201644c589591306245c4bf8607021e00cc16d809f03862d0a33bc67700d6198c4fd89f906562812377c9350dde12bc5a68b2e8ddf2d2c4fb8b5b031e064c56d8391130e2ca43778087810e29f45a946ef84f61bbc4c0895904c626425adc9f716b606344c38b291696022437c808707222d7c53e897e96bf261416e85ed0c2a2d7602d81c312b2245c4b2810f0066027c2dd4b5b93ee2d4c5acc06915b11be637c8b57930a2d564c483d112c92d4e4bf8b51930207e44c54b4f89660df24fbc04500d627da5a6c06b0cc52d2e0228af5169312bc17c4b47895e2cbe31b839095eb261c57a806b161d2bd64c38b0f008a27de188847905f111c623882ea81130224597452f8a5e13da044c9f715ea00fc044898693ef019c4fb866315ea011400789870cee06240b085f50886104a5a2c947062a25125a1c5b70c112cbe0338af50cdb003c336408981121bdc594c93501e6245a4fbcaf5001e019c3368067030e2ca44c046018c020782495cb2f14020cac4fb492992560cac49449fb866a0ca44fd4b4189b60c4259fc94b063e251a599c94b065625124f5c9ef065627aa57acaf500ce2ccc4c04b39851625fa597c31f062a27ea57ac067130e025c56b81851652198c1c88af509a22cbc27b853313292cbe4ac8297095a09ec4c882630f052ca64c58b2f072229f45944b3780660ba2597c66b13162ca60fc897e961f262c18f898495eb262418e8984849314e412440b38166009a56cc39114fb08a44ffc4dd154119de33b89ff062a27e233bc329063a27da336c161089217d2325c64b0a2119ae27183108cc7135418845e982e217a2315c1710c5502e60e280b88ca701bc59c464d807e2cda31cc065165d18de2688b0e8c5f0b7456c462d886e29f20e7c1c1039d0b9e16d82e685d30b6c17442ef85b60bba0f0c1c303c10c0e16e8302860b0b741824607865e2ca22fbc6070bed)) (q (ReplayFast.packedGroup 6 0x9940914873893a022c574486f868a041a434c49916590fd625783f490930cfc17c482b89ae27e41ddc3bb09ed20960338111030a05923f9c07509be1fca410c0750fe70f8c5b047e7902a208418b88188fbb006c56247d982f61c7a390c53f10dd18ae54785aa8b872a0c2d544c787420e3a067c049019d11ce028884288532ad4574421f80de087a15fc04f16cd0a1e2e18660850b204410188248463150426b886e843f06940d0822701d9033e25a821f03b5016e067805b00ce068c0d085410462071c14584d7156e2db4418886f10562054263831306b60d243ee88211032058455983cf02d611cc3ec405b819e0a1402d8287046308c44064287907601040d182b5033e0aec03484d70c220a442bb827702710a1602d82bb019e1fcc118880d00d2135c30882910a8221bc2bf8349032e1c82118c05b102207c414340cf80b6204441281ff050d016e212842900b605ac0c98187019e08c40e3828516da0fc415f862b0cd621a43f98819104220c403085c08c57071c0c38193031a068c0d28313011a009c17087f310321f64030882107a218aa15fc4d7054a1842118c05b030e064c212842904621f9c5b58a6484631f9c067823101fe016c2c08187032605ac20b87f3101a206441088151062017c18b85c08463016c21287e7071e12ac15f83590a7e13dc26882ad021208c412640cf80ca01a403580cf0fcf1f9c143c83b1011033e21288730729016e41d805b034606843f9806702c2057c14382831012033c3f3483b8086210a067c42508521f74067859707d91f76212842906920d6c1f64467881a119a067c5410956251a02dc0cf0132016c01f8041008a2aa41ab83450e431094214813d07de20643908820819f016c01f8045083e04241bc405b827a107c3ee88430c72033c04b864d00b60de241cc1a3034a2dca02dc42508520d4c1a88b6d06820fbc0e387e700b5033e03586390fba033a3f3c80d03ea20923efc4830a191f7608487dc8e431c843ec47dd813202441ab8359068a01a45b387df108610a4212813d07de1f743f38721107607d444947e7910e07d441c47dd8fce07d43ee484384362ca23efc429084a04f41f7884910861f7c390c3d102e21c825bdc4b10c9d2de631b839496ef0c6c1804107820e25da5bac425034a0684076822b07192dc60cf841f034a032c025837696d3150c41a4a9f886216aa441c077153d21ce00c801b09a22da2297c4ab09a214ba437c4ab09ed21a64348b7106320cbc441486990d221cc191886e96e32dc44434b7388fe12040134b71862e224a5b7c2e107192db60d181a505be011401342e995120ba25b5c58107e12da625582bb085213ec24a858d0b02155a181c05706052d9e0d1819f02652d960d181a107c605825b1c53f09ed2d860d182bb034205840b4818b051d0f861f0829083d7071c0f54b5f85c20e525aec1a503420e9c0764b5b870e0df22e0c3cf0b822b92336c4e300ee19b2568c42f15a12d561da82f306cd2d4e16f837682b7111c0ad813a96a3111c0a681be969b111c0a6813a969710bc52541b7836e0dda542c42f14962a14227463b885e292c542845081f3105407c84b78bca18ea0dbc4b712a20be406281b6969311141ca4b47874a0e4a525c0ad0355240e51d89030636292a5a2c12b04f52d0e222814708160fc259fc07106212cf627081e882370f1408d4adf8b662b7a58bc2ad162d2cde16182a705ad2cce03781e6965312d40ed4aeb823a2baa1efc48507bd059e21a816696470aa416b4b17858e0b5a282c0c115010eb62848505092902f62d783ac816b02f405a802681b7036c0544b0d84a209e2580c4b305f12bd626e81e895e310d40d94aeb8ab209e20b3c3af02cd2b7e220846895b30a8c16b4ad1823e06a221fc43f080e11a2566c04d03ad10162028a970076183c1754ab3830a2b42337c17d007619bc1754aa78962010c0ed4aa594ca0d240a8809694cb0d245a64a0180da29920d3c06f034d02ce0238991027229ec05949ff8a6a13da4fdc4af15e10f7625d83dc929f01344a749eb888e17d22a9c55304b526460238aea8cdb12ec028866c931f013413881d7059a2b324c6c04d097209cc0ee4985822209b409b496587c60cf433543dd80a20be21ebc3dd07ae10aa4acc0510ced25460278a66929f12c44a6c26d03b9252e25482ea9293152c1a584f6928f135427b494580e619da4a1c21703da11e40ee81db1283099c4994217842e09ac0eb4933842a0b02015c02b01e224ae0298af3156602120c4c189154d24a61ad804315ad244e25c81dc810f021c04a479f84a20a423a8c41907e11c9623c81da8df3051c08d46ef808601a433b46ab8962076a347c185012119de26b84b10cdb184455081dd14e2076a333c4bb03b919461ac864f8a9613da310c045069a025230fc4bb03b5187610c81da8c2f05c4300c12107a217062e086188bc3043c04f80330bc117c603381870121178616e8b170241171602181d68b7f171430e83048b7711141c945b980d202422dbc44507d911c603583490129105e022835301290f3609582cb086e06ca1cfc64115120baa117c65706f1035e08880d715a1069e11789fe82430184580410d806e0e7c310861f15122aac23840d388420e4a067c425071d02be2dc8af2810f1044048405b810e016c0348a7d05f6) (ReplayFast.packedGroup 6 0xb841d48367034a15245eb41a5846e0b242d883a9055615f42c483871862236c54c81a503a62e421c3c2c901c62ebc1c383c7837609f21c3c1c503a6085432c83c717dd06be09780a70a860ea456981af067a0dea0d7c2e1025e16c412380a70a8608341138ad30a920c241d48367180e2f5c30f857d0b120df4178841b04aa12544f68680825f150c1d4812f067a16542c38c0906f504be2a48b54814f15242a1830900e20b841d482cb0b6204bc50281af06ce15ec2c38127014e028c07180e509fa06d446d82470836074c12a8386835f16c42a48543035e08dc1138a0d8c3e2352502c3a90a920b84038812f0b62150c2ca8367035e039411b82250c3e2dc4413880b04021eba0d7cbc7048d04be165812f140a06bc1b380490b2a161c13d4a05859604bc02581ae824f0b2c5d7827904ee071409349f3886e0dda05fc0bf004d1be612986f893df2fec4c049ed926e03dc45f40ed801a002c07649e985922e320b4c19d033604940b4499b939a23240fd899a916f22dc4f4892101e2231a4f4c0f301ea22d249cc06b1223010c04a48b79272244407b88b692bb09ac5c248e18876113a46dcb1b0592091a143c95d139e0a1c4d948d78c3e30dc1b348d591b6238446b81f504022352470c8db040607e446a48d791ae07ec4f448db91b623840f881fd11a9238650681f311d5236e4f989ef03ee236a46cca0511b207d410088e091b323640fd89ec940b281448381f314292dde164804b009e2dda5b8c2cb033e29ec5b882c097232e445f74b5181be2d42566c95b159a06ba1c3cc31070e12525fec7dd17f930de02180908fbb007400b80ec870f1f7401080ec82530e2c1c3835c80b7016c11040c5886e04a40624c35829e01940cd4ba1859a2e820d8c57102c1031606281b0986715a41e183ec9863007c00c80ec8aab15541e2825a985f0964147441988320e4a1e3c3c70aad30b6260887298570c1c1b24b2789aa12524c8c047164e2642614c4b103b9309e02181dc975315c40a88ba8984b13fc1bd4c238be61734536826314d5199e02886669843003c00b809097f72fec4d34c1f84f2013413b4c1d8042004c0654777807e27e23aac777037a1d5260dc3a117c130660fc88e4982f0e842238307182b03ac1c74c13825e075413d4c11841602a2607c4b50a19303612885610abe0792576c5a715d9146e28c851b0929302e6048ad2972316945c84c09808e012413d48bf919622fc0fa88bc980f246449181fb116930161e2842a977f112453b8bbe9807067c21b8a76980314e44434bff84ea12e413c4bfd80da057a5ddc2c305ad2e7620884f50b452d1e2248b4694d3112453448e3973a2df246fc3a91775235646f88d503fe238a5e9cbd301292f5e5eb88c1132e07ec4d34bfb83ea265a5fcc013004a04ca5fbc4dd0a392fd6184839097e70f0c2b48bf18abe09525f7c3ad17db13f424a4beb88160fca5f4c31911f12f9e09d806d0be92f960ef81b897c710641ca4be1860e2f725efc03f01252f76222838c97b7019404a800d01d92f665ec81fd03ee25fa5ecc8bf03e222f25ebcbd703f207dc4654bd7933a080c45f4bd584d20b025e9c4f513392f4650788e503fa27c25dcc44902762ee42fa465583fe25fa2f2c0fb0a56179432a4bcf80e629f25e6c06d15312f2e034861097930fe42cf4b4995ea2f0a0f7caf503de2ccc5a44bc781922f1621b837c967b2cf40f781e700e60fca5e1c1ef16660e425e0c09911a52efe0ef85f4977b11143354bbb89ea0d925dcc14503bd2ede1bf8b8107b92ed6183835e9763112428b8bb09767106c1bf4bb181d62d1a5d7c1cb16e106fe0a681be975b20d441b8a709757114c0d54ba988160a4c4418afe974f169c10482c0974b0b240e9856104ed2e8e0328094974303240d741df81ce077a588c0e916212e7e21881a9173b114c5354509859214240e98220834b06941c68393061603b2093c127025e009a5cdc14b037d048e20481229613011c5844b9980e62a82159c2b9056609da12ac2550aad0a1e1438b4e972f09dc13c804d03b52dc612980269277107c5b8837c926f271c4c381f5133124d649b893503ea24ea5cac0490d552e4e0248ad2972309541604b8f85be0b841ae4b7796ee09f25c6c2c114f6082424a4b8b8c7e2aac5794941859225025c4c0f711a52e1e03481e6970b099c1604b8387420dea5c0c3a106f92dfe10484fc8c3b012430e4b7d8862292a539ca730862114c52541e5892a15bc0f2828e96ef0ae4110456f8ad615bc24a45138a26145424a4b73859606ca106c20d09f9048e18383f2821b0c5408640398072048a439c33b10e520ae1ac882a8fb30cc43ec4b0780ba2c1a05cc04f017121a6260886896db015c5bb4b43878a2d0a4a4c4af1291252e01a894a96d700ec1754b2d88822cb25b3c44108c9251e219894690df01ac4374b65807a252a5b0c07516c927ee26a89fa95d30cc45744b4f80762aba559c0671565259603a89648c5f0184317462d833e18b20dfc449037d187e028861e8cd701dc3354aeb886217cc2e681a915d629aa596c3a3072506fe07581be965310f42274ac5969e0de255ac43b085e113a232c43307461192554c44901be17d2547c14b051906ae21881aa928f0e8c1be4887910e0e4a449c3a506f9221e563807107190dce1b9842a8247))) (q (q (ReplayFast.packedGroup 6 0x73a2c3c213119902e605c84f30f2d157e511826113f9146625784b1140e27f428c833114ca23721fdc4f101721e72143c3a7012902e614384af095613c425884f30b0215fc2bc80b90bc2157c3d185870f4e0fec1ff87a50e462d343ab45eb910e23da2f4c5e911ba07c447645e997a223dc335831711fd157e3d186fb010224243d18b670eaa0fec3d285710f2902e625784ab017204242af40b9850e13c425884f30af2026459b85e9162e1e1c119873b0df61d9c05c81cd015a24b22f4c4f10ef102e605c89768abf04141bd42878af2160425884ab050e17ec48685e90c5514f601e853d0ec50a1e2bc857f09a6160423e8577092e13cc25884ab095e17ac143855f058a0b5a3b1c1cf03e2098450e46e98a32284c0f88a248db72e8c1ca46038c06100a2afc5010abe1d84280875507f61d8c2b8875c850f1404143823f0b0e1d8438683ff0ec9161e1dc85de850f140404c82870dd21ddc2c386da8eef140404088f711ba23b4487870b807a098437c46e98132140438587990dd10a1e04c85010eee2d9c3aa82870f321c7a3bbc23301321ddc198888793fa07f4511479980fa23dc46e88ed007a0b9c14c8aac8eef23dc46e88ed062e07c447f888311c919664c38a3d0cb200f437ccaad05dd19664c38a5f04c228a2315ca2f141207c450d45fb941207f4517447788ee19aa2f0ca2b0bc2281a2f5c4b10b0215fc2bc8a2b140e07f40f88909142e17a626980690c2215c453284af095613cc57c8ab708322f8c1bf45e183fa24222afc5df077210cc59b843f0abe2c5c1bf80b91322041c0ce45878b0e05fc1988a228b0f23dc476831702ee23fc26f88ba8abf2b642b9453d8bf60bba28cca03062e27f227ec2ad0b622e72210c6310be617340d58a9f015630921c8c06f15350c261848390883304143bb438781ca3042185c519041909f602e85e081af01b406b424385b617a20b4c42d0c550076121829f003a08f42a485390b62090c0b483b10b2a2f0c4cd82551856049a139c1fb12fd09563cb83ff0e35090e00e82430a72007412a80fd0a92150c1d8837b0c3e259a12ac01d076208f42a48391034b220c5eb41698a7200740b480fd048608f42a4854305560ec4449837b0cae187c44188d482d300741d88419047a0e4444182430a92150c1558a0d06ed04be2e1844e824b1b341fd86d280e304940d2401d889601c400e85390a8615341c88419025e0ddc2dd833d082504be03885390a9a10641c885490a8600742ca8411081619ac1bb812d87ba235200ec01d00e2090429c854d0a921bcc1c88237110622dc10c853d126d04ae2118392814b11141f7401d874a14e4038839104aa007413e819d033604bc05284df0b3e09cc4b340a583360e4403a82e101a610640ce812b025a2fd41b3830702d2150c178837d0196007c05284fd092a15bc5f8425580e214cc1c884d5003a09f40cd807509ea0c220d7c421072904ce03a83108173005400580ca803b14e41d2827d00e20e4400e854904a9007605c807107220b8420c827d17ea13d41b3830b05e60bc42a188930196007400f80a5026613f424a855f11ae09ea05cc07107220b84069827d059602e40d782558b7619ac5eb41af8af2161412a81ae8173106416581b516e60e4427a8367061602e44b343098b760c4213ec3a504f90a1e18486f684fb14e42d882ab0b2615f414f858900e20e4420c8b030a86161c143838706ee0f7445f853d04f90a1e12e88d9138a273446489cf13a209b430f83390a9e0a1a2c3c39116060c1c18588d7024e236229ec8bf01ea24d2097c539025d12f65c58868878f21a456e8b6c875315840e984bc841312541048bee836f23cc0db8906848f06f4123412f968e01c629c807081d30b84073c4230719029e0d08abe80e3029c07485430a921534038838912cd01c607482370a9a15242a185b1014e0aac14f85951666039c1c488db11b201c45ee812681cf03a42c482ab0a9a150c16480a70892038c0738b6f178e04bc5d783c707130f7410c837a825f031c097837a84fb0cdc37b4225887a1142075c0eb147e0c6c52741bb81d623cc0dbc31911f503ae1938333146503a605380e90556150c2a4854d01d606dc0dd840b0b0e09ec605812d06f6224c17c865708f22cfa0ddc2ab033a066c0968ad306f6224c4a8865709be167a0dbc2cb086e06dc5a240e98b62029c28f83a50a8615240748247044e2f5a075c3dd13e62e4c1bd40e9927615f42c48595048e03ac07480e5044a089c106899b037609f432b838d06ee0df45a9842300962dc45694387938e26640fd88c684fb0a7c1c482e1126e22fc1c3812717e60c3413e801109020be213ec49505ee2ebc01383c507e22a4413e82cb15a6301c07b86e4870f27cc1bb837b15a6106c2f583f1024d0c261ff86de83770f744ae882d104e1ebc40b8c2d105d06be27684f10b0a14f45cb81cb05722fb20d2c3c50df1049e38d83fd0f31029e1d480a70cae237c20885950b0e049c2a1823706fa0e3410c844904f61f74584412f80a22dda093c0a7075213d41b082df11be161c2ca85b10cae187c13d804f0a86091c07480e5024e2b4c5c040a787520b841c480710a86029c09781af046e0694208833d0b2a161c0dd888706f506ee16480e3175e06ec13c41a5835e08dc441812f014e152418480710712) (ReplayFast.packedGroup 6 0x18fc555862f0fe90bae43880290a3e17fc44a856509421ef4018849d05ca0bac305853b1512225c44c864110d1159641187a50aca00a424e851f099a0b943c7820309d618fc555862f0b5a17aa3c7c54d10cd16b617687f48acb21fc2a68029805215942ca88228acb1f941d085ad0aca20b42d3878f107e07ec3da478f83f2203a2b2c82d0aca0af43e882ed0522204c17282ed03f21594211842705f60fdc3c783d5156e1fda3f2c3a1005216b42b285ff05f60b9421182bd084e225445085950fca0bb43fe83f705222c523f2c85d0f7e169c0fb884c8fa3216c0fc85a7109512860218871093a1334172809b113613ac320863f15122aac327862f0fca1fec13684a08f9308641bf45a78b4e08a45fb42ed80860d5c56b40298b5a17fc453889f116221fc2d3802908f21474114885303f207ec43387c906ae064c32f402985ca00a41768609155618bc40387d110b22f3c429485983f207ec43387c9108f04242f847d18b4e1694009804315761f240fd8852805300a401b81db04321f423f8c8b310fe193c3f847bb809a25323d3c85f04061f023d2c5ff104d1e6630588288eef07ec427476781160baa374cae90c122aac5b644e785ca21e444c88a9115e00c42518ac30c2a2a245578b6b115a26343f642e585ca0c4c1ee42e589ce0b9440d87af0636205a325c4d113fd17fe2f4841d0c1607841bf45e9883a0de406783768acf17fc3dc83190f6d139e17283130086139c3258c290cce159c44485e90bc2197c0348845032607e442b456785ca192c33380431852159c273806902121ba418c88268dd30c4c43a88410bc22b840fc88548c97139c032842305ca192c1c745678bd2159a325c3130c96197e08480988c97139c032842300360b942d385a5038a197c37488890962192c24a46e989ce0b94034884503f2215c0c986e88cbf139c034865f06460c643bb829703f20adc15e884b1082063c3b34777856e0af43748193031e21543b3cadb04f11ba6172831307ba178232fc82709ce01941728313084612c45bc464b89a20e522b3c875062a2242273c0430626025420e84e685cb0c4c20e82e50dd224e4273c83b021204141be42e585ca18ac18984e707ba21d224bc41d08e6125c1be44e785ca0c4c19c833b09d2139c10181fb07ba21b443888551082182c2c1858f110619ac43b887d10f608a41e5854f10f2159c27c864b0cbd1d9627c85210a051c2e30588768dd30b9418983dd0f6d17ae2a687c885cb1ba4195833305ca0c4c15e870b0f7617ac021806b012e2b5c0c983e110b207e4423470b8f5e1be608489388dd3209c315c1c5096218aa1f0cb0307c219aa17ec3cf05f9196602689848c9f0c645a7462b8b4e16941708b268c1715142d3860a8c23169c28f85210f82182e10d8c0e8bff0c9c199886a8bf3225419387bc8bd717ac438832b111d17ae197833510d917a62f4831f065621aa2f4c881063221b22f0c5e106320c8c43845e1910a0cbc43545dd88120fb2250c18515910b9e25082e68baf222443a831b0f7d14fe24e849b10f514f603489108a6b01841ea830486030c54251830100020baa299c4d10a6613da291c52309f2084c281424985aa0922139c8bf040209ca28cc50102d102e605c84d309ed11de221813a87cf12a437c420d80ce010430540d58bae178447f405f862600d4269857f0af213dc28c80130016004402f804501aa11dc550861107ce15bc29f8535041903562bc80d50a32017c022858100a20c2a1f3c3e70a7a29441908a5a8a7b0c9419b8a4c87cf2424482831d11fd0c2e5e881f703e2237202fc5190022004c01a84d3062613dc2bf85790a7a177402f8a650ad20f9c2898393092a03fc2a0809906162d34076405f80be293451b832914a114f601a84d30626193a28cc03509a60c4c27b85790afe14f428c854b0bb9178651b833114a117762ee88f712120ca448245dd8bba0cdc1988a3c8bbb29041968a5a8baf175c484831b1481175e18b832511ed14f62bf85790a3214f44e9855f862e26e202fc05f14820c5452d405f85f60c7402f453d8a3200d4269857f0af214f451b8a510652194402f453d88e200d4269831309ee0ec428c857f0af2274c4dc83291395146601a831305f1132e0328092892f086430f43fb82ea175a0f0c2191729073e2678ac081ab15e42c089ac80bf28f418b8a4c806b02e425784b109e61604269857f0af2035401a85eb0bc20cc418b85e911ba15c40f88bd111fe01dc30840358af215fc2bb84ab095e00d452080d507f612c424b8a0714c6298401e82610a021be201ac0d507f612bc25884f3092e16042bb84d30af21774280805f148e27f42af81f114222be420c8ab705162f2c4aa8931148a25f42b88059006a29940e78a370bf20f442648aab0609017e1fd85dd0a02035405c84af096213cc24b85810aee134c2bf857906520c5c32c85190ae22f2c374853d13e2137c4378381125a25e402f8a0b006e132c17785ff03c1146618b849714ca14643858a568bbb02e425784ab096216042698579148618ac18b80690c2229542b88a6481ab02e425785810afe15e45158a23066223b405c85790afe160451584af14460c5c19484b109e6125c5148a2513ea0e0c26f886f007a254c4bd892f05de016404f86090bba03523b1c981132e07cc46045fb807a)) (q (ReplayFast.packedGroup 6 0x89611283c70da90f3e1e7881d103e100c4e543c7878e1b321e9c4f5060508961e98431044a1b3416f86310be617340d58a9f015613fc5c143c188420f0416f845b08c2205c40a8a7688430b7c4d843c787660f1a201c45f08b229da1e9c6cd07a60e5c21882df08061b5421083f91651100e1cb83c788660f1a1e9c39707a60f1c21986d487a70e5c16f843d08420e5c16f82e106ba0d7c218844f07a613d4200c6d307fa1b5c349839d011e1a0a1e9c39705be0b841ae83d30d060e7427a86d687a70e5c16f82e106ba123424384f517c2111426380e10a390f462ac811d173d0f3e231883508c6115c22e883714ed0f1e16f8b5306f213fc0558bab153d0f0616f89b8873f0b8416f8337064a28c2181c3b5171d0c0625f832b01150bf632086450c26140c23a855c85db01a432e4263969e098c54642e78a0210b42d542e589460222145c28b139a271418f89bc852b0a544b483d313810a561e883cf12e10a2e14589c7064626ea145c335063a26fa137c31515de2d920ccc353095e18da000c199103e000402884bb0c9106660008397092d000600083970bd1062e113812a82fb064c04b410d85ce2a2432080d08003000440f817d0316043444480a10f7d0436258862b0f720d643258109021a222a0c5c17d103e00040c588890332164c446419980020e845bd885709ae07dc422418b8c56209c0bec17d0316207a0c8c0670d1d062e000881b070220b20bec81f09821e6429084f902fa18fc2fe851082fb1e6424c818a821b010c28784230db502861a286f880530174079810c800b01745894001800217a2001c6410c7e2a245558300800300a41fc85ff05f60b942d2800106c6000c43a87bf00ae001425c898d0fd2158c3ec817b04de06642e0885d114a07dc145884c800b17fc001887500021efc01482e511462ba4304860f15562a5c56183fb114a1ff4145884d03ee21742be88a68007130c000802905ca000c3db81fb10820c0c305887910ee21a431f8aab1586048443e828b0ff1000e00184c3005200042d28005014212e413785628143182c01484c30002028445586e90f81028601483f90bfe000417d83630986000c00280a102fa1ddc3e2417d85ca10740be85010f921d820bec87302f9028601483f90bfe0bec1b182e5060602843e1861102fb17ac3d140a189860b9405083c71159028626183f910e6147c29085a7116215f427340058f6a182c0fd87a7107e001443188730a3e14842d38860800b10740024003898617fc014800105ca107410181f90f66182c0018005897218741bf4003852e0fe40bb87ab0516167a000c5ff05ca010c00084b9131a026c0ed8827000a127400187e303f21f843058ab704321fac3f687cb10d200dc1cf400585ca17fc01480010136209c26188550e1607e44208ab710f221a431f8aab02421fe414582fd10f9000e17285ff0052000404d88270986181c3048aab000600142ba8866800b0bf4432400385ca17fc01480430002244c12e88270c0e1824555860f0bce05f45858003162500062ff88270052010c17284c30a7e000443d80050242200c423800100520b94261853f10f6001409088030086218c0fc884f0516182c0848ab7115616e417688ac800b0b9430a861b1512190c5b587ef000a218c0fc884f0c162adc45588691159001608480a0800300140008191052a15f417284c30052048430a8a89021202843f8429580520b9426181210c36190c21382fb08460fe409e83ef0b4a0af4146857309b20a540fc886110d2182c42f429582ee20fa0c8c0050322203c0fc88128323010c01482e5052a06443fb8063021202843eb848b0c0d06460218846800300140c88029008617fc5e4840100020a5642387f880030f3c17282950c4a188c5448aab155e0004572429585ca0a541e04401908e20121e0c04305ca1284201429587f2019c40283cf0802166422582d50a9a16d20c8c42305f600a41fc842707da0af409e83d1052a1e42002c029098601a4002804305ca12843004005805214fc0c8806900860b941e08847100a1fe400284a182d604240484005879e00142e043c180520fe429f81910bfe167a176c53f00860b9415b82bd10d2148457984f90c821914176818504f2075c108850285db0af414887d3044e2e1a0c8c4c300520b94270828b0322048455b8b3110022bcc3e9419180522c8426182e50c36190c2758191098605dc4094191851606442908ab71001064630587fe82ef05dc300402985ca00a40c887a505da216c44e820303f21ef442584e10c162adc5988897113212f43ea42ed8f4a064401488370af6219410181f90f8e0bb442843038a76169a176c357021214f20c8c0291066160c014819111390bae5778b4e832315f444f40a1808609b40c68c21026d00a62ff82fb0052147c2b280a1032222542508362832302842b280290a3e13342ff82e50b1e0d5c17582ed0f7e1f1424e84eb0c8218fc5448aab0c9e18bc3d487ab03221962176c0290aca0bac2ff82ed0b2a229a176c057099a0b9424e8acb05d90bae2ca887e8143159401482eb0142205a176c51f03170b9427540a18316147c26682e50141062e2ff851f0b5a062c176858f099a0b9445187bf0f1e1824555830307961c7c209807d07821bda3c7c2e5169e19643f445ad904e0b94266849d09d6) (q (ReplayFast.packedGroup 6 0x4c16f8021019608ba092c0e9180610e416f89f309fe049406a83f9017a1b54216812e824b02f436a80e905be10f421681890d3e27cc60184ff0b5619cc302842d05c20b8c22783f9024a10c41f480a481d3058417080e901cd06ee2a0830281d302f41d280e901aa1b54081c39707421acc368843d0a3103a6211841d01d216441cf40e9878e03a420e82df020606ec1e9837f06e230721e9c48d08fe15142864371883a29fc1b88828837703a41d083c701d2040c16f841d09fe0dfc60e82b7003606ec58281b283770b7c07482e103761acc28083a50da10f1e211816116bd03a60b080e8844b0c7c19c88ee836f030c1bc41ab881e0c220b0c16105be08940d5853113e506ae1d2816081bb03742fa4161891a121c28e81b70356058435843858a1a0dda0b0c487091a14740db82e102c21104115838e82c30e1436a839d090e123428e81b7035605841fc850f082a18d42e583d305be27cc27f8528870b121c246851d036e11fc17082df0d060384592837906ee030c28641b7874606da0ddc5670bad06de243848d0a3a0e9c1c28161072e0e840de86d507f2105431a85e30b9619fc35681bd078e1ac20d5c2e1089230520b0c48d090e14740b081bb037a03543564161891a121c28e80d5036e06f418482e105be0e841af81ab01c2023c263844517f2009400d816105be0b841ae835f06121b5434389570b26274c20089ca8357108436a845b139606240d5445b846616d2210c48d08fe0b7c60e850d06f5104628c8696800f0b7c00389b88807062435243e783121a621e9c1890d290f3e19388f0878307cc4c343b38636232a1d8c4110295001e17089c3000e0c644ec439f906e20d453b42d991a607cc4d0414b8d8e0c2436a814b044906ae33d839d0d49052e0d582ad08fe004c12e81dd0922158c1d8843d05b2052c4c081cd08aa1ad216cc1ab04ba124423f8563033e10b441785a905b219cc53b8605088a0e7a0a5c47f002609740ee816b01aa0b8416f82610ab6260c35786c10c06052c5ab43b1939e26941308988835703540d581b701aa06ac1e686bc83570f4c1d883c103121a9417082df07420d7c1ae808f0cf60e740d583b287830f4c0ddc48d08fe0b7c1d081bb13e50ef65ec87628767123423f82df06ee08761bc821d0a190e7e06a839f05c20b7c2278451072e0d7c09282e105be0e5c1de840087630c243aa439f8d9e0494470430988660eca0ddc4550a1906de0c4869e81ab03541cf831d061206ec00381b6837703541cf8323061206ec189848708fe0b7c21089b4873f0b7c18482e1135d0c2606a8317065e0ca41708007137d06ee06a82e105be157c4e141b785c20b7c0db8a35066a28c20dbc323063a28ea06ac2e1137a004c00d831301aa025416f81b7021206ea0dbc01300360c4c06a8095090e11fc27b8309062611fc24381b709ed0c2607f8537061106de009801b036e03520ddc1bb14720c6452c41bb863e0c5451f41b787620252075c4cd0a69035616f82e1036e03ac189848708fe13dc17082df073e06dc075854701a903ae075832506760cc451a41b7873e06ec1e08547036e0b8416f8403062e0c8c47a43c185c20b7c06a439f873e0f0201ec03d07cd06de17082df036d06ee1e782df05c206ec483831308fe121c27b43cf88fe121c18982e108b60c5c1e7445b85be0b84189848708fe23bc479832309ee23d2218c2e105c616da201c8ef065e23f21e7c32f09ee23f21e0c2e105be0f0447988fb062a24021e0c2e105be0f04190832d14650f0617082df14720c6c52443bd89ea0d7216cc437044b062435041ab89ca01ec1708657164a143c06680ff0bca19ea05ec433031206ac11283a3017a0b6420683b387462a8a16cc1ab0d3e10d4246848705c20b8c220842b01ce0e3c115851c817b06ac0c480bd086a0ef434f428b888210aa112c19f0d3e0ecc212841f08cd06ae17082df0355062617082df044a06240d5c1ab05b20a2c3f38819062a0f3a16cc2e110360c6418a8007104d0a2e16c81ab05c60f04145845908be10aa145c2e108c6001c14543c185c6116c230842a85b306ac17089c308620c5c1e789d283570f0417082df102e26e44d78815063a100c4d94189844a0c4c170801b00260b7c22e8007031226bc4d889b5064e0a1c4614189844a117416c8317031202ac0d585f30c6210543aa4189844a0b6418c845d000e0c4c18b89cd0636232c23a89a70036004c4918037092e2c140c4809312be25bc0b5810f091618c420a86d48917308c546848a892f089416c831908ba001c1d389c68917173453584a505dd11d600d801302f90b66112831305c211744dd8007137e0ccc462801b00260a1a003c313090e11fc1708007137610844e1400788ea0c4c243847f05b2006c009831b062e122c4e589d311a6017c2c589e713ca12942a7864b16c6025404b8ad713c22774080816b12e624fc02c83d5000d122e23a83170626121c23f85910842271223ac313090e11fc16f89b9084226c222ec22505c20b7c218845d0b22118c4d7831d1365118e19483151379117617082df08ba26bc18f89b488bb0c5419589be88630b8416f89b9062a270a1cfc39f05c20b7c218445786662fa2218c43111de0c74478443186520c5c47c439f86620e7a210c54709ed0f1e27480810a5603ec28780cd16bd) (ReplayFast.packedGroup 6 0x6ac24080110032008c24982a1058e04c40af840d0ac6024c365829d0d2201fc340415f8d8a16cc0af844308c9057e36281ab02be0a8c0d8415f851e004400f86c505420b1c0658023035604c400c81c502be0b444ab868b0cf20f4c48b891504be246a150c1c903960a8420e841f05810a861508adf0d890a860d5801100460a8409b8af0851f1b142d9828f0d8a16cc16281c903960b3c150843308d2108c21282c08543008c0d5801102621b142d98ad90902006424981c5080e10342b186cb02ca024c23b829d054219f2167c23f0d890a8603f88cf0d150a760e288b90d7d0a3e2208435087e067c0d580110046124c09b83c903660adc215427384e622fc4ce81f31315091e2448481038e07144ca89a103ea07cc4ec865111a506c60e380190046072c0d881c703960a32051c29d048e03bc0e380110396071400f82a10196067c21b80a3058e2c3c1468a7b03222f6440940a38022007c0658437038e00640e581c5049e0a3414782cf13022f64051809513160ed420b854106ed0b3e1278011038e00640e282cf17b207c40ff8bd2859f071c0e289ef0a9226b2150c1c7038a245c48c81f112350a7612380ef091212040e380110032071414e8917123207d40f98923116a11c420b8651123e24741378920853b03bc1518019038a093c14e82cf054222f2167c1c5038e25fc0fd898b0a92265214ec0ef0546093c0e382cf053a07cc4ce854913410b3e0e38019038a139413982a1854a193214ec0ef0022006415283e6836306c41474247845e091c2478481038e071414e898113de084c4d485410a190a7605680ab01de071c0e28401053a0a8412782cf07d203dc1e0854b0a8a09cc4ea821313150f060e381c507822662167c0ef0022072400c81cb038a02540c683b50d520b3c34d81cd0806202c160440396d224ea167c6a9059d100607780110032024420082d1080601f43d787ad14f5100e0558a8107a510060778011003202440e381c5049e0fa407b808100fa1a341da84f5126d0fa60e381c5117e22f42a08586848f091c35343e781220f9c469424781de071c0088019039607141238763151e0242123c2a5034203bc008801901221a2403e87af14f60b44123422f81de004400c81c5038e2f6404a80ab07d203bc0088019038a071c5ec8095015607c40ff822f13390fa64bf81f9131608be238841706b20dec2a08199045d0f9e0e381c5117e152412743d38d0a02b434443c7888a0c1c26343b7874e0df20dcc0df037103ee25b80fa87630ff4227428388820e8c235422b87fa2ad2052c307014908761418b868333066426884ab0a5e19441a484fb0a3a08741158b24875b15c40a88bea873f130c24e831909d5028e0fc8b38808f028c023800683cb120c14f8251090a11e40f242bd89f6136c0c540f5939224f407a88d0824b0af415b800102490e1626e8229163a07a2003c00714010dc600389e88413001c104430b800e3032181c0070a350b86003851285bf001c5f242d9800e2ee2158c0071621077e00381de848b001c1d641e5800e0792103c0070add02ce00380b2816b001c05a40d7800e035a0ddc007040d062e0038494804f001c013410182022e8a0c4c04d0ced049613a856281cf0494073816103fe204a0a5ca8916c9049e11a8094824b039c41b88270b0a04940b0814b1025049615e8827106e1524092857901ce1614093828f00020adc13b877e824f107426b8419046213dc257837e824b209c41b854901ce000415b82bd03121ed43d881250b0a1f1c13b87c504c2062c26b823109ee1f0425781270f6d062e00087b10f6a07c43d9418981ce000440581fd1025052e130882e81cf09140b081f5106e0b54073854d0b6a112c2be859502c2062c0a58189101e208c10087af00d20bb432f81090fb605ac3108405102d062621184270562212c0dd85f903122212158c423084e0c8c197833b056206ec0c487b8837701a432f8109030e18840dd85e08563211442087b300d60114143418b8b12062a073c24501ce000440781f510150a6e07f85bc848b052c41341eb820a2b820c5c001093e126c41e40e7906e039c29c85a681cf039c0c58882831325b40c441bb8846109c590818987e219aa0b0c0011015052e2c98836824f153c25386610cb613c42e387870a0217ea092c4d3006a13da05fc09f160d02de00380b7017d040e093879a81d3003c15840dd8aa230ba06ac29d0f3d001e00386c6817b15341c64021888e0372003c021000e08cc1f3402188aa001a009c29b0c4d001e0038125072e02f436a80210025021e14d879e800f008409280bd000e03a460186d50742040c222841301a9009616c899480430e94092401b8b22279a003c125074a001c0928397017a1b54009c403087a0092003c2ad002611fc0ed8021090e001c00d83b109ed006e00d801312ce021c0a54007824a004c23f81db09220f342b182ad072e16c427e8161132a001c4d682610d7905862a689e4804b0624208402182c20b5400d80250026008411c81eb048a0494084847f03b6121c46a83b709ed05860928109003600940098021047207ac156801308fe076c097c30b135904960b082e10cae0b7c1bb84ff024a02f436a812f03760fe4171c42d0b862ca2092c125025f123423f82df070a05841708656824b0914092816105c2))))) (q (q (q (ReplayFast.packedGroup 6 0x20c441989f90166036a015c8310056013c01788d100ea270401689d7095e0d3c1a989d112a2278c031899f09ae0efc41582ed00d22f2c4c989c91356025c10680d5075a098418e82950f09018e015802d13ae0d3c4e8802f11a20d4c03a89c100c6133c1068295027e0c12016c02f11a200b41a6807501a201e45ac899e80f301e433840d180f2264c01788d1005a00ac027806503ea03fc4cf8091031a000a03cc02d062601d44e084c3005e23441a889d100f225c4090861b0c860d344e480d108e6276a03cc4bb005e2344015804f106220cc0888067030a076c0ee898f03762f5203ac02f11a20fd41a0802d13ad00be015807513ae00bc4c9894f135620c4027807912e20f4404ac1f7133d01e6015807513ae0d3c4e8802f1326253c4d5817f00f620c409e819b03ee267c0c4806f00f100be015807513ae12bc027802f10922702017c02f005601d44eb834f13a201ec19281f303fa267c4d58af909ae2a7449e894912e203d40ba833f07a501d6016802b05e208044c987bb020101ce55b89de805b00ac03989ab005a264c10081f511a20bb44cf402d89761eea015c02b13ae00b44d5807500e707fc0394075805a26ac03a802b13ae0d441cf407387ba264a019c4c302f62702016c0750056275c4b08831106602544cf821111a209cc016899300a212ec10b8403051e18740ed89c100de01cc4928215064e24f44b8838501e205b40194273812a267c03a821111a200ac10089d6842301141a881931525025601589d70ce212ec03a802b13ae07ec55888d080eb00ac4eb883100ea234404a89c10422264c20181fb133d084601589d700ea070e10088d082f71314260899f13be01dc53e409580ea234401589d7012a040610189aa812b00ac4eb84c312c2274403a88d1067620c4100899300a2185c0fd8971133e01cc147407593a204044c98095138200ac4eb84c30386127c0ff89ab02f6186c32184eb03ea267c55b89df0a4a21a403a417b8056275c2618045024225c459a85f1069a03fc069c9c9000a24f204ac101132600ac4eb8045068205ec04a81ff13550256035809501fe025c0fa899f156e2ef433580d304e5070e022802b13ae0c4c1918335138227240bdc06b050d04064e8802b13ae04041918335138202844e4410193a204044e0834107b9040641d89db097601140ee825d03b6084401589d70932130c08089c90a4e05ec4d5809b13c60bf4226417b8a4e130c24c84eb0c8218fc3228aab15f600144ef893d034e07e44cf41018056275c26184bb0c3a24940228961069a0424080853d012a24f44cf8067038609f44b8407593b60dac4e440339256277a015c01b053a24f4257896113a200ac46883f5008a0d4c31b89c113be0b7402e84c900ea0db44158109124a267c04a8033013e070c0338971052a043c2df407587ea12bc1a98b2e8057274414e8961005a05ec03a893d095e0cdc2a5836d0696192c4fd892513be2704192802a866f24f403d89c901ea0cdc1e989c113f615244f343d380a602142e78aab0bda24ac4cf8ae313bd01d64b089d102f600b414e893d00a601ec1e9897100ea01cc4e0899f064a104c07a8ae6882712bc1b6834b0c96249401589de87a725844e8817b005a0a7403d813d032a274403c8993067e07cc4cf433f927a014c03d84d700ee25244e0829501ea0c942ea407980f6274449e81e1124a03c419f807907e60a5426b86e11292042a14ec3d30016019403788d1133e104c14e89928843006c4e843d39062108c4c983d3133e014421088d1053b1aac614883103ee0a744d5433f867e0f72211c41315f2267a209c4130843019407f8416882707cc46843e98b16278a1cfc20311a1000e55b89df098226ac0ff89931076276c29083e906a20d1c1ab89b713822724001839e87d307fc4c9883b13b60c4c55b89df068a187c43482110c8219141f4434593a2139418989b7068a27041ae84c3021205c44cf8ab713be104c4d581ff132620ec4ed88690c8218fc5448aab0c0e04844b0819112e1104e55b89df0986104c02089610c0e1824555812115e625c449e82270439104e2dc85f102d618044b8441180d2010c1474171898607d40fc89931356010c41d85f113b625c409086010c2a05c4544896105ca09b449282190b890d161898345139210444cf84c503ea07e44c989ab1076026c4ed810d13c51046035849d156e277c29284c1060213ac49286410c7e193454485fd0c0e14444b084f9031a276c4d580cf080b07fc4c942598ad60964148405f8b3a017c2d14165801e002c0b24141821e05bc0a0409381262b42185c29f061504962d28124833314c40cc4403800219b20c4c001031110061618b2285df00ec17743e989321d921f3c32b08ad0f4e000895887a300044a24191808206421e0c35b163d001618f8004877f000437743b58962309a1c4c50716fd0ba60d08bbe859f00ec174420985c20822150c21b07110a760008940851f00044a142838ce2267a139c18703260fc20d8c2a51751059e0e381c504e6164c1de415f838e07240e5880d101e0b02098c2d51341024e2f986310455020e16481cb038a09dc1e8827480ff10cc14140238d8a16cc03f81670d8a01fc04981ab0d22008c00881310902124c2b180830d95024e1df846c8107004400c83130106025c14e407f8d8a) (ReplayFast.packedGroup 6 0xb4001802b136e006c4eb849d1062005453e89df098214841478049124a022c17240038036275c4d58003073d005600d89d7005626dc4188833002a002c037806900ee24f446889c1040626ac10b803104320854492838500720b92018c21703ae076c133847908f6088c0f4820f163900b601589b70036275c24e802d11a200c40178767106620c400d89d7040626ac0fd899f0402264c00689db0a42279c4ef8a7d04522bd400582490502085c499400d896a086c42181d9001a002c135826703da088c241820f163a079a017c01b0066275a016c02f138200b44cf801b13ae00ac4db803d132607fc4d58ab70832277c492803f13a2064c595865f006d00fe016899f0036275c01e899303fe26ac1768961156e277c01789c1098600ac4db86070c122aac0908af312e20a6c49e403d805e2704016899f0a7a010c00d89d7005626dc55b84190ca604244ef8925006f24f44e48525005100be016899f0cd60f2c2718bbd00d2071c01589b70036275c24e841916622c0c441893d070e00244e8802f12c200dc021899303fe26ac4b6897100b2090a01bc069038e2a4c013815104ae046a017c041041a009c08a83f08013106444183871606138c598893d0cd601a40e3801b13ae2c7c1f1896112e2043c02c800913560f8412b802700861012004c419124a027c01589b7006e0b6c418841115c2264c07781c1001100b600d89d7005626dc262802d132607e44d5809b1076278c4ed802f1382028408689c8805f00ac4db802d1326006c4eb883b13b600bc49282e50c122aac02181f913562cd44b884c5024227445708b2b0212034a017c02d1326006c4eb81f9135600ac4db802f03d604144e0817113a100ee41d89da805f041449c402d803607d44eb401b805a267c00d8993005e07c44d5401b807a27442cb801a807302bc4ef401b8072234401e89d1125225c401f8961021e00ac4db803b003626ac0b7826307d100fe01c88d1007a2744494835b154e006c016894f031e0a4c04c823f0f1100f601c88d1007a270455381c5003600b44cf802b136e0fe40298961129e263401f89e307960fcc25281cf00ce04440c88615016a2a2402b405380ba006c01589b700a626ac4f184a50cde0f2c02a40538072234401e89c1003600b44cf802b136e026c02940578112249202ac03911a200b44cf803d1382006c01589b7007e258402e805385d6278a01fc9ab005a267c01c88d1007a27042678aa7076a0b2400d883302ee25c44128ab31676029a01ec3b5154e12c40e28a6509aa0d2427b8bf30411006e01c88d1005626dc189801b13a20ca418b89c91382135401e899309620eec49c403d8072234401589b70036274418b89c10652272443789250626135439089db042604243288471095a01044f1896104ca00f201cc079012a00b601f88d100a6264c03980531326015401f88d1005a258454e80570b1a25c430789e3021e179c01c405380a600fc4688af903c224f4078892480a7018c02a803f11a200ac4db802d12c200ec26b8af9127a014c03a85d10ba62a2454b8057135607f44c98b7b06260d541a189d113820fec4958971179e277a03ac02b136e0214189833116f627444c9859700e707f44d54063805a258401589b7007e23444e4832d00c6015401d8af9127a014c04282cf0ba1018e57c80f480ab00fc468802d12c205e40b689ab153a25c201fc02b136e00b44b0803b09ae20c41df8bcb132600fc4928af9127a027c02a89c901e62adc4ef80630162084c4ed823106260d2405f89c080c712a42ed85d90c8e1834291894b13b60c4c118405586b21c844ed821306b200ac4db865f054a26ac12f803c807f01a402a8af9007d01561ac8106807f24f401f806909ae2f2c01689c900aa018c4e08a650692025c152866480c725c402c802b136e20c41df8993095201a4016896105f60c5403989d106b605f4031809680e70a541214063805a25840cb806307d1015601f802b136e20c41df89930952135c5e58069005a258455289c1062a01545b54063805626dc18a8b4f00ab18245558af300e500b626b81c7106220cc01683cb00aa23441e080691796010453289d115360a54088818503220a2401380d704160b0405481ad0cd1015603a89c9005626dc418807b00620cb4031897100aa02744c9894f031226344d5806f13c605cc07a8428813b07f403cc02f1355018e26b806280eb00b426b807511a202741aa834300f2274204ec42100ea234401683cb0cd6135c03cc29500c72a740318b9880eb00b41e583c106b229944e8820d0529015e01589b70b2e16344e88ae913c500b6016802f8b26279a016c4d7135600b44688af9127a015c4e480f5005e00ac4db832d00a600c44418b99138225c40b985d480af015c01688d11356135c0fe8b7b1325018e01789aa80af00b446889ab00ae2704017888280bb16144f34057862600ac4db802d11a200c44d584d705f6015c02e8391173225c40b9806301ea1752031c35503360fcc389405d935600b4468802f906220cc0fe8993009a1aac614826914dd00b60e3806900822a6c016820d022206441898349004e03bc06c89c1013a24f402e8afd05fd00b626b8bcb10620efc4c989710f3e0a44016831306922704030802b136e0bfc0a58614805b01040e3806909ae2f2c12b80270572)) (q (ReplayFast.packedGroup 6 0xa601482370edd010e20483a5088a0c1c27a8c3306ba01a460d40298de601842058028806b00d402183190765010e4df8333118900d64d789b5064e230a014c08b0cc601840b5844508aa02b40148c3307e60fbc05b83c513a625cc4e180350272065c2c089d90646130c3004035818e013c5d94029811602b4331806102d6111422a83cb060e0c3c0738029006a274c0218b4301a215a405b89dd011a0dbc1ba89cb13720e6c2518602811b249c046893f07061f744e580f7024e234a046c0f111a6049c12640438272028c5d18194806b02840304029815a031c04685710ad202dc04a804f124e24fc1bd80f111a600d40218bcb005102860df824c812b02dc063838307160dec1c482f7004502360638445017e0fc404a83c305ee02dc011837d07020e22045c061029e051c046808b01460394126408d80c2198c06a80a107420bcc046835e814301840a68663018e249c06a89c3106e20d44e98151088a02841f2842b01a626e418b8748814301840a6866301aa270c2228c3313a6054406b88d3030e0284054805e81af0c943a440d5829e051c1f58307061a035404580a301ca0e0c4e5839b073a1dca06ac0c7124e028446980f101ee24fc1c189ca8143061c05040d386d201145c489ca81a3068c6024095817e0fc41bf83c3016d013e022804f0329018622a844b026a035c030844b0b6a0e844e5839d0f39018622a81350896035c04a8455026a112c1e580d10ae2000c2da8963008e0e6c4e580d312e6043c06a89c300c203ac30c827f0285025622a81350896025406bc0c50b6a258a04ac0e708aa04d42258445079603442da80c11396258c41a804701a625cc06a89c3012a279c2bf83d913b210ac18c83691371025603080eb0c3209fc0a0809481ab20d407383d707060dbc49f892701e22f02069c83501ce0f8c1ed89c306d226e418d8bc081a3112c2da80cb84aa274a05dcac716b5028e05180bb003d031637186df023e1bc2060c39b073a1e8a05fc41b0ea102e60e982b30a1102de28585070045028e051801e80f701ec02d40b581f61052059c00117a902c648183e7079e28c2057c4ef09e6008a056c30d0ada0fca054c4790ac5028e0dd80a8814316742d084ad09ed027e04e82c104b6154c23e84851866166c20484f6813b109c2ee80e681370f0c2ab409782a20352045c14f0115009e013803f09e20ea204ac2af1359023e18783f28117051c00f40898336065c0208ba2802f005c1884085853e1e7a02fc59d00be02e42d1408380660e84179808d06cd001e22480c5000d01ee1018c1880e701cc17c407981ce18f203bc775037a1d4a03ac25115d501ce00783c8801b111c00689ea80df0b1c3168449000f001c2fa406985e200e2003c0e3000d0036006813a80cf16c42004063811e042a02ec07d0532060a02dca2d121607dc50c405987462ae2003c449086e00b453c82b70276001c0d9405788820e8c1c640478f061c7c08f8738806b134c01a8650801b00340234055801a0af2029c00d03c9012600680b6800f0034003403f801a082201ec00d061500ee0068302807300341704037801a0b7a019c00d05b100c600682e8805f0034158402d801a077a013c00d048900960068206804700340c5401f801a009a00dc3990a3100561d380c11789003600d800d091e120400f8025020a008c11f82d30a1a00541db4023801a00940828023005a00ba011c01b003e0094011802f801a009400d801f020a123c240850d128e16d2011c00d01fe042424784890902124c0e582350a3a16d40958371004500b60e481c5056a016a012c167003f00340e381c5048e007c0e381c5004a003400d8489090203fc01684f706a60d244ba402d838e0714014c99513b207d44d0401f820a009200dc00d047a1ae200cc43d0021005620e841f14f500461ce8518801b003436285b1038a26540e389a100220064012824703ea272c4ec8471082e270c13789b8801b0034340801b08aa005200dc00d0d92006c00f82330d75007e00686a30d02004400f80cb0d6e02b43e687cf14f5006e00686c90d020b1400ac0a30d85003600680150052006c2da80230d3a020c2ca83088057046421540298d0201fc3aa839d048e272a00dc455002b093c006c00d058a004400f82c701960b4c1688681135a08bc493400d801a29ec41b82d502be05840f88812801b07140af883510120b540f8881080130a241604005838a009c10581bb0e4a2a82001c02b136e006c4eb800306260c641958333065e27044e488d113a200240508282800700b400d89d7005600144ed800313be003446880290a4a27241ab8344801b00544cf801b13ae20c44198203040226ac0068992805300144ed8015133e00b400d89d7005626dc034802f132607fc4d58345068e0d5c0c989c113921934492894b0052182449e8aab044e2c4c10e806112e100be002803a802b006c00a89d68007006c4eb8003133e00560fd81f511a220ec4c940038036275c41888330006003455b81c313250016016802b136e006c4eb849d002a267c0fd81f503f223444c989ab068a010c0c9834706ae18e44e089c9127a149c00280290c2a2494544821912b60bbc1368960802b00b401589b70036275c24e8003002a00bc4c9820111a20d140348ab7032619341ab89df124a27242908300802b) (ReplayFast.packedGroup 6 0xd4031801b023a011c53687288037158421e825d00660aa4161806317fe09ec12981d5005e0f1c00d8748806b2fcc031825d006610b401d8c1b009e00d2034c0270ea5019e07083c680c709740de803280bf009c31885cd00b71d5c173873e806b00d422740538a5a0b9a027c74f07fe1c1201ec42f0e6500ce00287428063010c0184023804618c2004c39d0ef100160028039000a00f43b786ed00ce1de4004842f169a01dc21d839d08a218c402982a7058605a457584ff0572013c0194009879a1cca002caa90ed61dbc02d82c3000a1b7438a842d087a0e7403786fd08a218c4011870e800b1bb403782c300c6002400e83fd00be18c431985ef000a008c3b6400587fa0014398406380c21de4539875880c31cd400c872c80bf10541ce873504561dea02dc76f00ce1daa02ac70d14e61c8a029c0670495003621b8b0f001a06d2028c04304a901261cd863a808f114c173403981be11245a881b9028a05241d3838f00920e4c01c8b40807b29a43b440398756018a013c43b076100960478136800b0a7c1288ba5059206845d380250f3e054c0ac813d0c4e01f40c0811d161a09d409281d1000a029a011c29f00e9007e2b8819f05960a7c029825117e6021401c8aed0046055c01e8bff1826007c13b820b004d00de1ce863a806b2a0c17340318e220ffc3b8402d8e460ffc3d14029852e01ea007c3df001d009e13880b2803b002403b4013868227da007cacf00a9002600e82330dda0074119801d00120b140078ad903dd003e004801d058a2b6400e8027002600242cb8bbb003a009c0048013005209042048445081602642bf8597058a04bc10d821504322dec614866706fe0c34007841f013d00a6013840b081200240098597013200da009c01d00120b1456c8027081610240048013013207bc01a4013804e102c204801d01320a8c00481ef0025009e0168029004e111400e800900620c1c2778c33008e0e841e380b700a20d4c0328ac706f501461d08009006f04bc10c8036808f07bc5cc8571010e01a2018c02d0052009c00e82410012017c256857709ee01c418684d109ae106c0d7808d17b604bc10d8bb6804f111400e82a305520ab42c68581004e026c00e800908aa0b1441a8ba7015e00c2020c9ef008207e432a4041931607c44ce4029801200a42d08571167a26b44ec81f9134100d602d807b11da07ec5074029888a00741518b3d00520c1c61982ad055200b4004806118360e841e380b701160d9403280ba805300741568009005100b600e8009058a0b5c00e82a3006a111c09d815513d60aa40d082c5005a17c402283071866096c5d380af00a100b600e82a9054600d4223813b02aa27ac00482c5005900de469892701ee272a016c44703420c1c0168c3304b62e9c057806106c60bd40114035803a11540048b4d055200c604c813511a6258c040804680530264009c13113b207ec4694009803a08cc00e85b1001210242ca85910026102c04c80350af60fe41628445005200c406680b501f2259c5eb82850156086c1ee81ef176600da01ac3970542259a018c445081206941ca8acf05f200d43a74029888a002420485950b22004c2058099001603b45eb8a7d11060e52009c9eb001210242c88595081602640ad8b3317ad002600e8233002600c4032800900522d345638c1b074201041a9819906f5010600e82d5005206c459e80090b622d341d08041073a1d5a020c9c7134607e44cc4029802600c4032801d05aa00241628c37012203b402280410342056c01480518252306a014c5850af213cc277827b00522a1a018c01300120c1c2228c3318360e845da836505e615e42778a870246027405b841b078a01b401880ba80270f1c004c01d046600742d88455012a00245a682ad03622f6c59e80c100262d345ed80ed0fba0b140448c35033a0ef45e68b5d016604e2009c1b1167a268c46381f71331002604c809501ce00742d882c505aa030404b838300a2004c10f8b3d045a002457f401381da2f5c1de857918520fcc0098bfc80a311145f3815b0276038c59e8155003e2f5c1de80c70af2086c0288bb307d9025e04c89a3118e0a840fe8986812b02545a68742812b026400e85b105aa025404b85bb088a0e5444184d516f60ef204bcacf0a65025600e82d5013211145eb8b3d11062bfc1ca815d14f9023e0d1811280e316742d084ad00e10236563806d011d022e20d8307014a2a1c592857117f901c622285a107da2a1c18684f680d315c42ce85a1095a158c24280dd1732096201cc1e302ba18a201bcbd712ce220c000821500120fda014c3c30aaa2e9c01140278aaa0fb41f8830f022d00760148027003a06f441b883514e21d1a013c24d00522fcc00e80390086074c2788027081602644ca89d90402234a013c01d0052022c15580ca803b198c11b80290cc601a400e807117e6102c0138045012a00e40a68479006d01a633180430cc601a4014404f859229d201fc2510ae20a7c04b879f04f2307c3344039888a00fc01c830d009d022e0508bf3011a022a050c56109e2168a04ac2ab088a010c1d2802705f2299c60080b8811b15b401f408b8b3a16842b084ed007d009e5f98445004e145418680bc80d3026400e403797e601a401382f7006d01a6056803e80c3121423c856d0ac61662027c3a50719))) (q (q (ReplayFast.packedGroup 6 0x297452680231209012600d8046802f007c006804b05f211f423c80170791011e529801511fd00162378004801b0034002404380b20012020c07f000900fe5968004807b1164002403b880e001201cc441000900de2d78004806b110c002403187460012017c5b30009009e2198004803f251c0024011881a0012007c56b185d0006000800f004e00944754001943e23a40008a26801f239c00a8a20800f001403f8035000a00741dc8433000e003c54a8ac5128e101c20680310b920044005831100ad003e01a8005003a0ee400380fd020a2cb401b800f045200bc2ca801e806f001422083b901fa0e3c082801d08660ddc19e84070b2a1644335812c806b001422083b900fe150c29c894701fa0e4a019c7170ef900c62068b00805f187c2ef80cf151500b626d813280030ccc0004027865a0002012c32b0001008e193800080430c84000401b863e000200ac339000100261b0800900031e5c00085b300fe0002006c4330515002600a80b107ce0892003c005075e00240038005003a2aa400d8235004212cc0064021881a101c17c807f001603a42ca857b0526220c53e8056803f164446a4007846a0e9c5a480c3003a001c03f89470b2a086c2c88040803b0c24002401b8356001200cc40f000900560588015065a0c5447e401591ea0c8451a400f8746110402c800f0725004623c87de800300043d0400d8186251a004c433036d001e0008792800b1d54000c005037a000400c8005046e000400c800504661d1c00280010032081411982c9089616d441a8837157d00060038aa900021d12003c007000a08ec0008780800f0004002843d0de21e0401782330eb5000600380090002009c002800d00ce0084027400d87fa2aa43a940078062000600480070002003400880770036004400e843d000a007c11d8014803f1c340248517008d006e0048007000200340088077003a10bc21e800500aa2b442f9863108a20e740168c170ead00461e58011000a112c11d8102802310f401283cb000a112c1198102801b00040048007000a003400e80230dbe2b442fb8675153e1bac28086fa801b0ff436f4001887a001c0048001001a004400e80770036010c00f83ff0e71007e00087008037000400f872e8023000400d400d80021b8a003c007001a0014008878a804b0ff43868723006e1b7a00dc3fd0e010026004843d003610bc22786310be62b44018401b800a002411c843d0012009c216801b089d00361198004801300142168009087a113c31885f3001a2b4438c800704661e2a00dc00100a61bfa004c001085a001421e844f0c6217cc0068ad1035200240628b7d0e1a08cc38d400980120014008cb9b0e990036000843d000a1cdc37182330e5e08ec00f4009800a08cc003400180b600240198001000a08ec0008505087a002400d802507fa01dc00e800d0eae004439f40258012000421e842d089e18cc2f7801b086e2c3c08e805c80370004282800900360ff403b800d0dc9006e0008505000a1bec171850104661baa00ac3fd00ee05ac0284001800200145d8874c8003002421e801501de00041fe801d00761e72000c43d05c613fc00a8009003605ac002879d00221d7c166820501922e84110804d0002009200ac009002a1bcc0b58005089600f4081401585c613fc00a82e30dea140401a40098012001411d80390e3500260048039087a115402f80610e0e003401f807680c3002401c843d08aa0044386405f8e3a0044384405b837a001201ec06704a900260048031804e2aa4382400980721b7a002c743000a002402f805b02d6018403b803d087a018c56885f30c6200c4227406380be1cca030c05b00be018a02dc0090e22001c120876e80131d0c21e805b00be2aa40348743000a00f4031801d001218c42f98ad100c10026004845080d31d0c55486ec80c71d0c00280930e65017e3a1806f0edd016e3a1871114d21db2029c6310be62b4439b404798361c7a01fc43b0e1a0044391403b80221d7a01cc455000d00d622a86e68067006c3a24027800e08fc01c874c801b0b1c006401b82d6006a003c027000e1cfa017c0110f0d009e0138033058e001c01785b115b21d2a017c0270066001c00c8745005e0b1c3ab839d00a613a40e6874f159a00d2017c007005e1b92019c02f004e001c372842d0e5200cc5a588e30be6156431884fd087a11441cd874e806b0e844c340338e521d5c21e8036805f009c00382390e85009e3a68007800e00bc0198a690eba10f431d8a85006e0e6c1fc878d004e1e52019c1bd00721bb2017c1bd0e65009e27a8082803309740198019079a006a011c23b0de5006600c81bd0dca08e43a6401f80221cea00cc1bd0e7e06f400f823b004600643954023885a292c2fb8675003e08ec0de805a803f06f43a6401b803609740198237003609740198233089616d45d6801b04ba00cc11980630e8d006e013801b04ba08ec019401b804e008c00d850500c6007c38180190db1007e00d8063085a007c02f8076803f1414031825d0066007c39e843d00221b9200dc01b004f018c3a6401b8036008e03187568037018c38282c300c610b400d8035005e1d043938023004d00be216802e806b006c031843d007600d439f403b8586158401f401b80c610b400d873d005f0b9c339860500d1006e031873f087a) (ReplayFast.packedGroup 3 0x7c0058b0101ce005a00fc03b0022009c1888b41090a11e401f807300f1003e00883dd00320afc15a82bb04ea00340198810801b00bc020400580760014016800d1632003c2ca8020801f039c002802d001a003c0138039008601b4015400f801a001c011800501ce00b4020803d0086007c0368b75034e0dcc00781188057012c17c883908fa00aa002c00d000a259456a87f3007e04640138078804700ec011800d00320594580801e8047003402582f908fa0464073803b008e2bdc01a8022808f0684011400d800e2af400483e309be2b5433588210232039c00640238032058a010c023008e0124010890a8047)) (q (ReplayFast.packedGroup 2 0x14004866b0002003401488d5006e0a841274005800a01ac0328042800b00640088005000e2f7a002c02706f2000e0188019000e00ec03b8011001601042c8857b000a000c00783d5137626fc00a88c5008a132c021400f92d225bc00d896a8017004401d80190cd6002c15d8b61051a003a005c03b0022) (q (ReplayFast.packedGroup 1 0x16542cb80110076000c4e589d9004a00544dc801311a5000e01880010b2a165c00889cb13b2006c4e14001806200042c880408003001c008803b0006) (ReplayFast.packedGroup 0 0xe80310002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17889 : (runProg 6 (evenMask 217) (s17889,get4 s17889 0) p17889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h31 h42 h62 h63 h64 h80 h84 h88 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s17889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6280,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1005 20),Z7533,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R (R Z2263 u42 42) u60 60),Z3501⟩,⟨⟨(R u20 Z160 20),Z6572,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1388,(R u113 Z2510 113),(R (R Z4022 u42 42) u106 106)⟩,⟨⟨Z386,Z6856,Z386,Z386⟩,(R Z1788 u39 39),(R u62 Z2749 62),(R (R Z4914 u42 42) u106 106)⟩,⟨⟨(R Z587 u16 16),(R (R Z7400 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u103 Z2009 103),(R u124 Z3087 124),(R (R (R Z5601 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z6322 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z7691,Z1146,Z1146⟩,(R u109 Z2318 109),Z3690⟩,⟨⟨(R u1 Z207 1),Z6660,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1445,(R u49 Z2527 49),(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R Z481 u42 42),(R (R Z6938 u16 16) u80 80),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1825,Z2841,(R (R Z5036 u42 42) u106 106)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u103 (R u102 Z2057 102) 103),(R u124 Z3103 124),(R (R Z5769 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1242 88),(R Z7753 u64 64),(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u109 (R u103 Z2410 103) 109),Z3794⟩,⟨⟨(R u102 Z288 102),(R (R Z6782 u16 16) u80 80),(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R u93 Z1499 93) u95 95),(R u49 Z2576 49),(R (R (R Z4488 u27 27) u42 42) u106 106)⟩,⟨⟨(R Z536 u27 27),Z7082,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1848,(R u88 Z2879 88),(R Z5216 u15 15)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7459 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2076,Z3324,Z6012⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6520,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,(R Z7826 u64 64),Z1322,Z1322⟩,Z2475,Z3854⟩,⟨⟨(R u103 Z336 103),Z6811,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2616 113),Z4745⟩,⟨⟨Z560,(R (R Z7200 u16 16) u80 80),Z560,Z560⟩,Z1867,(R u124 Z2987 124),(R (R Z5466 u42 42) u106 106)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,Z2223,Z3385,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6294 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R Z7560 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u124 Z2276 124),Z3632⟩,⟨⟨Z178,Z6580,Z178,Z178⟩,Z1400,(R u113 Z2514 113),Z4062⟩,⟨⟨(R u88 Z398 88),(R Z6868 u64 64),(R u88 Z398 88),(R u88 Z398 88)⟩,(R u103 Z1797 103),Z2773,(R Z4955 u32 32)⟩,⟨⟨Z600,(R (R Z7404 u16 16) u80 80),Z600,Z600⟩,(R u103 Z2021 103),(R u124 Z3091 124),(R (R Z5653 u27 27) u32 32)⟩⟩,⟨⟨⟨Z35,(R (R Z6332 u16 16) u80 80),Z35,Z35⟩,⟨(R u88 Z1181 88),(R Z7711 u64 64),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u109 Z2324 109),Z3730⟩,⟨⟨(R Z244 u101 101),Z6676,(R Z244 u101 101),(R Z244 u101 101)⟩,(R u124 Z1452 124),(R u49 Z2532 49),(R Z4213 u15 15)⟩,⟨⟨Z496,Z6949,Z496,Z496⟩,Z1829,(R (R Z2864 u24 24) u64 64),(R (R (R Z5066 u15 15) u42 42) u106 106)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u30 30),(R (R Z7439 u16 16) u80 80),(R (R (R Z694 u13 13) u16 16) u30 30),(R (R (R Z694 u13 13) u16 16) u30 30)⟩,(R u103 Z2062 103),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),Z5964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z7769,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,(R u109 (R u103 Z2423 103) 109),Z3818⟩,⟨⟨(R u102 Z293 102),(R (R Z6786 u16 16) u80 80),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u93 Z1531 93),(R u49 Z2587 49),(R Z4538 u32 32)⟩,⟨⟨Z543,Z7088,Z543,Z543⟩,Z1854,(R u88 Z2884 88),(R (R Z5248 u15 15) u27 27)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7466 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2133 u106 106),Z3331,(R Z6028 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6534,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1341,(R Z2484 u80 80),Z3861⟩,⟨⟨(R u103 Z345 103),Z6831,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1734 u38 38) u42 42),(R u20 Z2647 20),Z4803⟩,⟨⟨Z564,(R (R Z7298 u16 16) u80 80),Z564,Z564⟩,(R u102 Z1961 102),(R u124 Z3028 124),(R (R Z5509 u23 23) u27 27)⟩,⟨⟨(R Z984 u84 84),Z7490,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2234,Z3422,Z6212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6306 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z7596 u64 64),Z1095,Z1095⟩,(R u124 Z2288 124),Z3639⟩,⟨⟨(R Z188 u84 84),Z6608,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1409 u95 95),(R u113 Z2518 113),(R (R Z4094 u42 42) u106 106)⟩,⟨⟨(R u65 Z434 65),(R (R Z6886 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1815,(R (R Z2810 u23 23) u39 39),(R (R (R Z4972 u23 23) u42 42) u106 106)⟩,⟨⟨Z607,(R (R Z7408 u16 16) u80 80),Z607,Z607⟩,(R u103 (R Z2026 u101 101) 103),(R u124 Z3095 124),(R (R (R Z5687 u27 27) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6342 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1200 u95 95),Z7733,(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u62 (R u45 Z2339 45) 62),Z3759⟩,⟨⟨(R Z270 u38 38),(R Z6700 u64 64),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u93 Z1485 93),(R u113 Z2552 113),(R Z4240 u15 15)⟩,⟨⟨Z506,(R Z7000 u64 64),Z506,Z506⟩,Z1833,(R u88 Z2870 88),(R (R Z5103 u23 23) u27 27)⟩,⟨⟨(R Z719 u80 80),(R (R Z7445 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u103 Z2066 103),(R u124 Z3308 124),Z5976⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6444,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z7781 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2459 u16 16) u64 64),Z3829⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R Z6791 u16 16) u80 80),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u88 Z1643 88),(R u113 Z2602 113),Z4576⟩,⟨⟨Z548,(R Z7094 u64 64),Z548,Z548⟩,Z1859,(R u113 Z2921 113),(R Z5271 u15 15)⟩,⟨⟨Z926,(R (R Z7472 u16 16) u80 80),Z926,Z926⟩,Z2198,Z3352,(R Z6100 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6544,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1350,(R u49 Z2490 49),Z3875⟩,⟨⟨Z354,Z6840,Z354,Z354⟩,(R u102 Z1750 102),(R u124 Z2665 124),(R (R Z4831 u42 42) u106 106)⟩,⟨⟨Z569,(R (R Z7305 u16 16) u80 80),Z569,Z569⟩,(R u102 Z1966 102),(R u124 Z3035 124),(R (R (R Z5544 u23 23) u42 42) u106 106)⟩,⟨⟨(R u20 Z991 20),(R Z7500 u64 64),(R u20 Z991 20),(R u20 Z991 20)⟩,Z2238,Z3451,(R Z6232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6314 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),(R Z7622 u64 64),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 Z2313 109),Z3647⟩,⟨⟨(R Z192 u84 84),Z6640,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u20 Z1427 20),(R u49 Z2523 49),(R Z4136 u23 23)⟩,⟨⟨(R u65 Z447 65),(R (R Z6933 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1821,(R u103 Z2829 103),(R (R (R Z4995 u27 27) u42 42) u106 106)⟩,⟨⟨Z615,(R (R Z7415 u16 16) u80 80),Z615,Z615⟩,Z2047,(R u124 Z3099 124),(R (R (R Z5732 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6366,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1235 88),Z7741,(R u88 Z1235 88),(R u88 Z1235 88)⟩,Z2382,Z3763⟩,⟨⟨(R u102 Z282 102),(R (R Z6749 u16 16) u80 80),(R u102 Z282 102),(R u102 Z282 102)⟩,(R u93 Z1493 93),(R u113 Z2557 113),(R (R (R Z4394 u23 23) u42 42) u106 106)⟩,⟨⟨(R Z510 u106 106),(R (R Z7074 u16 16) u80 80),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1837,(R u88 Z2875 88),(R (R Z5150 u42 42) u106 106)⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,(R u102 Z2071 102),Z3318,Z5996⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6504,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),Z7797,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2467,Z3848⟩,⟨⟨Z329,Z6799,Z329,Z329⟩,Z1659,(R u113 Z2612 113),(R Z4734 u15 15)⟩,⟨⟨Z555,(R (R Z7188 u16 16) u80 80),Z555,Z555⟩,Z1863,Z2946,(R (R (R Z5424 u23 23) u42 42) u106 106)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2218,Z3375,(R (R Z6174 u16 16) u80 80)⟩⟩,⟨⟨⟨Z139,Z6556,Z139,Z139⟩,Z1356,(R u113 Z2506 113),Z3974⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6848,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R Z1762 u106 106),(R u49 Z2682 49),Z4862⟩,⟨⟨Z579,(R Z7319 u64 64),Z579,Z579⟩,(R u102 (R Z1972 u101 101) 102),(R u124 Z3083 124),(R (R (R Z5568 u23 23) u42 42) u106 106)⟩,⟨⟨(R u20 Z998 20),Z7524,(R u20 Z998 20),(R u20 Z998 20)⟩,Z2242,Z3488,Z6256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6284,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1009 20),(R Z7538 u64 64),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R (R Z2266 u42 42) u60 60),Z3506⟩,⟨⟨(R u20 Z161 20),Z6574,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1394,(R u113 Z2511 113),(R (R Z4024 u42 42) u106 106)⟩,⟨⟨(R u88 Z389 88),Z6857,(R u88 Z389 88),(R u88 Z389 88)⟩,Z1789,(R Z2757 u38 38),(R Z4922 u15 15)⟩,⟨⟨(R Z591 u16 16),(R (R Z7401 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u103 Z2010 103),(R u124 Z3088 124),(R (R Z5610 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6324 u16 16) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1175 88),(R Z7696 u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u109 Z2320 109),Z3725⟩,⟨⟨(R u65 Z221 65),Z6664,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u124 Z1446 124),(R u49 Z2528 49),Z4174⟩,⟨⟨(R Z483 u42 42),(R (R Z6940 u16 16) u80 80),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1826,Z2843,(R (R Z5038 u42 42) u106 106)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7436 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 (R u102 Z2058 102) 103),(R u124 Z3104 124),(R (R Z5770 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6414,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1243 88),(R Z7762 u64 64),(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u109 Z2412 109),Z3799⟩,⟨⟨(R u102 Z289 102),(R (R Z6783 u16 16) u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u93 Z1527 93),(R u49 Z2578 49),(R Z4498 u27 27)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z7084,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,Z1850,(R u88 Z2881 88),(R (R (R (R Z5228 u15 15) u23 23) u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2121 109),Z3326,Z6016⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6524,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,(R Z7831 u64 64),Z1323,Z1323⟩,Z2478,Z3855⟩,⟨⟨(R u103 Z341 103),Z6812,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2617 113),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨Z561,(R (R (R Z7201 u16 16) u64 64) u80 80),Z561,Z561⟩,Z1868,(R (R Z2997 u106 106) u126 126),(R (R Z5488 u42 42) u106 106)⟩,⟨⟨Z979,(R (R Z7486 u16 16) u80 80),Z979,Z979⟩,Z2224,Z3395,Z6192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6296 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R Z7563 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u124 Z2278 124),Z3633⟩,⟨⟨Z180,Z6588,Z180,Z180⟩,Z1406,(R u113 Z2515 113),Z4070⟩,⟨⟨(R Z401 u80 80),(R Z6873 u64 64),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u103 Z1798 103),(R u102 Z2779 102),Z4956⟩,⟨⟨Z601,(R (R Z7405 u16 16) u80 80),Z601,Z601⟩,(R u103 Z2022 103),(R u124 Z3092 124),(R (R (R (R Z5656 u27 27) u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6334 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1184 88),(R Z7717 u64 64),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 (R Z2328 u101 101) 109),Z3732⟩,⟨⟨Z247,Z6680,Z247,Z247⟩,(R u124 Z1455 124),(R u113 Z2549 113),(R Z4215 u15 15)⟩,⟨⟨Z497,Z6953,Z497,Z497⟩,Z1830,(R (R Z2865 u24 24) u64 64),(R Z5069 u15 15)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u30 30),(R (R Z7442 u16 16) u80 80),(R (R (R Z695 u13 13) u16 16) u30 30),(R (R (R Z695 u13 13) u16 16) u30 30)⟩,(R u103 Z2063 103),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z5968⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6424,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R Z1250 u84 84) 88),Z7770,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,Z2435,Z3821⟩,⟨⟨Z294,(R (R Z6787 u16 16) u80 80),Z294,Z294⟩,(R u93 Z1532 93),(R u49 Z2588 49),(R (R Z4562 u42 42) u106 106)⟩,⟨⟨Z544,Z7089,Z544,Z544⟩,Z1856,(R u88 Z2885 88),(R (R (R (R Z5251 u15 15) u27 27) u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2189,Z3335,Z6036⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6536,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1344,(R Z2485 u80 80),Z3866⟩,⟨⟨(R u103 Z346 103),Z6833,(R u103 Z346 103),(R u103 Z346 103)⟩,(R Z1735 u38 38),(R Z2649 u60 60),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨Z565,(R (R Z7299 u16 16) u80 80),Z565,Z565⟩,(R u102 Z1962 102),(R u124 Z3029 124),(R (R (R Z5514 u23 23) u42 42) u106 106)⟩,⟨⟨(R Z985 u84 84),Z7491,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2235,Z3427,Z6216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6308 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z7604 u64 64),Z1114,Z1114⟩,(R Z2290 u106 106),Z3642⟩,⟨⟨Z189,Z6630,Z189,Z189⟩,(R Z1411 u95 95),(R u113 Z2519 113),(R (R Z4096 u42 42) u106 106)⟩,⟨⟨(R u65 Z440 65),Z6887,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1818,(R u103 Z2816 103),(R Z4973 u23 23)⟩,⟨⟨Z611,(R (R Z7409 u16 16) u80 80),Z611,Z611⟩,(R u103 (R Z2027 u101 101) 103),(R u124 Z3096 124),(R (R (R Z5688 u27 27) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6344 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1229 88),Z7734,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u109 (R u102 Z2357 102) 109),Z3760⟩,⟨⟨Z275,(R Z6708 u64 64),Z275,Z275⟩,(R u93 Z1486 93),(R u113 Z2554 113),Z4332⟩,⟨⟨(R Z507 u106 106),Z7054,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1834,Z2871,(R (R (R Z5108 u23 23) u42 42) u106 106)⟩,⟨⟨(R Z720 u80 80),(R (R Z7446 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u102 Z2067 102),(R u124 Z3309 124),Z5980⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6448 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),(R Z7786 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2460 u16 16) u64 64),Z3830⟩,⟨⟨(R (R (R Z325 u15 15) u23 23) u39 39),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z325 u15 15) u23 23) u39 39),(R (R (R Z325 u15 15) u23 23) u39 39)⟩,(R u88 Z1647 88),(R u113 Z2603 113),(R (R Z4652 u42 42) u106 106)⟩,⟨⟨Z550,(R Z7127 u64 64),Z550,Z550⟩,Z1860,(R u113 Z2928 113),(R (R (R Z5292 u15 15) u42 42) u106 106)⟩,⟨⟨Z927,(R (R (R Z7473 u16 16) u64 64) u80 80),Z927,Z927⟩,Z2199,Z3355,Z6108⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6546,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1353,(R u49 Z2492 49),Z3878⟩,⟨⟨Z357,Z6841,Z357,Z357⟩,(R u102 Z1751 102),(R u124 Z2668 124),(R (R (R Z4852 u32 32) u42 42) u106 106)⟩,⟨⟨Z573,(R (R (R Z7306 u16 16) u64 64) u80 80),Z573,Z573⟩,(R u102 Z1967 102),(R Z3051 u127 127),(R Z5547 u23 23)⟩,⟨⟨(R u20 Z992 20),Z7516,(R u20 Z992 20),(R u20 Z992 20)⟩,Z2239,Z3452,(R (R Z6234 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6316 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1134 88),(R Z7626 u64 64),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u109 Z2314 109),Z3649⟩,⟨⟨(R Z193 u84 84),Z6644,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1440,(R u49 Z2524 49),Z4138⟩,⟨⟨Z455,(R (R Z6935 u16 16) u80 80),Z455,Z455⟩,Z1822,(R u103 Z2832 103),(R (R (R Z5005 u32 32) u42 42) u106 106)⟩,⟨⟨(R Z616 u80 80),(R (R Z7416 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z2048,(R u124 Z3100 124),(R (R (R Z5733 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6374,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1236 88),Z7742,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u45 Z2383 45),Z3764⟩,⟨⟨(R u102 Z283 102),(R Z6778 u64 64),(R u102 Z283 102),(R u102 Z283 102)⟩,(R u93 Z1494 93),(R u113 Z2558 113),(R Z4406 u23 23)⟩,⟨⟨(R Z511 u106 106),(R (R Z7076 u16 16) u80 80),(R Z511 u106 106),(R Z511 u106 106)⟩,Z1838,(R u88 Z2876 88),(R (R Z5174 u42 42) u106 106)⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z7453 u16 16) u80 80),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,(R u102 Z2072 102),Z3319,Z6000⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6508,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,(R Z7802 u64 64),Z1304,Z1304⟩,Z2469,Z3849⟩,⟨⟨(R u103 Z330 103),Z6800,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2613 113),Z4736⟩,⟨⟨Z557,(R (R Z7191 u16 16) u80 80),Z557,Z557⟩,Z1864,(R u62 Z2964 62),(R (R Z5436 u42 42) u106 106)⟩,⟨⟨(R Z932 u84 84),(R (R Z7481 u16 16) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2219,Z3378,(R (R Z6176 u16 16) u80 80)⟩⟩,⟨⟨⟨Z141,Z6560,Z141,Z141⟩,Z1357,(R u113 Z2507 113),Z3980⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6849,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1765,(R u113 Z2708 113),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨Z580,(R Z7352 u64 64),Z580,Z580⟩,(R u102 (R Z1973 u101 101) 102),(R u124 Z3084 124),(R Z5573 u23 23)⟩,⟨⟨(R u20 Z999 20),Z7525,(R u20 Z999 20),(R u20 Z999 20)⟩,Z2247,Z3495,Z6268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6288,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),Z7546,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R Z2268 u42 42) u60 60),Z3613⟩,⟨⟨Z163,Z6576,Z163,Z163⟩,Z1395,(R u113 Z2512 113),Z4050⟩,⟨⟨(R u88 Z391 88),(R Z6862 u64 64),(R u88 Z391 88),(R u88 Z391 88)⟩,(R Z1791 u39 39),Z2764,(R (R (R Z4930 u15 15) u42 42) u106 106)⟩,⟨⟨Z593,(R (R Z7402 u16 16) u80 80),Z593,Z593⟩,(R u103 Z2011 103),(R u124 Z3089 124),Z5611⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6326 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1177 88),(R Z7704 u64 64),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u109 Z2321 109),Z3726⟩,⟨⟨(R u65 Z226 65),Z6668,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u124 Z1449 124),(R u49 Z2530 49),Z4176⟩,⟨⟨Z488,(R (R Z6944 u16 16) u80 80),Z488,Z488⟩,Z1827,Z2846,Z5043⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7437 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u103 (R u102 Z2059 102) 103),(R u109 (R u93 Z3150 93) 109),(R (R Z5839 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6416,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1247 88),(R Z7765 u64 64),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u109 (R u103 Z2419 103) 109),Z3811⟩,⟨⟨(R u102 Z291 102),(R (R Z6784 u16 16) u80 80),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u93 Z1528 93),(R u49 Z2579 49),(R (R (R Z4526 u32 32) u42 42) u106 106)⟩,⟨⟨Z539,Z7085,Z539,Z539⟩,Z1851,(R u88 Z2882 88),(R (R (R Z5240 u15 15) u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7461 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2122 109),Z3327,Z6020⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6528,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1327,Z2482,Z3856⟩,⟨⟨(R u103 Z342 103),(R Z6817 u64 64),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1712,Z2628,(R (R (R Z4777 u15 15) u42 42) u106 106)⟩,⟨⟨Z562,(R (R Z7293 u16 16) u80 80),Z562,Z562⟩,Z1869,Z2999,(R (R Z5489 u42 42) u106 106)⟩,⟨⟨Z980,(R (R (R Z7487 u16 16) u64 64) u80 80),Z980,Z980⟩,Z2231,Z3399,Z6208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6298 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z7582,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u124 Z2285 124),Z3635⟩,⟨⟨Z182,(R Z6600 u64 64),Z182,Z182⟩,(R Z1407 u95 95),(R u113 Z2516 113),Z4082⟩,⟨⟨Z406,(R Z6877 u64 64),Z406,Z406⟩,(R u103 Z1808 103),(R Z2782 u126 126),(R (R Z4959 u42 42) u106 106)⟩,⟨⟨Z605,(R (R Z7406 u16 16) u80 80),Z605,Z605⟩,(R u103 (R Z2024 u101 101) 103),(R u124 Z3093 124),(R (R (R Z5665 u27 27) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6336 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,(R Z7722 u64 64),Z1186,Z1186⟩,(R u62 (R u45 Z2332 45) 62),Z3733⟩,⟨⟨Z261,Z6692,Z261,Z261⟩,(R u124 Z1458 124),(R u113 Z2550 113),(R Z4216 u15 15)⟩,⟨⟨Z499,(R Z6958 u64 64),Z499,Z499⟩,Z1831,(R (R Z2866 u24 24) u64 64),(R Z5088 u23 23)⟩,⟨⟨Z714,(R (R (R Z7443 u16 16) u64 64) u80 80),Z714,Z714⟩,(R u103 Z2064 103),(R u63 (R u31 Z3229 31) 63),(R (R Z5970 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6428,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R Z1252 u84 84) 88),(R Z7775 u64 64),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,Z2440,Z3823⟩,⟨⟨Z300,(R (R Z6788 u16 16) u80 80),Z300,Z300⟩,(R u93 Z1534 93),(R u49 Z2589 49),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨Z545,Z7090,Z545,Z545⟩,Z1857,(R u88 Z2886 88),(R (R (R (R Z5261 u15 15) u32 32) u42 42) u106 106)⟩,⟨⟨(R u20 Z894 20),(R (R Z7468 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,Z2193,Z3337,(R (R Z6042 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6540,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1347,(R Z2486 u80 80),Z3868⟩,⟨⟨Z347,(R Z6838 u64 64),Z347,Z347⟩,(R Z1736 u42 42),(R u124 Z2659 124),(R (R (R Z4819 u23 23) u42 42) u106 106)⟩,⟨⟨Z567,(R (R Z7300 u16 16) u80 80),Z567,Z567⟩,(R u102 Z1963 102),(R u124 Z3033 124),(R (R (R (R Z5525 u23 23) u27 27) u42 42) u106 106)⟩,⟨⟨(R Z986 u84 84),Z7494,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2236,Z3430,Z6220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6310 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1122 88),Z7612,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u45 Z2297 45),Z3644⟩,⟨⟨(R Z190 u84 84),Z6632,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1412 u95 95),(R u113 Z2521 113),(R Z4124 u15 15)⟩,⟨⟨(R u65 Z441 65),(R (R Z6902 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1819,(R u103 Z2819 103),(R Z4975 u23 23)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u103 (R Z2029 u101 101) 103),(R u124 Z3097 124),(R (R (R Z5689 u27 27) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1230 88),Z7735,(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u109 Z2359 109),Z3761⟩,⟨⟨Z276,(R (R Z6716 u16 16) u80 80),Z276,Z276⟩,(R u93 Z1487 93),(R u113 Z2555 113),(R (R Z4344 u42 42) u106 106)⟩,⟨⟨(R Z508 u106 106),(R (R Z7068 u16 16) u80 80),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1835,Z2872,(R Z5111 u23 23)⟩,⟨⟨(R Z721 u80 80),(R (R Z7447 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u102 Z2068 102),(R (R Z3314 u126 126) u127 127),Z5988⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6496,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),(R Z7790 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2461 u16 16) u64 64),Z3832⟩,⟨⟨(R (R (R Z326 u15 15) u23 23) u39 39),Z6793,(R (R (R Z326 u15 15) u23 23) u39 39),(R (R (R Z326 u15 15) u23 23) u39 39)⟩,(R u88 Z1650 88),(R u113 Z2604 113),(R (R Z4656 u42 42) u106 106)⟩,⟨⟨Z551,(R Z7136 u64 64),Z551,Z551⟩,Z1861,(R u113 Z2939 113),(R (R (R Z5293 u15 15) u42 42) u106 106)⟩,⟨⟨Z929,(R (R Z7474 u16 16) u80 80),Z929,Z929⟩,Z2209,Z3359,Z6144⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6548,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1354,(R u49 Z2499 49),Z3879⟩,⟨⟨Z360,Z6842,Z360,Z360⟩,Z1754,(R u124 Z2671 124),(R Z4855 u32 32)⟩,⟨⟨Z574,Z7310,Z574,Z574⟩,(R u102 Z1968 102),(R u124 Z3079 124),(R (R (R Z5566 u23 23) u42 42) u106 106)⟩,⟨⟨(R u20 Z993 20),(R Z7521 u64 64),(R u20 Z993 20),(R u20 Z993 20)⟩,Z2240,Z3456,(R (R Z6236 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6318 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1137 88),(R Z7631 u64 64),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u109 Z2316 109),Z3651⟩,⟨⟨Z194,Z6648,Z194,Z194⟩,Z1442,(R u49 Z2525 49),(R Z4146 u32 32)⟩,⟨⟨Z459,(R (R Z6936 u16 16) u80 80),Z459,Z459⟩,Z1823,(R Z2835 u127 127),(R Z5008 u32 32)⟩,⟨⟨(R Z617 u80 80),(R (R Z7417 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z2050,(R u124 Z3101 124),(R (R (R Z5734 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6392,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1237 88),(R Z7747 u64 64),(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3767⟩,⟨⟨Z285,(R (R Z6779 u16 16) u80 80),Z285,Z285⟩,(R u93 Z1495 93),Z2574,Z4432⟩,⟨⟨Z512,(R (R Z7080 u16 16) u80 80),Z512,Z512⟩,Z1846,Z2877,(R (R Z5210 u15 15) u27 27)⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z7454 u16 16) u80 80),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,Z2073,Z3320,Z6004⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,(R Z7807 u64 64),Z1307,Z1307⟩,Z2472,Z3852⟩,⟨⟨Z334,(R Z6805 u64 64),Z334,Z334⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2614 113),(R Z4737 u23 23)⟩,⟨⟨Z558,(R (R Z7195 u16 16) u80 80),Z558,Z558⟩,Z1865,(R (R Z2970 u42 42) u60 60),(R (R (R Z5447 u27 27) u42 42) u106 106)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2220,Z3382,Z6178⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6564,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1358,(R u113 Z2508 113),(R Z3982 u15 15)⟩,⟨⟨(R u88 Z382 88),Z6850,(R u88 Z382 88),(R u88 Z382 88)⟩,(R Z1786 u39 39),(R Z2731 u101 101),(R Z4907 u23 23)⟩,⟨⟨Z581,(R Z7361 u64 64),Z581,Z581⟩,(R u102 (R Z1974 u101 101) 102),(R u124 Z3085 124),(R (R Z5587 u27 27) u32 32)⟩,⟨⟨(R u20 Z1003 20),(R Z7530 u64 64),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2249,Z3496,Z6272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6292 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1076 93),(R Z7551 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u124 Z2274 124),Z3620⟩,⟨⟨Z172,Z6578,Z172,Z172⟩,Z1396,(R u113 Z2513 113),(R Z4056 u15 15)⟩,⟨⟨Z392,Z6863,Z392,Z392⟩,(R u103 Z1796 103),(R u102 Z2770 102),(R Z4933 u15 15)⟩,⟨⟨Z599,(R (R Z7403 u16 16) u80 80),Z599,Z599⟩,(R u103 Z2013 103),(R u124 Z3090 124),(R (R Z5634 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6328 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1180 88),Z7706,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u109 Z2323 109),Z3729⟩,⟨⟨(R u65 Z232 65),(R Z6672 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1451,(R u49 Z2531 49),(R Z4194 u15 15)⟩,⟨⟨Z491,(R (R (R Z6945 u16 16) u64 64) u80 80),Z491,Z491⟩,Z1828,Z2852,(R Z5058 u15 15)⟩,⟨⟨Z671,(R (R Z7438 u16 16) u80 80),Z671,Z671⟩,(R u103 (R u102 Z2060 102) 103),(R u109 (R u93 Z3151 93) 109),(R (R Z5843 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6420,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z7767 u64 64),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,(R u109 Z2421 109),Z3816⟩,⟨⟨(R u102 Z292 102),(R (R Z6785 u16 16) u80 80),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u93 Z1529 93),(R u49 Z2586 49),(R (R (R Z4528 u32 32) u42 42) u106 106)⟩,⟨⟨Z542,Z7086,Z542,Z542⟩,Z1853,Z2883,(R (R (R Z5247 u15 15) u27 27) u32 32)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7462 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2128 109),Z3328,Z6024⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6532 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1335,(R Z2483 u80 80),Z3857⟩,⟨⟨(R u103 Z344 103),Z6829,(R u103 Z344 103),(R u103 Z344 103)⟩,(R (R Z1733 u38 38) u42 42),(R u20 Z2638 20),(R Z4802 u32 32)⟩,⟨⟨Z563,(R (R Z7296 u16 16) u80 80),Z563,Z563⟩,Z1870,(R (R Z3023 u27 27) u60 60),(R (R Z5490 u42 42) u106 106)⟩,⟨⟨(R Z983 u84 84),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,Z2232,Z3417,Z6210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6300 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R Z7587 u64 64),Z1091,Z1091⟩,(R u124 Z2287 124),Z3637⟩,⟨⟨Z185,Z6604,Z185,Z185⟩,(R Z1408 u95 95),(R u113 Z2517 113),Z4083⟩,⟨⟨(R u1 Z408 1),(R Z6882 u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u103 Z1809 103),Z2787,(R (R Z4967 u23 23) u27 27)⟩,⟨⟨Z606,(R (R Z7407 u16 16) u80 80),Z606,Z606⟩,(R u103 (R Z2025 u101 101) 103),(R u124 Z3094 124),(R Z5666 u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6340 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R Z7726 u64 64),Z1193,Z1193⟩,(R u45 Z2333 45),Z3756⟩,⟨⟨(R Z269 u38 38),Z6696,(R Z269 u38 38),(R Z269 u38 38)⟩,(R Z1460 u84 84),(R u113 Z2551 113),(R (R (R Z4228 u15 15) u42 42) u106 106)⟩,⟨⟨Z502,(R Z6991 u64 64),Z502,Z502⟩,Z1832,Z2867,(R (R Z5095 u42 42) u106 106)⟩,⟨⟨(R Z718 u80 80),(R (R Z7444 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u103 Z2065 103),(R u124 Z3307 124),(R (R Z5972 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6440,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1253 u84 84) 88),Z7776,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,(R (R Z2458 u16 16) u64 64),Z3827⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z6790 u16 16) u80 80),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,(R Z1552 u126 126),(R u49 Z2591 49),Z4568⟩,⟨⟨Z547,Z7093,Z547,Z547⟩,Z1858,(R u49 Z2895 49),(R (R (R Z5270 u15 15) u42 42) u106 106)⟩,⟨⟨Z908,(R (R Z7471 u16 16) u80 80),Z908,Z908⟩,Z2197,Z3351,(R (R Z6044 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6542,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1348,(R Z2487 u80 80),Z3874⟩,⟨⟨Z353,Z6839,Z353,Z353⟩,(R (R Z1737 u38 38) u42 42),(R u124 Z2662 124),Z4828⟩,⟨⟨Z568,(R (R Z7301 u16 16) u80 80),Z568,Z568⟩,(R u102 Z1965 102),(R u124 Z3034 124),(R (R (R (R Z5535 u23 23) u32 32) u42 42) u106 106)⟩,⟨⟨Z988,Z7495,Z988,Z988⟩,Z2237,Z3434,Z6224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6312 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),(R Z7617 u64 64),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3645⟩,⟨⟨(R Z191 u84 84),Z6636,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1413,Z2522,Z4132⟩,⟨⟨(R u65 Z446 65),(R (R Z6932 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1820,(R u103 Z2823 103),(R (R Z4991 u27 27) u32 32)⟩,⟨⟨(R Z614 u80 80),(R (R Z7412 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z2030,(R u124 Z3098 124),(R (R (R Z5710 u32 32) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1231 88),(R Z7740 u64 64),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u109 (R u102 Z2364 102) 109),Z3762⟩,⟨⟨(R u102 Z277 102),(R (R Z6733 u16 16) u80 80),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u93 Z1488 93),(R u113 Z2556 113),Z4354⟩,⟨⟨(R Z509 u106 106),(R (R Z7069 u16 16) u80 80),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1836,(R u88 Z2873 88),(R (R (R Z5141 u32 32) u42 42) u106 106)⟩,⟨⟨Z722,(R (R Z7451 u16 16) u80 80),Z722,Z722⟩,(R u102 Z2069 102),Z3317,Z5992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6500,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R Z7795 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2466,Z3843⟩,⟨⟨Z328,Z6795,Z328,Z328⟩,(R (R Z1655 u80 80) u95 95),(R u113 Z2605 113),(R (R Z4660 u42 42) u106 106)⟩,⟨⟨Z554,(R (R Z7173 u16 16) u80 80),Z554,Z554⟩,Z1862,Z2942,(R (R (R Z5294 u15 15) u42 42) u106 106)⟩,⟨⟨(R Z930 u84 84),(R (R Z7477 u16 16) u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2217,Z3373,Z6172⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6552,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1355,(R u49 Z2505 49),Z3881⟩,⟨⟨Z366,(R Z6847 u64 64),Z366,Z366⟩,(R u102 Z1757 102),(R Z2677 u84 84),(R (R Z4861 u42 42) u106 106)⟩,⟨⟨Z575,Z7314,Z575,Z575⟩,(R u102 (R Z1971 u101 101) 102),(R u124 Z3080 124),(R (R (R Z5567 u23 23) u42 42) u106 106)⟩,⟨⟨(R u20 Z997 20),Z7522,(R u20 Z997 20),(R u20 Z997 20)⟩,Z2241,Z3458,Z6244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6320 u16 16) u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z7689,Z1140,Z1140⟩,(R u109 Z2317 109),Z3689⟩,⟨⟨(R u1 Z195 1),(R Z6652 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u124 Z1443 124),(R u49 Z2526 49),Z4152⟩,⟨⟨Z471,(R (R Z6937 u16 16) u80 80),Z471,Z471⟩,Z1824,Z2840,(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z2053 u38 38) u39 39),(R u124 Z3102 124),(R (R Z5768 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1241 88),Z7748,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u109 Z2409 109),Z3793⟩,⟨⟨(R u102 Z286 102),(R (R Z6780 u16 16) u80 80),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u93 Z1496 93),Z2575,(R (R Z4442 u42 42) u106 106)⟩,⟨⟨Z516,(R (R (R Z7081 u16 16) u64 64) u80 80),Z516,Z516⟩,Z1847,Z2878,(R (R (R Z5215 u15 15) u42 42) u106 106)⟩,⟨⟨(R Z776 u95 95),(R (R Z7455 u16 16) u80 80),(R Z776 u95 95),(R Z776 u95 95)⟩,Z2074,Z3321,Z6008⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6516,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,(R Z7816 u64 64),Z1321,Z1321⟩,Z2473,Z3853⟩,⟨⟨(R u103 Z335 103),Z6807,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2615 113),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨Z559,(R (R Z7196 u16 16) u80 80),Z559,Z559⟩,Z1866,(R u124 Z2976 124),(R (R (R Z5457 u32 32) u42 42) u106 106)⟩,⟨⟨Z934,(R (R Z7484 u16 16) u80 80),Z934,Z934⟩,Z2222,Z3384,Z6182⟩⟩,⟨⟨⟨Z159,(R Z6568 u64 64),Z159,Z159⟩,Z1359,(R u113 Z2509 113),(R Z3984 u15 15)⟩,⟨⟨(R u88 Z385 88),(R Z6855 u64 64),(R u88 Z385 88),(R u88 Z385 88)⟩,(R Z1787 u39 39),Z2734,(R Z4910 u32 32)⟩,⟨⟨Z585,(R (R Z7398 u16 16) u80 80),Z585,Z585⟩,(R u102 (R Z1975 u101 101) 102),(R u124 Z3086 124),(R (R (R Z5591 u27 27) u42 42) u106 106)⟩,⟨⟨(R u20 Z1004 20),Z7532,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2260,Z3498,Z6276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17889 ok17889)
