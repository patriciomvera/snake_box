import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 12416508069) (lf 10603839518) (lf 12416508069) (lf 12416508069)) (node (lf 5436416071) (lf 1062940781927301158) (lf 5436416071) (lf 5436416071)) (lf 16712016103)) (node (node (lf 1188989884648439812) (lf 11678277678) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 385069) (lf 116561923440716) (lf 385069) (lf 385069)) (node (lf 61029271330887) (lf 1044909887320539144) (lf 61029271330887) (lf 61029271330887)) (lf 112434676557187077582258228)) (node (node (lf 29139004465171) (lf 900827138461597726) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 864785691690139692) (lf 1515577) (lf 1515577)) (node (lf 135254830145686) (lf 8560027923010472411158) (lf 135254830145686) (lf 135254830145686)) (lf 1153058410315284712)) (node (node (lf 1269899) (lf 109964249645128) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 747682759690207244) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 1153029269094957112) (lf 843877) (lf 843877)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1071964473856475204) (lf 114912455598217) (lf 114912455598217)) (lf 8389501005)) (node (node (lf 13624270987) (lf 1597518) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 138552827412566) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223433) (lf 7674584201973245181964) (lf 6510223433) (lf 6510223433)) (lf 139104664461493)) (node (node (lf 99516339626117) (lf 900827139401121836) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 963865983540903982) (lf 1515703) (lf 1515703)) (node (lf 1549304248956256328) (lf 9076861016248450646038) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 1153060609204256988)) (node (node (lf 12819095695) (lf 1117004870861127756) (lf 12819095695) (lf 12819095695)) (node (lf 1564855) (lf 747682759824424974) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 140750642266180) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3260777) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 112162266251316) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 1071984265065775208) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 112711552835717) (lf 16912449603) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 918820091125661724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 8781325797102559870990) (lf 1744981) (lf 1744981)) (lf 136905775538359)) (node (node (lf 12282159251) (lf 95668451000366) (lf 12282159251) (lf 12282159251)) (node (lf 1007679) (lf 918844280381472840) (lf 1007679) (lf 1007679)) (node (lf 15101305037) (lf 936838887815823396) (lf 15101305037) (lf 15101305037)) (lf 135255903944894)) (node (node (lf 1400995) (lf 1135023662652096579) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 85222083837972) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1098992666072973382) (lf 7852564517) (lf 7852564517)) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 109964048269376) (lf 3154436111) (lf 3154436111)) (node (lf 130306960662733) (lf 1152998479547695112) (lf 130306960662733) (lf 130306960662733)) (lf 7986913395)) (node (node (lf 86871016292486) (lf 107212853329948) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730988573316399126) (lf 963857187447881758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 8781587005880947834894) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147497)) (node (node (lf 12416376981) (lf 900827140072210486) (lf 12416376981) (lf 12416376981)) (node (lf 4362575917) (lf 828747552714588168) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1153022670817132582) (lf 15101321431) (lf 15101321431)) (lf 3285391)) (node (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 828752501791981604) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1153049061915164752) (lf 7047274535) (lf 7047274535)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 15637880999) (lf 136350046027806) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 140748629696550) (lf 57729259986953) (lf 57729259986953)) (lf 15638241481)) (node (node (lf 13490004103) (lf 12215148598) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8560226073697495678984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905641320661)) (node (node (lf 10182981046450943836164) (lf 107212987547678) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 918828887218683948) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885333) (lf 1153012774138593302) (lf 8120885333) (lf 8120885333)) (lf 1153058410180968632)) (node (node (lf 1279038238836817932) (lf 963880282359513160) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 936833944040112140) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 8560226100085774745656) (lf 942183) (lf 942183)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 105564793733166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699776136) (lf 114359611818054) (lf 114362699776136) (lf 114362699776136)) (lf 139104127639757)) (node (node (lf 24740957888523) (lf 14362001443) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864341) (lf 6346391615862070296604) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027423944) (lf 7674728317161321299980) (lf 14027423944) (lf 14027423944)) (lf 9298276040563618513076)) (node (node (lf 7822230220957683957892) (lf 107213927071788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 7896107283534492270646) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1153055655092715542) (lf 1827037) (lf 1827037)) (lf 1139544861982818492)) (node (node (lf 1581215) (lf 117653516173379) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 936833944174329870) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 9002947964452679057476) (lf 1925283) (lf 1925283)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 123157382692916) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1071986464089030764) (lf 59928820162573) (lf 59928820162573)) (lf 16040911023)) (node (node (lf 918828891447050372) (lf 774708756574732316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 9298275991627431346204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433477) (lf 7231862345302922264590) (lf 7852433477) (lf 7852433477)) (lf 136905775440087)) (node (node (lf 14429708439) (lf 1135002771931029550) (lf 14429708439) (lf 14429708439)) (node (lf 1548467) (lf 9150539933640156676168) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 1098968476817080356) (lf 14832803997) (lf 14832803997)) (lf 17249018081)) (node (node (lf 10773348927599370608674) (lf 1117010368419266646) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 1071941933398343700) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1108013059601662022) (lf 15638241477) (lf 15638241477)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 34637770711055) (lf 117660629778496) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 738665110377365512) (lf 130305886822541) (lf 130305886822541)) (lf 16577880275)) (node (node (lf 783713206178758790) (lf 963877533110681628) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 7895990184446622285868) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 7674584206371291693076) (lf 5839151175) (lf 5839151175)) (lf 8121131065)) (node (node (lf 1220745) (lf 1135014320695902262) (lf 1220745) (lf 1220745)) (node (lf 4094074909) (lf 1044920334828765192) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 936839987327451174) (lf 1826975) (lf 1826975)) (lf 3482023)) (node (node (lf 10847144912193109418018) (lf 116558702215196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 936838890701586468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1153051260938453072) (lf 7986798631) (lf 7986798631)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 15637717129) (lf 100067101294636) (lf 15637717129) (lf 15637717129)) (node (lf 7047028805) (lf 1062950677531951160) (lf 7047028805) (lf 7047028805)) (lf 7449976939)) (node (node (lf 1646729) (lf 13087801408) (lf 1646729) (lf 1646729)) (node (lf 12282405043) (lf 16643981390) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 1153049057083326472) (lf 53331750412365) (lf 53331750412365)) (lf 134706483601589)) (node (node (lf 14295408787) (lf 963877533244899358) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732695604) (lf 963864884029276204) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6510256201) (lf 1044917583901933590) (lf 6510256201) (lf 6510256201)) (lf 2072701)) (node (node (lf 14832345229) (lf 1135017070347386952) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 1098963530625744908) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 9076861034940148318264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 116559910174766) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 134150821412934) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104127590573)) (node (node (lf 9887797112474035109892) (lf 15033172003) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025196665124454420) (lf 7895981168451274506268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 8707800028486463782924) (lf 5839167571) (lf 5839167571)) (lf 9298276040562678857908)) (node (node (lf 30238650327047) (lf 1008913530458210348) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622837) (lf 900825483825446976) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 1153012775078117412) (lf 1827027) (lf 1827027)) (lf 17248936159)) (node (node (lf 1843393) (lf 136352529055822) (lf 1843393) (lf 1843393)) (node (lf 17248559295) (lf 1098963530759962638) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 9003074065242245660740) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3162487) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 109963377180726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124497688531386380) (lf 1108015258960576620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 909421)) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 7822194193255813709854) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470319301) (lf 8781388847497343172622) (lf 134704470319301) (lf 134704470319301)) (lf 16577880247)) (node (node (lf 100615985488019) (lf 918833285130903604) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 129752774959212) (lf 1564843) (lf 1564843)) (node (lf 9298167940976408625308) (lf 8707800041680603316260) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224555201)) (node (node (lf 11611185285) (lf 1135030264486920288) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 85222218055702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 140753326932038) (lf 15906676901) (lf 15906676901)) (lf 3211577))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 112163608428616) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1153012773199069192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007157)) (node (node (lf 10134659219) (lf 1134992876326379548) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9150395803058917769260) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 140747421040660) (lf 47834326425623) (lf 47834326425623)) (lf 136905775554793)) (node (node (lf 101165137297544) (lf 963875879145463872) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389107741) (lf 1107970729612066824) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 8781587019075087368230) (lf 141302345490641) (lf 141302345490641)) (lf 3178761)) (node (node (lf 11745419399) (lf 138548935098396) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 1098968479434702884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257831) (lf 1153055660595642472) (lf 15638257831) (lf 15638257831)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 127554490237064) (lf 11543363628) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436416009) (lf 107762541969476) (lf 5436416009) (lf 5436416009)) (lf 16040943819)) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 136353669906516) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 1153055654153191432) (lf 6510223439) (lf 6510223439)) (lf 136905641205973)) (node (node (lf 14295474325) (lf 1135014319085289502) (lf 14295474325) (lf 14295474325)) (node (lf 136901614297269) (lf 819750794927980590) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549291054145634376) (lf 9076734915458884042774) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 141304224719085)) (node (node (lf 10551960982613777399830) (lf 963882476215304259) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 698140415144149006) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 936856480001867844) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1044949473161969744) (lf 15772262603) (lf 15772262603)) (lf 1135037413930598572)) (node (node (lf 112710479093899) (lf 16644333688) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 9298023790048298139676) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1153055654421626892) (lf 16309215443) (lf 16309215443)) (lf 13798705064518622167094)) (node (node (lf 10256777044239291965458) (lf 1135014320024813612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2039993) (lf 963875879145553984) (lf 2039993) (lf 2039993)) (node (lf 1728667) (lf 1153022670682914852) (lf 1728667) (lf 1728667)) (lf 140753999085790)) (node (node (lf 352291) (lf 963886881576763476) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 738675560972320788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 1153056757691367492) (lf 7852630117) (lf 7852630117)) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 117659958689846) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 140753461534830) (lf 112713566560397) (lf 112713566560397)) (lf 893009)) (node (node (lf 9961448981879698046982) (lf 900805692213452828) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 9150395795362336374814) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 936826793187917838) (lf 134704470204565) (lf 134704470204565)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 1008913530995081268) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 698139315229851656) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1153035864822644772) (lf 6510338079) (lf 6510338079)) (lf 3187075)) (node (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 140747554906134) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 140753998102598) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 123158724870216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 8560172030501967134728) (lf 44535523106831) (lf 44535523106831)) (lf 68727597867061)) (node (node (lf 14161207443) (lf 783713201077731358) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830145746) (lf 6125057705276382412822) (lf 135254830145746) (lf 135254830145746)) (lf 136905775456441)) (node (node (lf 221195) (lf 918844280247222307) (lf 221195) (lf 221195)) (node (lf 16980123837) (lf 698136016963354636) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 1153055656166457382) (lf 15101305041) (lf 15101305041)) (lf 3293449)) (node (node (lf 15503515783) (lf 100066161770526) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 882796796832153638) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1153055660864077932) (lf 1908841) (lf 1908841)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 116558836432926) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 1071947981182058534) (lf 44535120453641) (lf 44535120453641)) (lf 15638257865)) (node (node (lf 145140366778374) (lf 11677491246) (lf 145140366778374) (lf 145140366778374)) (node (lf 532527) (lf 117661435084876) (lf 532527) (lf 532527)) (node (lf 52232104501263) (lf 1062924286098456584) (lf 52232104501263) (lf 52232104501263)) (lf 112434528969722038816768052)) (node (node (lf 46731190509587) (lf 918821190502998046) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 9076536757075279380502) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315284664)) (node (node (lf 1286173) (lf 954873077803057187) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 828747552983023628) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 936849882932101176) (lf 942181) (lf 942181)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1098986071620747332) (lf 128106595131529) (lf 128106595131529)) (lf 8389500973)) (node (node (lf 13624500363) (lf 14228414548) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 136354475212896) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 1153011673955860492) (lf 123709085556937) (lf 123709085556937)) (lf 139104664330421)) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 7527172400960118521908) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 1153051257046138902) (lf 778315) (lf 778315)) (lf 1153060609204256956)) (node (node (lf 8191210140077751713934) (lf 1135019264605519939) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 828747553117241358) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 8560226106682844512324) (lf 1892515) (lf 1892515)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 12080234548) (lf 7315234829) (lf 7315234829)) (node (lf 42336231399437) (lf 1099005862830047336) (lf 42336231399437) (lf 42336231399437)) (lf 7449731119)) (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 954848888547295260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933445) (lf 1153003977508569102) (lf 5704933445) (lf 5704933445)) (lf 16712130791)) (node (node (lf 14429642899) (lf 95662746656814) (lf 14429642899) (lf 14429642899)) (node (lf 417835) (lf 7896125307828606435400) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 1044925280483328036) (lf 16980386013) (lf 16980386013)) (lf 17249050873)) (node (node (lf 1466531) (lf 1135023667417153620) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 936833944576983060) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1107999865461932102) (lf 6778560549) (lf 6778560549)) (lf 3244337))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 7449468967) (lf 112163071557696) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 1152999579059339272) (lf 130306155323533) (lf 130306155323533)) (lf 16577896691)) (node (node (lf 95667109314694) (lf 954848888547205148) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 1116979577060179998) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 9076861011850404134926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528440295481)) (node (node (lf 1237129) (lf 918834384642531382) (lf 1237129) (lf 1237129)) (node (lf 4362575901) (lf 882790748243132424) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 882796791127900198) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 30239724199943) (lf 109961632350236) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377182341) (lf 882795697320525860) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 8781713142954398154832) (lf 7449927751) (lf 7449927751)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 138549069316126) (lf 15637733513) (lf 15637733513)) (node (lf 5436416069) (lf 882806692436803640) (lf 5436416069) (lf 5436416069)) (lf 16712016073)) (node (node (lf 1122437) (lf 12214362166) (lf 1122437) (lf 1122437)) (node (lf 3691421747) (lf 14227767374) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 8707800026287440527368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905641320629)) (node (node (lf 10182981059645083369476) (lf 954849988058832926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405158271937331252) (lf 7822338316140471222316) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510272585) (lf 1153022669743390742) (lf 6510272585) (lf 6510272585)) (lf 1024123)) (node (node (lf 1279055281468424212) (lf 963880284506996808) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592311) (lf 1044920335097200652) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 8707800052675719594040) (lf 843843) (lf 843843)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 109962840309806) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 127553751547974) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104127639725)) (node (node (lf 42333143932939) (lf 14362632278) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 9297870667660967264284) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097868) (lf 1153029266142167052) (lf 15034097868) (lf 15034097868)) (lf 9298276040563618382004)) (node (node (lf 1237015) (lf 954857689941966892) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 9150485880549023481910) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810643) (lf 1153056754604359702) (lf 1810643) (lf 1810643)) (lf 17249001711)) (node (node (lf 1843359) (lf 117660831105102) (lf 1843359) (lf 1843359)) (node (lf 4362592313) (lf 1044920335231418382) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 9076734940747651481668) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 136351522422836) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 1099008061853302892) (lf 59928551661581) (lf 59928551661581)) (lf 131407344877742)) (node (node (lf 918828892453707914) (lf 774704902311346204) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 738668408912248846) (lf 5704818709) (lf 5704818709)) (lf 136905775440055)) (node (node (lf 12282159239) (lf 819754092724666420) (lf 12282159239) (lf 12282159239)) (node (lf 1548459) (lf 9150548940839411433544) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 1107975676206039076) (lf 16980353229) (lf 16980353229)) (lf 17249018049)) (node (node (lf 10773348923200854310916) (lf 1135024762163740739) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 1098963531162615828) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 140753058463814) (lf 15638241445) (lf 15638241445)) (lf 3408183))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 7674584199774221926408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880243)) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 7527082324569524437036) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667591) (lf 1153022669609173012) (lf 7986667591) (lf 7986667591)) (lf 8121032761)) (node (node (lf 1515669) (lf 900827140743299136) (lf 1515669) (lf 1515669)) (node (lf 8389107765) (lf 1062934733338279944) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1044926379994955814) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 10847144907794593103878) (lf 117658213859356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 1044925283906158628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 1153052360450097232) (lf 6912794663) (lf 6912794663)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1335429) (lf 1335429)) (node (lf 15637880969) (lf 105564659515436) (lf 15637880969) (lf 15637880969)) (node (lf 4899512329) (lf 1071957876786708536) (lf 4899512329) (lf 4899512329)) (lf 16040960235)) (node (node (lf 1138699) (lf 13422362659) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 16912449614) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 9076861008551869251592) (lf 5436465229) (lf 5436465229)) (lf 139104933028069)) (node (node (lf 117110136283283) (lf 1116979577060089886) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 9298113870836938735660) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967253) (lf 1098960780235685910) (lf 8120967253) (lf 8120967253)) (lf 14020088513050675347516)) (node (node (lf 8117414155484147122316) (lf 112155421147203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1107970729880502284) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1153051259327840312) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 117659421818926) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 135250333057094) (lf 1663051) (lf 1663051)) (lf 130307497500845)) (node (node (lf 9887797121270128132100) (lf 15033720928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 9297978754052024352796) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1153035863212032012) (lf 14430150867) (lf 14430150867)) (lf 2023543)) (node (node (lf 47832447049751) (lf 1116987276527599660) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581241) (lf 8265042170506912530496) (lf 1581241) (lf 1581241)) (node (lf 1827019) (lf 828752496087728164) (lf 1827019) (lf 1827019)) (lf 17248936127)) (node (node (lf 123158188507292) (lf 138546787237955) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559225) (lf 1107970730014720014) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 9076861041537218084932) (lf 7852597349) (lf 7852597349)) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124497688531337228) (lf 140753327317100) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 909417)) (node (node (lf 43432789794827) (lf 810733699330375708) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930775) (lf 7895981169550786134046) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112149942421) (lf 9002749776382260445198) (lf 117112149942421) (lf 117112149942421)) (lf 135805995245751)) (node (node (lf 118208171532435) (lf 918841538447507508) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 130852286586990) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 8781587017975575740452) (lf 1826911) (lf 1826911)) (lf 141303956119745)) (node (node (lf 15369347237) (lf 1135043453861691459) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 1044920335768289302) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 140753461166150) (lf 16443547845) (lf 16443547845)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 13422411848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 1153022668803866632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329415253)) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 9297969755648862617644) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1153035863748902932) (lf 65426780905495) (lf 65426780905495)) (lf 136905775554745)) (node (node (lf 1269787) (lf 1116998268757762112) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 140746615382024) (lf 12953559221) (lf 12953559221)) (node (lf 15101321425) (lf 1153035864956862502) (lf 15101321425) (lf 15101321425)) (lf 3211529)) (node (node (lf 15503581351) (lf 94568603549726) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1107975678689460260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 9076870070726705397868) (lf 16577847527) (lf 16577847527)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 1044936279761125512) (lf 116559775957036) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 936856485035114564) (lf 57729796874249) (lf 57729796874249)) (lf 16040943787)) (node (node (lf 11476770955) (lf 13690830915) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 138552693194836) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 6051171644292049518604) (lf 53331750395977) (lf 53331750395977)) (lf 136905641205941)) (node (node (lf 12147925125) (lf 783720904101576748) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 7896026214343152943150) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248956272724) (lf 1153035863883120662) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141304224719069)) (node (node (lf 10551960982613777399822) (lf 963882483530252364) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581247) (lf 738668406630473742) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1044942872669372484) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 3020251173) (lf 100067638165556) (lf 3020251173) (lf 3020251173)) (node (lf 13758980235) (lf 1062963871671484496) (lf 13758980235) (lf 13758980235)) (lf 1067481769849749676)) (node (node (lf 112711552835723) (lf 16643981379) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 7527172387765978988572) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 6051198666989325418510) (lf 14430134419) (lf 14430134419)) (lf 113038991888536552793096246)) (node (node (lf 10256777044238822162438) (lf 864786790463569966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516157) (lf 1135012667535769664) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 882795691616272420) (lf 1663131) (lf 1663131)) (lf 140753999085758)) (node (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 565315) (lf 747682760227078164) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1044949469739221062) (lf 7315693637) (lf 7315693637)) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1108019659154571380) (lf 121510062301381) (lf 121510062301381)) (lf 860241)) (node (node (lf 9961593105863866925062) (lf 900827138327379996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93694038668630720082395158) (lf 864777995108745246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 1044913185855422478) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9150697582724241866934)) (node (node (lf 118209782145159) (lf 1135006070465912884) (lf 118209782145159) (lf 118209782145159)) (node (lf 855787295240175770) (lf 698140414741495816) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054863) (lf 9076861023945032040484) (lf 6376054863) (lf 6376054863)) (lf 3195139)) (node (node (lf 125906229502117) (lf 95667980976156) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 140747891458070) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 8707908152260916215888) (lf 7449944167) (lf 7449944167)) (lf 3440955))) (node (node (node (lf 145136138895364) (lf 11544059948) (lf 145136138895364) (lf 145136138895364)) (node (lf 1071961176664227982) (lf 136352864600136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 9002893888271801679880) (lf 61028331806735) (lf 61028331806735)) (lf 66528305913909)) (node (node (lf 14161436819) (lf 819741998096760862) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 7822239236948668891180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060220809366) (lf 6789140491931134230550) (lf 122060220809366) (lf 122060220809366)) (lf 141303956283625)) (node (node (lf 1286299) (lf 918844280247222339) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 698139315498287116) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 882806686732550200) (lf 17248821469) (lf 17248821469)) (lf 3326217)) (node (node (lf 100617059360903) (lf 105563719991326) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 91269867552806) (lf 4899528773) (lf 4899528773)) (node (lf 8121032777) (lf 1153056760375722092) (lf 8121032777) (lf 8121032777)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 15637733541) (lf 117658348077086) (lf 15637733541) (lf 15637733541)) (node (lf 7047028807) (lf 1098969578946330662) (lf 7047028807) (lf 7047028807)) (lf 136904835899593)) (node (node (lf 145140366778372) (lf 13087653934) (lf 145140366778372) (lf 145140366778372)) (node (lf 532525) (lf 123158993305676) (lf 532525) (lf 532525)) (node (lf 61028197523471) (lf 1098953083654291464) (lf 61028197523471) (lf 61028197523471)) (lf 112434676557187076642734132)) (node (node (lf 29139004465157) (lf 918841536971112478) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279136309) (lf 7896071249239915102252) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510272597) (lf 1153011674626949142) (lf 6510272597) (lf 6510272597)) (lf 1121531563521933496)) (node (node (lf 33537050976269) (lf 954873085252239432) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 882790748511567884) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 1062950674377523256) (lf 827459) (lf 827459)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 98967723868206) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035209) (lf 1107993270875504708) (lf 128107132035209) (lf 128107132035209)) (lf 7315497005)) (node (node (lf 7453250302387237781643) (lf 14227767363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 138553498501216) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 1153012773467504652) (lf 123159329734856) (lf 123159329734856)) (lf 134705544077493)) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 864791189248278582) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 1153052356557783062) (lf 680011) (lf 680011)) (lf 1153060609204125884)) (node (node (lf 1302685) (lf 116553870327875) (lf 1302685) (lf 1302685)) (node (lf 1564847) (lf 882790748645785614) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 8707800059272789360708) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 116560312827956) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1108013062084804712) (lf 59928820162629) (lf 59928820162629)) (lf 61030076637231)) (node (node (lf 774704907278172292) (lf 711654507528044572) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 1116978477548552220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933397) (lf 6125057700878335901710) (lf 5704933397) (lf 5704933397)) (lf 16712130775)) (node (node (lf 10671546503) (lf 107214061289518) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558540946620442) (lf 963880277192065096) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832804045) (lf 1062939679261245476) (lf 14832804045) (lf 14832804045)) (lf 17249050849)) (node (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1044920335634071572) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 140751447654470) (lf 15906709733) (lf 15906709733)) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 7449468943) (lf 12885540928) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 1153002877594271752) (lf 130306960629957) (lf 130306960629957)) (lf 16443662547)) (node (node (lf 95668115988618) (lf 954870333855924252) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505339063) (lf 7379481350381815316524) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 1153003977911222292) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121147449)) (node (node (lf 1515671) (lf 1008913531129298998) (lf 1515671) (lf 1515671)) (node (lf 8389140541) (lf 85221278531592) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 7674728331454972461094) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 90170355925028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 9003074071839315427408) (lf 7449927719) (lf 7449927719)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 95669054717996) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 101165472202808) (lf 57729796874309) (lf 57729796874309)) (lf 1117020816129425608)) (node (node (lf 13490004101) (lf 12886237248) (lf 13490004101) (lf 13490004101)) (node (lf 3691405331) (lf 14362001486) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 8781587002582412951560) (lf 1712209) (lf 1712209)) (lf 139104664576213)) (node (node (lf 10537312403) (lf 954870333990141982) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262908980) (lf 9150503889449974857772) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8120967255) (lf 1153029266813255702) (lf 8120967255) (lf 8120967255)) (lf 1007731)) (node (node (lf 1279055281468424204) (lf 1117002671837872200) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592303) (lf 1062934733606715404) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 9002947957855609290808) (lf 843811) (lf 843811)) (lf 3162391))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 112161863598126) (lf 11611234443) (lf 11611234443)) (node (lf 127556839309448) (lf 129752774836294) (lf 127556839309448) (lf 127556839309448)) (lf 130307900154029)) (node (node (lf 24740957888517) (lf 14362001475) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025198314593337380) (lf 6420241642551826022428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15034097864) (lf 140746884169740) (lf 15034097864) (lf 15034097864)) (lf 9150688575524852891828)) (node (node (lf 30238650327059) (lf 963864884029186092) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515701) (lf 9298113876334496874550) (lf 1515701) (lf 1515701)) (node (lf 1810635) (lf 747687702794911780) (lf 1810635) (lf 1810635)) (lf 17249001695)) (node (node (lf 1581213) (lf 123158389325902) (lf 1581213) (lf 1581213)) (node (lf 4362575929) (lf 1062934733740933134) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 1153035866970128452) (lf 1990819) (lf 1990819)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 138550545711156) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386436) (lf 1108015258624950299) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7449976937)) (node (node (lf 7527046286980775231620) (lf 878296495806578716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 6715389548831227346974) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 7674584203072756809742) (lf 7852433429) (lf 7852433429)) (lf 136905775308983)) (node (node (lf 14429642887) (lf 864790088998453300) (lf 14429642887) (lf 14429642887)) (node (lf 1548443) (lf 85221278965768) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 140748494782500) (lf 14832738461) (lf 14832738461)) (lf 141304224751841)) (node (node (lf 10773348927598900822020) (lf 1135024766928781398) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 140747891441684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 1099008059235991622) (lf 16443613413) (lf 16443613413)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 136352327729216) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 1153011673687425032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16309182643)) (node (node (lf 1543675923) (lf 1116978477548462108) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 810742496161595436) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839052823) (lf 7674728321559367811092) (lf 5839052823) (lf 5839052823)) (lf 13872496543863466164280)) (node (node (lf 12416360585) (lf 918839882200670272) (lf 12416360585) (lf 12416360585)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 6510338129) (lf 140748629000230) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 10847144912192639614982) (lf 123155772080156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 1062939682415673380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1153055658985029712) (lf 16040927463) (lf 16040927463)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 101166211170440) (lf 109962706092076) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 1098979474550980664) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091)) (node (node (lf 1006739467) (lf 13423108168) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 117661971955796) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 1153051256106614792) (lf 53331750412361) (lf 53331750412361)) (lf 139104933028053)) (node (node (lf 10537312389) (lf 1116999920575774750) (lf 10537312389) (lf 10537312389)) (node (lf 12416639157) (lf 9298276000423524368428) (lf 12416639157) (lf 12416639157)) (node (lf 8120868937) (lf 140747555258390) (lf 8120868937) (lf 8120868937)) (lf 1711436586065756220)) (node (node (lf 1302559) (lf 112163272900684) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 140747891376140) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1153052358839484472) (lf 1925349) (lf 1925349)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 123156980039726) (lf 15771984011) (lf 15771984011)) (node (lf 5302231115) (lf 17181139014) (lf 5302231115) (lf 5302231115)) (lf 139104127393965)) (node (node (lf 9887797121271134789636) (lf 15033172035) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 99517816152213) (lf 7379562406379015110684) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 9076861010750892507148) (lf 16309199059) (lf 16309199059)) (lf 66528440148023)) (node (node (lf 10256632915856606773254) (lf 1116987273641484332) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 9298059838636526469184) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 7674674287159932289060) (lf 1826971) (lf 1826971)) (lf 16577847519)) (node (node (lf 303139) (lf 138551552344142) (lf 303139) (lf 303139)) (node (lf 17248559293) (lf 140747891392526) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1153051260133146692) (lf 7047258181) (lf 7047258181)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3277175) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 12214452278) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082885) (lf 1099009161364930670) (lf 114912724082885) (lf 114912724082885)) (lf 909393)) (node (node (lf 43432789794823) (lf 819740898585133084) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772698647) (lf 9150359766565317345310) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 7674593210272011567118) (lf 134705007206597) (lf 134705007206597)) (lf 16577781975)) (node (node (lf 118209782145171) (lf 98961281540148) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 698134917183275016) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9002947946860493013028) (lf 6510338135) (lf 6510338135)) (lf 1157563659344150720)) (node (node (lf 12148056197) (lf 1135043458626453624) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 1062934734277804054) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1108019656671526982) (lf 16443547813) (lf 16443547813)) (lf 3309881))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 116561655005256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898083468) (lf 882780298453483528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329415221)) (node (node (lf 14161191059) (lf 774708756708950046) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 9076861015148939018260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141303956300009)) (node (node (lf 237595) (lf 1135012667535679552) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 140747891343368) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 9076861025044543668262) (lf 17248821471) (lf 17248821471)) (lf 3227913)) (node (node (lf 12282290311) (lf 95668115193886) (lf 12282290311) (lf 12282290311)) (node (lf 98531217821732469624815622) (lf 140748495478820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1153052362329145452) (lf 16040911015) (lf 16040911015)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 127555698213000) (lf 117659287601196) (lf 127555698213000) (lf 127555698213000)) (node (lf 7047028745) (lf 1044942876092203076) (lf 7047028745) (lf 7047028745)) (lf 1071986469458493610)) (node (node (lf 13624254603) (lf 13691805772) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 123159664394326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 1153003977374351372) (lf 5436448841) (lf 5436448841)) (lf 136905641074869)) (node (node (lf 14295408773) (lf 878297596391964716) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 7379562416274619760686) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248285167688) (lf 9076843001849941131286) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 141304224653533)) (node (node (lf 86441664369572064459407374) (lf 1008918477656555596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 738675560569667598) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1098986069003124804) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 1071971070926241872) (lf 15772246155) (lf 15772246155)) (lf 1135037413930401964)) (node (node (lf 95118293049477) (lf 16644595832) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 9150485866255372320796) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 6051207674188580175886) (lf 16309182611) (lf 16309182611)) (lf 16712130803)) (node (node (lf 10256777044239291965446) (lf 900827139535339566) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1007677) (lf 9298113881832055013440) (lf 1007677) (lf 1007677)) (node (lf 999920077649821850) (lf 7674728330355460833316) (lf 999920077649821850) (lf 999920077649821850)) (lf 140753998954686)) (node (node (lf 1351843) (lf 1117009263874179139) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 828747553519894548) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1062963868517138502) (lf 7315693605) (lf 7315693605)) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323589) (lf 140753864188020) (lf 130306155323589) (lf 130306155323589)) (lf 1657385143260479568)) (node (node (lf 96217938911371) (lf 918820090991370268) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 7896071241543333707806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 8560226076996030562318) (lf 990909030104334484) (lf 990909030104334484)) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 1135014320561684532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 738675560167014408) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1153051257985663012) (lf 6376054815) (lf 6376054815)) (lf 3219847)) (node (node (lf 125906229436549) (lf 98966515908636) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 140747555692566) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 8781695128555888640080) (lf 7986815079) (lf 7986815079)) (lf 3506491))) (node (node (node (lf 1188989884648439812) (lf 11543273516) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 138551887888456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 1153029265873731592) (lf 61028197556295) (lf 61028197556295)) (lf 68727329300533)) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 738672806958759958) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905641238713)) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 698140415009931276) (lf 12685058205) (lf 12685058205)) (node (lf 17248821457) (lf 7674728341350577111096) (lf 17248821457) (lf 17248821457)) (lf 3178765)) (node (node (lf 127005875364007) (lf 109961766567966) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 936839992360697894) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 1153055660998295662) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 12416508041) (lf 123155906297886) (lf 12416508041) (lf 12416508041)) (node (lf 4899528713) (lf 1107976778201088038) (lf 4899528713) (lf 4899528713)) (lf 16712016101)) (node (node (lf 1122439) (lf 12080930868) (lf 1122439) (lf 1122439)) (node (lf 167130062766124) (lf 136353133035596) (lf 167130062766124) (lf 167130062766124)) (node (lf 100949364644900102929465414) (lf 140746615734280) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104933028083)) (node (node (lf 46732801187861) (lf 86866653634590) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 7527172396562072010796) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839167561) (lf 8781397859094644441110) (lf 5839167561) (lf 5839167561)) (lf 1153058410315186360)) (node (node (lf 10478020865789331144716) (lf 963880277192015907) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9298023808193998979228) (lf 85221546967052) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827427) (lf 140749836959800) (lf 827427) (lf 827427)) (lf 3424531))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 100067235512366) (lf 7181033515) (lf 7181033515)) (node (lf 127557309112516) (lf 140750642962500) (lf 127557309112516) (lf 127557309112516)) (lf 68726792233005)) (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 138555109113976) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 1153022669072302092) (lf 123159329734856) (lf 123159329734856)) (lf 9298276040563618513108)) (node (node (lf 117110136283269) (lf 94568939372588) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 9298023804341949300790) (lf 12953526453) (lf 12953526453)) (node (lf 12765696389844098957338) (lf 9076897045045469675542) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 1153060608667254972)) (node (node (lf 12953313437) (lf 116561319460942) (lf 12953313437) (lf 12953313437)) (node (lf 1564831) (lf 85221681184782) (lf 1564831) (lf 1564831)) (node (lf 1925315) (lf 8781587035567761784900) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 140753058881640) (lf 44535388872717) (lf 44535388872717)) (lf 16040943791)) (node (node (lf 918820095354028164) (lf 878288799225069596) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 6789140487533087719438) (lf 46734814781461) (lf 46734814781461)) (lf 16712130743)) (node (node (lf 12282224791) (lf 1116988373153112110) (lf 12282224791) (lf 12282224791)) (node (lf 1564861) (lf 7896161336625625464904) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 1071946878650204196) (lf 16980353237) (lf 16980353237)) (lf 17249050817)) (node (node (lf 10773132750418740527108) (lf 1117010363385823299) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 1062934734143586324) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1071984262045827142) (lf 16443580645) (lf 16443580645)) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 116561118134336) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1153003977105915912) (lf 121509793800333) (lf 121509793800333)) (lf 16443662515)) (node (node (lf 95668115988614) (lf 963856087936163868) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107859607) (lf 783720898397323308) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 738671707447132180) (lf 1761367) (lf 1761367)) (lf 8121131113)) (node (node (lf 12416376969) (lf 1135007169977540662) (lf 12416376969) (lf 12416376969)) (node (lf 4094074925) (lf 936833943771676680) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1153029267886997542) (lf 14967038111) (lf 14967038111)) (lf 3449251)) (node (node (lf 10846928735012479320070) (lf 10469621788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 936838887815544859) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 9076861048134287851600) (lf 7986798663) (lf 7986798663)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1138821) (lf 1138821)) (node (lf 15637880997) (lf 98967589650476) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 936849887965347896) (lf 44535120437257) (lf 44535120437257)) (lf 1925227)) (node (node (lf 13490004101) (lf 12885450816) (lf 13490004101) (lf 13490004101)) (node (lf 7717969971) (lf 15033172046) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 1153035862943596552) (lf 44535523156041) (lf 44535523156041)) (lf 139104664576181)) (node (node (lf 12147925139) (lf 963857187447791646) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058732695606) (lf 9298077842039919706156) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120885321) (lf 936831191234428950) (lf 8120885321) (lf 8120885321)) (lf 1007723)) (node (node (lf 10537312397) (lf 1135017065582231619) (lf 10537312397) (lf 10537312397)) (node (lf 4362592287) (lf 1071941932861472780) (lf 4362592287) (lf 4362592287)) (node (lf 942187) (lf 1153035866164822072) (lf 942187) (lf 942187)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 11677581358) (lf 15772000427) (lf 15772000427)) (node (lf 127557309112456) (lf 130852286480454) (lf 127557309112456) (lf 127557309112456)) (lf 139104127590605)) (node (node (lf 42334217805837) (lf 14362894422) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 7527046286976412385308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 8560226075896518934540) (lf 1728595) (lf 1728595)) (lf 9298262528114529304756)) (node (node (lf 47832446984211) (lf 1008900885470511148) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622837) (lf 7527172407557188288576) (lf 16711622837) (lf 16711622837)) (node (lf 1810587) (lf 7674593222366639472676) (lf 1810587) (lf 1810587)) (lf 17249001663)) (node (node (lf 1843357) (lf 136347495546947) (lf 1843357) (lf 1843357)) (node (lf 1441187619047702584) (lf 1071941932995690510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1153049061109858372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3277173) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 105565330604086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12248998395249496195084) (lf 1108015261108060268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7449976913)) (node (node (lf 918828892453707908) (lf 783712101566103580) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 8560027918612425900046) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279)) (node (node (lf 14429905047) (lf 900827139937992756) (lf 14429905047) (lf 14429905047)) (node (lf 1564851) (lf 90170356359204) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 8560226089090658467876) (lf 16980353181) (lf 16980353181)) (lf 141304224751809)) (node (node (lf 12148121765) (lf 1117015865977405536) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 747682760361295894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1108015258624950342) (lf 15906676933) (lf 15906676933)) (lf 3178809))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 138551351017536) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 7674593206973476683784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1108019665060905138)) (node (node (lf 82814444134824463330082835) (lf 1116999920441557020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 7822230229749414133804) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667543) (lf 1153029266679037972) (lf 7986667543) (lf 7986667543)) (lf 141303956300021)) (node (node (lf 1515657) (lf 105558351306816) (lf 1515657) (lf 1515657)) (node (lf 8389107757) (lf 1098963530357309448) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818512) (lf 8707800042780114944038) (lf 193520556818512) (lf 193520556818512)) (lf 3383707)) (node (node (lf 12282355879) (lf 136349911810076) (lf 12282355879) (lf 12282355879)) (node (lf 47834058006599) (lf 1071946881670430756) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 9076861061328427384936) (lf 16577798375) (lf 16577798375)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 127555698213028) (lf 112161729380396) (lf 127555698213028) (lf 127555698213028)) (node (lf 7047094345) (lf 140749837656120) (lf 7047094345) (lf 7047094345)) (lf 15906726059)) (node (node (lf 5033271307) (lf 13422362691) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 123159530176596) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 1153052355618258952) (lf 5436465225) (lf 5436465225)) (lf 139104933028021)) (node (node (lf 12147990677) (lf 1134993975838007326) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 7822230230848925761582) (lf 12416639157) (lf 12416639157)) (node (lf 8120967241) (lf 8560226081394077073430) (lf 8120967241) (lf 8120967241)) (lf 1711436586065690684)) (node (node (lf 10551960965571011592206) (lf 954875284275494988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 698139315632504846) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1153055657374416952) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 136351119769646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214667) (lf 17180876870) (lf 5302214667) (lf 5302214667)) (lf 1135037413930598604)) (node (node (lf 95118293049483) (lf 15033983072) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 7822284264148849655836) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 1153051256375050252) (lf 14295916691) (lf 14295916691)) (lf 65428660084791)) (node (node (lf 10256777031044682629126) (lf 1135001675037114412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 954868679756595264) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 9076626836764408348708) (lf 1728715) (lf 1728715)) (lf 16577847487)) (node (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 698140415546802196) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1153055658179723332) (lf 7047258149) (lf 7047258149)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 116560447045686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1108016360619688046) (lf 130305886871749) (lf 130305886871749)) (lf 893033)) (node (node (lf 43433863667727) (lf 864776894858919964) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 9297933719155262193694) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 1153022669206519822) (lf 121510330671253) (lf 121510330671253)) (lf 16577781943)) (node (node (lf 100615985488007) (lf 963869282075697204) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 698136016694919176) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 9076734923155465437220) (lf 6510338127) (lf 6510338127)) (lf 3162371)) (node (node (lf 15369412773) (lf 86871887822876) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 1071941933532561430) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 140753863868486) (lf 15369543845) (lf 15369543845)) (lf 3359035))) (node (node (node (lf 747680011046158471) (lf 10603749406) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1071952929991475342) (lf 117661166649416) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 7674728314962298044424) (lf 61028331806791) (lf 61028331806791)) (lf 68727597867093)) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7379517379178834346028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1153055654958497812) (lf 135804116164759) (lf 135804116164759)) (lf 141303956299961)) (node (node (lf 253979) (lf 1135014321366990912) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 140746616168456) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 1153051258119880742) (lf 141302345474257) (lf 141302345474257)) (lf 3260681)) (node (node (lf 15503646887) (lf 98966650126366) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 828753601303609382) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9076897092324469669996) (lf 16577781927) (lf 16577781927)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 127555698196616) (lf 123156845821996) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107132035269) (lf 1062957274601717828) (lf 128107132035269) (lf 128107132035269)) (lf 1941613)) (node (node (lf 11476787339) (lf 639043) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 738667309400621068) (lf 6510223437) (lf 6510223437)) (lf 139104664461525)) (node (node (lf 14295670933) (lf 810742501865848876) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184567) (lf 7896107279136445759534) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248956272712) (lf 1153049058022850582) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 139104664527037)) (node (node (lf 10671546511) (lf 1008918479804039244) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 738668412469018638) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1107993268392083524) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 109963242962996) (lf 3020201997) (lf 3020201997)) (node (lf 1053954476615417994) (lf 1062977065811017832) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1135037413527748780)) (node (node (lf 112710479093893) (lf 16912769148) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 9298059818845317169180) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 6124994650483552600078) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775538391)) (node (node (lf 10671546515) (lf 918841538044854318) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 9298122889031309770816) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1153029267752779812) (lf 15101305045) (lf 15101305045)) (lf 140753462083774)) (node (node (lf 1368227) (lf 1117009268907638868) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 882790749048438804) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1071971067906097222) (lf 7852564549) (lf 7852564549)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 3154468879) (lf 138550679928886) (lf 3154468879) (lf 3154468879)) (node (lf 114912724033677) (lf 140753998405750) (lf 114912724033677) (lf 114912724033677)) (lf 1990771)) (node (node (lf 96217938911367) (lf 85767142006812) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 900806792127774750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 8707800029585975410702) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528440393785)) (node (node (lf 1237141) (lf 864791188510081078) (lf 1237141) (lf 1237141)) (node (lf 4362575925) (lf 747682759421771784) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1153055656032239652) (lf 6375989279) (lf 6375989279)) (lf 3260675)) (node (node (lf 8412526040113556504708) (lf 100066027552796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 747687708499165220) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 9003056057440805912656) (lf 7047274567) (lf 7047274567)) (lf 3522875))) (node (node (node (lf 1188989884648439812) (lf 13087637548) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362461229) (lf 13690847308) (lf 4362461229) (lf 4362461229)) (node (lf 43435743043599) (lf 936823494653034504) (lf 43435743043599) (lf 43435743043599)) (lf 68727329169461)) (node (node (lf 1220629) (lf 900806791725080606) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254360342678) (lf 7674584207470803320854) (lf 135254360342678) (lf 135254360342678)) (lf 141303956185273)) (node (node (lf 1269907) (lf 109956397858883) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 738675560435449868) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 8707746009480191049784) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195149)) (node (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1044926383417786406) (lf 40136939708425) (lf 40136939708425)) (lf 136904835915977) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p31009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b41fa83f10a3e178c2ab8d5304e23c34166830f027a0eac3b7819a8313350402e8d3501061dec3f088030986355c03c8189079e33fa261c3bd0bce13ac1fa43cf8be206fc17981ff1e8e3d8453d41899a820174041877b0fc22074401877310ba1fc41de807917d22f9c2768f3707e214746ab848308fe13047af8d3d085200c41e78f490986132c2258d550a4e33a465086f1103e063c4368abd0f2206227afcd4109da04ac2e48d351ebe0f0c1f58f63809e05c27afcf5f1ec31bd46ac4f5f837e2a7c7a386d91e193d7641487bc9eb714cc2354f599da620f27abc02d02be33a27aac26303d53d4e38c8f518c723d3e2d286a69e930eec2df84c907a13d1e0f981f103de10bc3058c6b07ee35047a38d531a82178c02e83bd1e923d3677d83f49e97216c3b880829e93350402e84e709da13ac67f8d570db6198c6aa80830f13178c02e87730ef621743f0878910060fcc2428ccd033e05740af80eb19d2133401682a902153d1e635805d01061dec3f088031e9213ac7a34f49877a0fd42f38f479aae3d163958d588a03191c2d744ff89fe14c42804f43896613f27a0c6630ba616ba79fc16919d13cf626583d09c2b0f0c70a4f3b85b23caa79cc2cb0ffd3cde2f384f307e93cd678e805d10863cce04082fd90521de217dc2fb069e0bf2788c03f1e213b160da8ec49e631a9c14a863e9e5706dc79548538f721e1642987849e5f06dc0f58f2d9dd20202795c5e100ca07b2794c6630de61b6a793c1b701da0b540f6813b0f760b2e423878e858f0b2c1a482c69e4b05242b384fc9e4704642a484de8d63107c2e4860c8d571b1c74f463f8d62165c355463d8c7e165431e4f21868e1d1439f4f1f8946150423a4f1d8bbe17f278dc4d30a793c6604c80c49e2f198c35442e58cc6174c35442e385ca0b8c1ad4f15873a0bd2789c5ad004d377e7898ddf1e2636226efc6e91bbd21163f08844839706d401a824503953c4e37586e71b193c4604c80c89e1f06fc786c5f703fd3c2e1cc8e6a8fbf0d143f687de8f9b21643e64f0984a2096411680c69e0f02640634f05830205ec0634f03896a19ba426c85d10993c0604c80e09dff070411680269dfb0fcc77dced901053b7602e8edc9df30b5c0f64ef784b6192a77ac5eb07e70ef41f94ef3877a01a41fa4ef18f5e213e423884e9ddf0a441ad4eed869a0d641274eeb837e17d42d74d6b80b601746b54ee981ce1dc2773c34d0a793b961308a2e9dc73b8c526867714893b8e33c867b15353b8603f87ab8f563b7e42e87728f87214c3e14edd877a0fcc76dc07f1db31fe442d87709d2f006474b4ed7845609ca42bc363075d1d9e3b388569dab0eec1e74ed390b61fe2768c52f0a7611b2767c1b503951c4e38587129d9b09cc3254ecb8bda1832764c3bb0b6a10341e74ec78f021eb2332c6650a793b1615285b700720732761c5b5082217f2760c30d0f6a216c3e74ebf8d461c9275ec1490ace068a067c569074e1cfa065c0cb001e033a75dc54507aa11b275cc5650db21cf275bc177072a035c0cd4eb58d3e1a342d7462786de189c38b4eb38a8e1a543944eb187361cfa0c5c175099a062a757c54b0e4d3ab639287270cc617342d7475d80161d743ad4eab8c3210fa754c6bd0e7a14c43374ea7874a1d02752c5c907c93a8e2db81ca9d430c943834e9f87421cea74ec4d109aa14f274dc1831d3315ac0d94e97803e038274ac29906b53a4e2a284709d231a743824e8f85220bda40dce810fa11d863b0881b0a391f4e42387d29d1b0f0c0de8051004d3a2e259853c9d1321743c44e87975e14f2742ce81107d3a0e2eb805107d11fd641487f49d0321743d54e7f833e03923d9c0f306b51d963b287b2814b06040524e7d908e206a73dc0a101c139c60e880268f3b39c43ce4e79891239de3b487a28edf1dbc3ce4e7583fe17d42fb87409ce706fc0ff480d901a39c6436882a9cdf044408e80269cdb16943544e6b845609e2734c54509b9399e2ab84890ede2032732ce5b0add398e2a084a308d91fce3f9878190a61e02730c86d10191e2e423878a9cbf198c3534e5d8a8211b2408c85d0fe11da63b488108edf1dbc415856e9cb7218441648158ece205272cc7f510521ec272bc3751c7139563e388590f29394e1158e2e9ca3182c3834e4f8fe2217441f4e4d82fa06040704e4b850628aa38ac67906d61c52724c6130c71391e3e3885910c9391611582749c8717bc3064e41845618cc0e982509c7f1dac4344e3d814e187c71c48498ed22122711c36d1c4538c61b48e309c7707040e1835a9c7308ac12a4e37887614f271ac3830c6a1ca2719c70b0e2938c638586790e29385e1c58e168f8338641d747938fca1d66431879284531d643e082289c5f073c1bd824e9c5b1f943e2c8630f8938ae1e283c70a7938a644c8895004d389e1f080269c4b03fc33884de9c47188c38b4e218522387e115837b06b538760ba818a9c370a1450a4e1990c21f9270bc28b05bd38562e983ea8fd71ea4073c85b0f690396072801701cd1db63b687ea906f1d6441b85909c2703c40134e118966137a707c1d50435218643188609c1b01ac0704e0b8fc63826436879c8f4b20cc3d2479986f609423b5c76b0f31381e51080af150d381624c85570add380e0ba8363031538060bb8559071e06626ffc43908d5) (ReplayFast.packedGroup 6 0x388240bc8330fb91efe3f087be83130eac0b481888ff310ec2384189831205bc1d543eb8aca3a9a0c4cd41031234d4375840519d2177c1de83ab1f0a33fc27683f50ff2216c40b851d098213342658d551a7a174c1e1804501220faa7c2c16307553e0e2f986130b5d393e01d8ec31c9e3cf61dd85b51e793dfe0ca81b29ecb0ef47b24f298bee0ba47944f758cca14f407c84be9e37007c09444d789ae3c6a1e8c3bb07a107b60db81ec9ebb06dc2f08f5c8c230dfc1ad426b836e1d6c13586109e1b17cc32f42f380ea06fc1798f0c9edb17347b64f6b809e009a635c7e10ef600023bcc5b30dce3c721d5cc6b1a8201740c4841d0ef2130c1d54f55836e3d526abc5e119990eae6ab81890ca60eaa7afc6150a793cfe30987190c6d2116422877a8ef3062420487790ff13c9e774807a9a9f01947934ad98a8a137a0c4cd410312353c56c8407042631aa3c1c85b0f0534be00f80e895b335040c48d3515b234bc2038c6b1ed617ac03484ed1e4e3cfa56cc1891a9e101c1058c6a8faf21b43eb83448f1f1e3c42387768b1b0b540db826100023ba40f341898312353c56c816f1a9e16340c44efb86f60b22666c1b71df5163656c81650b1a34bc56c805519fe31ac6a085eb077a13b41fa87f910b61dc40b58ce9194300b4040458d95b2015403a80731a8233fc6358ccd09da3d7c01680ed0b1a01f256ccd4115b201bc03680551a5e17ac69a8cff077a32827b0c4ed1ee91e362e280828eb7178c24283f28b1b1dc442d878d0ef61f84401877310ba1d6c1de83f5026e0fc42c680d300152b6669a8d4100aa3dfc03a8071028a05340a58d2f1e9a355c7b08d3518d633347a68d570bde1b6c3318d550dd2057c6aa85eb1a6a33a4163802d05522b6479780d71db93e062d2864a9eeb0ef47ba4f7f9a8233fc63583bd00aa00043bd87e110063cdc6ab84ed07ea178c1d54f758bd63dd47bec2d5079d139636682fa89c3138429584e49e9b01a47a64f7b86ea093a7b3c6cd09fd06266a7818918d605bc7b34f798bde3ca27bbc3c307d53dd655e83f48ffb0fcc3c2c0db0f0a1ff27b3cf671ed53dce2ca864a9ee314dc29984f899430b542768ca107e93dbe78a839d06aa09ca7b3cd4100ce34d41de820b1a5e06dc2f582d51ece07b27b5c16319fd3da61a582729ecf1efc3f088031ecb13b41fa45878b0e16047aec2d503d920e61e1804b10713d362618abd0109206633086b8810b06dc04247f18fe2132c42e88190a413d1e076813a9df306547804d538b42168c0134d51877a0b6479b8ca1879e2af67ae880090a31fc442e8788907311a41f4446788ce116429e47d584b6038a0ffc18f008e031a0c4cd4f03fe06223bcc85b0ee200020ffcd410faa3d840ff46458d7a16ba2dcc05d09851616333835a83ff16e46a085850b6207fc697805d0002161c2c0877910521ef40f5825b0c8907fe7b281bf1a8201740ff45859a8216142dcc5ef1579161602e8d510b723554000877b0fc2200c2618d570cc616142c0877b0ef21f8441488030f7a0fd465084e709da3dac69747b590b621423c4c77300f91ade00f80cc8c8b098c32f8d52810b17a477c40838c2618ea000c083000202120c4c1891a9e35041de805d1e8e34bc0db85eb0c8a2af42f786f90de234d46aa82eb19fe020c3bd87790fc220a440187bd07ea0f3c0f584e7059a096c32f87891aa5197e309864a8c8b35042f5805d077a1ed469a8645005a33a47a684ed1ed119162f581b700ba0ef403f8edd0ee61dec3bc885d0fc220a441c88030f7a0fd41e781eb04b6197c6ab86b70b22183c3228d531eaf17b4325465f8bd606dc0f5825b077a197a3dacd410bd601741758cff1eae17ac0db805d077a01fc76e87730ef61de442e87e1105220e440187bd079e07ac16b825b0f693d1e6a78f471a820174041877b0fc2200c2618f669e8f353c7b28d4f0be206fc6a0805d031217140ffc07901061dec3f088031ede07fc7a3860c9edf130c6ab85f1077a0bcc67f84ed07ea178c6a9861303de192a7a9cf530e3208ac717863e8f6b355c32fc5ef1942169432f85910c8a1ed27a7cf4f0c6d3db633187190d4d3dae36d82f319fd3da60b08cfe9ecf3d846ab4f65841234d27afc16b19d13d2e3ac879e9e8b08cc1ad4edf9dbe1fc26acc0311e912fa60db85e905b207b20c4c1891a9d1ed63258d52879f06dc2f581ec85d706dc16a81ed1e961ed20c4cd411aa206246ac8d3505d6082469742eb9a8201741de85eb157a2fa46ac8d3505d617bc36e805d079e020a77dc26103d5356636e805d077a1b9437480831ab2355c6aa877b0ef217bc33187e11052200c3de8ca11a5e3bec1798cff09da0fd42f1872b1aa53bee1de86db0e56139c6a985e307e932861de81b70bd607b41fa82cd09ce1b6a5f4ccff09da3d325f3c25b01d10f3e2f581b7077a1dcc3bd877910ba1f84414883910061ef41fa81eb09ce096c1e786da957b35043eac05d1aae3bec261461190023d740f541899a8235440c48d2f0bd606dc02e80830ef61de43f0882910061ef426181eb1aae098c1d543cf8b4a197c32585910c22354a1d5cf451aa506261048d4100ba34d4041877b0fc2200c2618d570ee2216c3c6877910521f5440e85f1037e062466683ab19fe0bcc0ff82710ca2354a1d5cccd0986355c0df83bd17ce)) (q (ReplayFast.packedGroup 6 0x17e410b8cfd0ffd353e7628d449a970c341528d44826b0264035820d040608446c88d751bde01942f08f5d05aa1bac3dd80e7059620f47618db31d1a03ac77c8134930734840488983014e356c1298035047e28546a38db31a7601140b483011ab633d407682a5141e071c16387af0ba61e2c7bb84c10215260e1018d751306373a6a4c5c31d9e39641e84d4787f6373a3ffc6531be51d8667d84ed0ec21ffa6a2c16919e9350e3c587ae930717ac0b7816302d23644690898319e934ee0b78d9085471dcc3b88e8101ce073476781eb03da0d9c151822307221d7c3e582de88eb016c650446f88de14b423a4d378bd601a413184771de9331e01d8cc69a6717ac03480e71a5b1f540f54d03953e2a8c680c505153133f613885f51ce533ee0338f6499f31a1c2d74785872e0ee2031c0630eb609943c24ce78cb60622669c2910581334614c8f02999f08cc2d74ccb89b20fb2664c59d0c6d1fce2dd8095006e090c05987f31da9331e26583cc998b0e841ad4cbd8a861c8265dc7dd0f211fc63f88822812f024404b4c9f8a7e137264dc06119a52e7e2a0846a9737184c4234113822603f25a3c0371d912d162df83d0965301142e483e881b7098406d4097812e058c5948b45197a332c276806702d205bc65d820b198e331416a85eb1e8e3ce41fa4b459652025c0b1818902de082c5a3847916862d125a3cd3319fa34b416a826114a23dbc5154b4580c63cd467c4b29812e058c0c48b291a022d0e2768a769653350c0c4498389da353a04bc1891c46025c41c898296332c840998b189307062420086591a8915b65218a910612299228cc5811da9025e04b81630312388c28c8c9b199232f42238ccb09da2d0c0b48cbb09962ca45a345198312025c711816302d215b402f81890a3234ec64f8ce7077600dc04a844701da132c1e687ef0eae25e44c18b298a8a261e26e853708d915b66a38cfc8a3f132c53a451988f213162768b44812f058c5948cbd193633ec0c48097199e332c276816902de32ec663820b198a0b4e2f58d4e812f32f45cd8b9f008a332c1de806709da177c4c383f50ff61ffc1658e7d0a3215b40b4816f1976331c07680331e8e1bac09b875d05a6147404b819b098a1e9c29345198a3e146437384c119a12ca667d81891a8e34dc2e480451eee0fa40b4816f19f6058c0c48cfd1a6629cc681820b1a5a352416a82fb1a9613bc5944d4788f229ca69bccfb031229cc23c8d429a03196c6804d0388f611e46a34b4b89b23852595cb4b02662caa67dc18919f610046654cfb9a6e082c69b80450b920fa47bb81630312084c0b48d031a9233ea7b0c569034535262a285c9078617b46a484df0a6e12d423886130cbe16bc1d281c104e535262f685c91ee9340e7b0840105f6327c6738d2d1a9603b42f48d0299f717240c48cfb0bde3dd47b682c70802339c6a38d4908f60aa45214cfb9ec2100467d4f758de2183267dc2fb193e339c6a38d2d012a03b401985e519f53db62008d329ec3100467e4f538876029270bcbe50a7934de70b81889a0702540198cfb80c2340c7a98cfb05b234da681c0611ea60b5416b8d029ea706dc44581ed0ec61ef27a0c4471da9355e0308d569e6f17840f54ec9888e3b2279ac5eb04c23bd673a8ef49d47173c1f44cd39f0e17ac1308e7499a33ddc2e98cd290a711e423b8cd081b7036c42981ea9ceb200c3df81ea9c47102c2008d3a9a87196c6a14e218f16002a70bc4170802350a6a8c5cd1ea534f67158f748a0317cc280486d80b63cba431c4091e6909ae2f1826a90bb01a47b0485b837e39d242cc3c31c411de6202877890ab015c6ab484b80b633322c3c0650b0d211e1e18f40907701a46a84833877a3cda418c0691ef920a60da8ea28c4f1c2c313419b82ee066a0e4c1b50391071e0da81c6839b06d40e6418d82ea06320c3c175030d0f361dd83cc87a70eec1e948278606385a0cec177033906660bb8198832f05dc0cb41e7836e079a1fac3bd07e907ae0db81ea83d306dc0f448258e16388a38ac70b0e290fc61de83f08e2f1c2c38b4823882234f23f6c6ef1ed91e9e3f687a68f371fb43cd47db90661f6a404c83310611f8641988088ef71f843bd476390521d8a400c8291001201e425880681df216407747c790b21f1a3ecc8630fb11d7e431875e900b218c40247dd90da1f723e4c86d0f91208642388548eff21743bf475790b61d5a2c8c83b0b21149e4138526903f208c29347dd903e149a3edc8250a4d1f664108526868b1f741a247878fb60d123afc7d9068903be3c380ee80171d7c00547578eae002a3b1c76300153d4638c85cd1ea13e1e2f580691f0b11e41f9475b80c61d6a1e7c069079d16e620385b8839716f40e54ef580d23bd2790c5631e413af60be8ebc9d570f147554eb78abe3ada752c3c31d4903f60bf80fc846f070411b443f878a10fa0c9c17b0325077e0de81de87cf0f0c1f343ed87860fb214ec1c3053912fe1e384be834705f40d14f3d86e238ca1f4c3c307d10f961e183e49d730e8475c4e8387863a0a71ac54b1c69393e03180691989388622f83e89a8312cc27c41898756058c0c44cff827e009a12cc4111c9d062667f818900ce3502129c2530696096240bc527068a205c4124d5588223cf269ec03b1e7934d630986369073173c41c4ce9873a) (ReplayFast.packedGroup 6 0x1ffe3ff87b0903f158c39e458d806221447a44437805a328476f8d5487e3133c5a240ef80b606dc018875d086e03ae2458769103d02c63b88ed319f5024e1f8816b1b2202c40338c9319c6015c0498d7501d6163469040eb82be0fc2058c0b11a8e36ca058c0b1196a03bc6f784811bce3dd407540ef80ce324c20e80eb9f46024c6ba80671926338c3b880e701d621546f740eb8ee23b4c0588cb5012635d467184811bce3dd47c38dce81630fc402780931aea338c0338c93016237bc2f080eb169637dc2d9841d0dce3e5c42285fc81d7024c6ba8067192602c46f785e119c60fdc7cb877101ce015c0f680ef01d636423c3c59f1f0103be0498d7507e20b540af8d2081d705ac1f840b199c6019c649802b012635d402b8dcf0bd6101c058841f1bce3b6c07540b187e2019c6498dcf080e024c6ba85eb077a172467180950056013c07f81b700ae313462883e908823e5c3b987710efe1d740738ed3016602c40f583cf19f60fd41b6826704d20a3427480ef0f0d1eae01684130f7d071e15281c687e30fc467a46b78bae3e521f8c067192600b4671805700f6024c6ba80671926338c02b877101ce33342f58dce85cf1704155807b0f560732049c0931bde338c23e85f51d86348435b8db3041236447c480671926172402b802f05ce0a947ae82a719ea1dc46fb84d9009e3b4c7bb83f7083e373c6f384ed08f20fc235bc0931bde338c23e85f5041236441028d5b05ce019c649803119c6015c0498def1a8e01f43b98e81040a356c2e18d4b196a024c6f786b70b863e2235bc29f00ce324c0188ce300ae024c6f78d4700fa1dcc740881107a23b5426084410f7e33d402382051ab63b3c11c818f0d6e04a2761c0931bde338c23e85f5041236441028d5b05ce0a940af8cf49a7b199c14e42e780ce324c017805700f61dcc7408f411bee1dc476981cd038e16042e1823f1b6632d42408de701d604267b28dfa81d7019c649805707ee3e146e740939b9e177c0338c930812338c02b8fa30ee61dc417e88111da6210c1fa80931b6600c42da8ec30a120f42049c067192610242ef8ce300ae3e8c3b88ed319f6348403a83f308f2379c1fa84e705fa210c3c187731d020ef423e85f50212364410082e71ab639cc0b081b5005e16dc4148fa104b633d478e8239196a1424025845f012603ac0048fa48213019c6498ce300ae10247d182fd10861de46fb85df0ee23b4c1f984791bce33ec69083f509ce1ddc73e85f908fa313c18086eb043e37ec08484c109aa1344290856b1a7a12aa7d2c0d9032a057269ec4550e6214f2084c47d189e3e7c22d84550e6234f2049ce890eba0424049818301993e8e033800119253e862db8d4a9f3f175c02883ec9d5702747554f9d8ebe1f941d74f9b8c3608da7ccc5a50b2a1ab27cbc02b00ae01fa7cac0511eed3e4e04087731d02352a6a1cd4303993e462208ed49df3210c3ffc2fd000111f623e87fe9be713643bc8df68903172420f848088fb019c6498dcf080e37cc6e785e300ce324c02e847d1b66172477c8d7504c634dc0f58de70f7a107c17e848100fe00ac65a4ef988fa36cc6f98dcf0bc6019c649805d040a356c7c8802f1df2379a7c8c5c9083e120465a80671926356c017807f0ee63a0411f8d4b038e17041048df71b220a9467a8f8f809e2d2a240c04b10b111f66f98dcf0bc6019c649805d189a31440188edd00fe11f424084770ee61dc44088e8101ce3b4c7aa83f51aea08146ad85c31a963e361e88ed509623e2e2288807103d3e261028d5a9efb17046a54f7580ce10646494f558bca3d527b7c77100f53db60338c93005e083c6ad4f41854e3d027b2c5c70df618327aec06700f6324a7acc2fd00f53d1e2e18ed49e8317040e64f398b863d0279ac5e300563be623b8edc9deb047c1624ec98872187240dc81b0619350e6a1810a9047019c649882307fe012c6d94e85805639d2411c06719260fdc20183ff104539d602b8edb0eb51df63ab877d0165353e1fc8c9a9a9700d411f8ece807700ec15281cc9a8b1f4c188406580ca0b540f64d3b807a0ff40e68e851e3934b629484fc93070dec71c4803823e38423fdc14301f91d9601e85c30f7e0a943fb876503991f5603485eb1ea91efe26583d0840f10446a4406782c6373c690806719c6017c4c18cb509da13fc3ea87bf1aea082c6f782070406177c2028d911ab60fd437585b71a951efe276805f007e09842f587fb1bde34b440187bf106234ea696c4ed07ea3b141fd88239bce36cc2e488588ff717ac2028e7507e91f561fb8d2109da338c02f87d51bde177c1fa87fb102234b46f384211b66208c6a24d2d9a4213b409a8ce28fab34842768ce3084a379c09ac4791519019e4c18cb51a4204d46ad87d507ee34b46ba8207041636446f786eb0b6e373c03384ed0bbe0fd46a5cf591e3934b61fb8dcf00ca026403584ed0bd60fd440187bf1a591f564c18cb51a7601ac01f80991a42352c36e86eb0dd237bc6fb820b0b8e35d403282d50faa1eec1658d4f0c193b16276840107e9353e2d085a3004e373c07584ed0275352e0358d21026a02646a587d10f9e3a040738ec51a9e37bc1058d7500ca1f563ea81e69a9f353c6ad4ec580d60b3416a8d75041633f43ffc7ff1bdd352e6ad8d4b059a3b1416a8def041635d2762c30100d6))) (q (q (ReplayFast.packedGroup 6 0x9cc80088f7004e249c47a8be7124523de0be8929124a23dc5f3c0d7174a112c5bc491d869a0d6412a86e3030205fc1e180270b52168c245c35906a6192c7268272888705fc0c08b8d0886009c0de8bed047e0d341ac825510f5110e1a6835904aa1b8c6008b8d0c8206040be83c3183e30b401b85eb00d2110c5f6823f0b863b3c24587a88887300461680690bd60f0c60f8037030205f42218c3f04222dac1ff807f0ee2122e0738ccd1271110e6008c2d00d217ac1e18c1f006e2d441ac817302f60d4c1fe85b517ce1fd440083d11daa2d1c1f983f5088612c42ad87d9101e122c068826104e62344057891c97cf01a42f5818102fa1ef46ab893983d62f9c5d646e382fe06040df8027078624e45c68c1f185a00dc7998bed0402080c1028c1116d630fc20a805d0bbe16d403f82fd108617f43718c530e56313a799c23f10fd24e6297853b078611cc8028241124a4024801852f0a760f0c2398241124a40245c2803d170e16f42fa834d0c422e5449c87291eca082c1fb8ecf16aa1ec402e8f32a01309042de83c30bea0d3429780350896306432b8c1d0c42309c49c87291eca082c1fb8b6300ba3e4a802c3c3200a090c492844b17c60814803c657183940165bf82052007195c5c5500182fe060448e891b004d3ffe1208b7e9d7f151c1bf8ebe9ffb02bc0c64ffb83de0c8410e4ff9823e3fde19681709feb14442898a7a9fe70f1c27d4ff1892202bc0c68c511f693fbe2e785cd09b51f9e3e687e69fdb186429e4feb896613727ecc2bf1fb13fa61e183c508d53f9e34786a10b5d3f962e98f8f1eee3f8e05f81928a6714dc29984fc9fc3368c64483ff1b753f3e3858fce9fbf0e143924fdd9d5614f21a1c54f06853f6e08b82c69fb317540ef4fd783e208527eac3a504f71b142b2873c84ef09ec1a882769fa712c43ee4fd183de0bea7e7cf890e2d3f0e36c8fc29f9b046426e4fcb8ac61d247e4c3a50e7d3f062a18fc09f8f12ec07e4fc586f21c9a7e1c14f05f1373e07f8dce9f831d443934fbf857a1aa27dec669097d31363358c4c9f771b1c39e4fb983de09d27dbc28b060a0ab21a1c3850e4d08ee1a1823b0559356e33f8d5a9f6b10d42284fb38c7e365a7d8c74d1f5f1a5c3924fad8ac61d023b1c1fb1e2916463b185909f570dac33f8e329c27150c1c185630e8a0e84393873d0e7e18ac7094fa984563e9e1d282789f4b073c1604fa38be218327cac5cf1eed3e263ed88689f0b137c7c0c53708e13dd62a187249edb1f842264f5d886a113276cc11f09bd3b0e1458d5b86d6356c7194ea38f9a1e82723c5d307d1384e2f98eac9bf712dc07e4df78abe035c0ce4df38e3209426f7c1cf0585379e25984fa9b9f19c41624db3886a122a6d8c073004d36460e2824e9aeb029c30f82549ab7391c1574d5586aa09426a3c35104a134ce33b8e329a4319dc79e4cf5873209e265ac28b0fad324e083818698a3201c3cb47e18fc221a25a5c43f0a7921761178636908b136c411c04f1d45186e2e686a90b4a18da2cac1ef04e5135602d84070bd6020476c83f488fb170c6a541ed9e820a9c40d41098b8e17246d840f180ae01ea049c7ff0075019e23e80f11b9e21140498d9109aa07b46a385ed00ce324c040877101ce186c325859506721832049c4d5012607b423e80f11a8e21142f68067192602043b98e811e8204246fb44d59b9e019c2038c928127373c0338c93080e21146ad820f1b22019c64980931b9e08146ba85eb03da351c5a5886d0ee2096c0738ed31a6507b60498dcf108a019c6498029005e00c4016802b1eda356c6d98cf5196a36440de8205078602644118d7510ba34840388e1281e303c41fb8fa281e321140f68dcf0126019c649877101ce1354017802d00563db46ad8cf5196a364410280991aea20c4690807101e23a3226ac84503da373c3b880e70c363b4c20f8de707ee351c04984d51b2208246ba85eb079e3b14628461b9a8e024c23e825b04e235d4308c5eb03d5135642287711da6039c6e783f71a8e11f42f680930c96169430c861b09aa356c1028d551ae91356033884503da0c043b98e810c161824049847d189e07147a082151bee34bc1d0861109aa134429e87311bf5184635686a7052218426aac5eb1a6720c41e78c5187ea314469041ed80ce324c6d9803107ee024c6e781ed00e601c46ba8d210bd602c46aa41ed9b66373c0338c9300620fdc6a3809303da356c2e18f93196a02646aa8771012634cc23e4d5587ee351c5a54d339a66038c1388d7483db36cc6e78067192600c442283f71a8e024c102820f169635d46c887710bd6039c769806503d607b41fa8d2104b6314616684e718a1351e0338d47192521160338c93108a351e02e8dce908b21146e74c4d81e60a72422c8451ab637bc0338c93189a00a4018802d005636cc67a8cb50bae351c6f98f771f3e117c2174d479bde019c64984091df131360338c931bde10242ef8b4b0ee23b4c67d8c4c9a5f01cc67e4c4d9bde177c0338c9308122d2c3b88ed307ea139c07380931a4231346ba83cf1e6e338e166825b18a3067c0aec0711a5e0572626c09308fa09c473f80929697019c0408c92908b024c03381c5108a01cc10c484580ce324c6f78dcf081201744228cb5168b00bc7708fa0908b019c0e2809308fa026410c827101c5) (ReplayFast.packedGroup 6 0x110a222c17f030216ac789444388ba0fa221bc17f0302354a103c69509bd03c62218029069a0d6412a853b0a5e03c45c6844508e6307c21b8b6b008601047978bed178e1eac3ff8c3b084a30fc26582068fff111c50b47ab985a0fec50a443781e2110c2228c1f171a00a43d58c3f082a10dc3ff865318911ffe49282710ffe300221bc0f10886111460f8029171a23dc5f6804d0f5630fc20a8bc7175a015c21b47ab983e23dc5f687ab0ee2039c5858c2d155e24e60c0817d0bd6212c49c4b0b80b62abe1028c0091ef11f43d882fd185a01741ff807e888b00a40288045009e3cbc5f68b6b178e11143d5c001080e30b2222cb8d0ee61dc47408ed31d9e3e840e385810b8230fc6088c4b185a017420385b907ea313c19084e71ef103c6221834d06b2095429d852f11ee03c43d58243155e01142398b0b177a11142129006977b090c7ff4b0b8a5e011429d84730f56011412184a9088b111450b4aaf869a0d6412a844311ee03c43d5824316162ef45e6844b20062d8c0278bcb088214bc29c8ea5155e137a5e6c0f111ee110c1a6835904aa1eac5de8b65048600a45e6900303961eb43c08c171c9a2d5a60bc09501652f3629d852f07920fec2398b06977b110c47b80f1069a0d6412a87ab161614ec2978bcd0792112c2398bbc979b2d8c20f8bcb8cae2da25dec44311ee03c41a6835904aa1eac1218a16961719645b347ab8a7614bc5aa8045008601042398f2f0cae2e2c3d58bbd088a2dec5c2852f0a7213742658b0a977b17b42128f6517291eae5bd8b7f170a0d3429783570a722e4416484e3200103c60788b8701e2110c203802900ba01fc3b988111d021eac5bf85bd17791eae0bf81811d1a01345c28b7b0b761eaa5decf2f1d9e2dfa586c05d030205f4074827117022bbe2f5891c81e323dc221802901e22bbc02e8b0d0cae2eac492825b04e22ffc2f581eb123a1edc1ff8e81183a072c0288bea961b01740148657161a30740288beb03962eee7ac87b0961b0ffc3f94aef8cae30aa3ffc05b0bc22472371c7ff1f4103c607885bd1a961ec417e88f7088600a40c0817d0dc63e4c7cb805d00b612965d384a517f51b8e37185bd1a961ec417e802915de2be602e807a95df0d34121835904aa30c40e2834d0a5e0d5c29c84131832013c1648bc109be0aac2668aee8dc716f46a587b105fa1eb43c0824300521b8c002c0b3000a01ea575c407083230a2371c5bd00520d341ac825508921b8c0278aeb07ee107c7c9805d18512bae22485bd1a961ec417e8243155e00042038c28955f110475285ed069a1ac47b286fd0d3a3acc8078c17054a2f32371c44b0b7a17b43718f65184d1b8e1fb8f9300ba3062078c8f70486110c014834d06b2095429d817f0a5e14e40c080f120163a3402685cb03aa083c2398bcb0dc6112c6058bf900b601ec3b880e7010a309433186f109ba1ab2371c5ed069a14bc5758af90e4e3d941fb86e317762efc02d900c8dc705ec557852f0a721b8a57cc17b155e2bac29785390dc62bac1a98357177e2ef48088b0d0d520c1433182f715f140463058413160d2f2e297853b08e60d340bd85390e52138c8088aeb155e2c3c585867f020e2f2a808c44b1816308c5df82a9201f1884579500b848601e4014834d06b20954297853917be085402d900f0e522fc480884410896402c5f1860b009e137c75250118bda01e429d852f2022404c23986b10dfe2fd2809cb0f17ea1bfc58686b10cf219dc0298aeb024e2c2a807c5c70dfa402c80790118cb20622807c5ed0d6218345f183f7201b16ec4288ed4a01717b4225844917c61ac40c440f191ee08140789009830205f4252c27101d103c6121844300522e74804809501e21dcc3bf80b308962f8c20f84a481e300a407844a5888212942be8bf48fe7112c3f95009869a0d6412a853b0a5e11c40c48449142d40160708278a003133c1558aee91ef0d64221834d04aa23dc3289000a007400c028804516b9400e5b1804317c5400629d852f171e2db4121804508e630847ffc44b142d23de221802911ee3ffc2de8651171e30bc02e84071f253ffe3288bee9e6703a474348f788860d341ac82550a7605fc0bd852f0a720604746804d08e619446108b8f1792112c1218aaf03aa2bac371c10709ba2c2a221c17f0302110c37181bd1d1a009c47b8f3304864002799c52f0a7611cc1ac817b06a62e346248f3304ea3004131893f015e2342799c2050ca630fa47bc34d06b20954371818102fe06f479946e388860d341ac825502fe0d4c0c086e311ee09d40df8fff004d40063288b8e9fff3cbc43f48f79e5e05fc0c0900111ee31241318c01037e3cce43f802691ef40040c0817d01d205fc0c08be7037e009c1e188f69e5f3cbc7ff8b8c8dc7110c1a6835904aa14ec0bf83530a5e060423983c3004e06fc13a892517ce400479786e317193cbe11f824317d92f9e5f3826504c2300a5f3c53b0a6a14bc29c8ba104c63a1a492c18102fa03a247acbf904c22e92371cb8116f22dfc13082412001110e221834d06b20954371817f030223d4120824316fe06f40138e4d0b4e16841ac83531d9924760c0817d01d2096c79748f5869a0d6412a86e308862474297853b08e6393447a4923871e0eba222c923089211145c249239712112c60d48f586b205fc1a9818102fa)) (q (ReplayFast.packedGroup 6 0x1792572cae5050a2c72556c3f7124a2ab2565cc3118aa1d6c5d84aad80021dcc4088aad170a35645c84aad955a35646108c191d0a2e92556cc3118aa3a145d8482381e2183c0c0817f0b8a18ec2d385a9004e00a410380ab10460fdc3f68be317e2000476f8d5890470d3430780f1040e171431d863d0a5e1c942ce80ab0bcb18343a785e48fdb1bfc00087731d023d04611847d17211bfe5c18c0d18162f8402e86738b863e4a307c08306a614d4078863d0e321cfa029c20f02d6014a2f2cbcb1c362982103c5c50a5e14e422e841f10460f9431d863d0b3a081c35840ab81062db45aa835906a602ac5af82750bca24945ab809500c2036c245c48516c902ae04180f10b8a2d54055863d0c72183c0c0817f0b52169c013848b16c619cc0c0817f01e2171431c85a90b4e009c2d2820500a62dd437d8d51024e1aa2339c441006e24941028b5716ba025411f85c31a963b1c059448b96c62db4245844116ca178c104820516c22dbc2df803707760d341ab8b5d058606d411f82a71a962bcc3d487b1106e1fd433983d289172d8c5b785bf16da0d641a683530a5e0d5c29c8b5f04ea098c4928b5700c2122c026820f16b2138c16286ff16c1122e5af8b5d1a961fac7aa40ab96c62db41ac83530156081413a820f040a2d7c1318b750e322d840de8b630a5e14e45b7848b009a07545ac84e30dff133c1548b16891705fc0c0828f910a009a0f4c319058902ae5b685c516ba122c220863b0c1e02ac2e28b5d0916110431d860f0b8608fc0da83bb08fa1ea41048b7503d220dc2f18b6483d32d845ae834d06ae1c645b782c30cc20a9c5b886f50dd22bc2055cb5d0b8608fc0da83bb16da2d341ac817302f60d4c0be8b5f04ea098c2f2847d15962ab43d487ad042a02ac07388370f860c04143822903d20a3c1c783631f39122e245847c8dfb1bfc37e87248917170c01b87b10fea3b541fd8b64810703c43098bf50bc2122c2e280830882301410287ed16aa2d745b1823f08fa00d43d68781182e40245ab47ed81e2184c60282050bc225ac5e587ec92d700bc0158b7e8fdb06040be80f10b8a020c3098c0501c2081422085e10fda01744b58be3170a08fc03f8ba50ee61dfc60b496b8fda017407886130b8a020c60284410bc214ec104896b1cc6182c03f87730ee220447698ed5079a160426085db09ce1424681496b81e2184c2e28639180a06fc2f6834d0a5e18344b58bf38e861c924b5c639069a0d4c38c8687077216bc490828512d51fb607885c5010611042f08c19170e1fb43fb8ed50b7e170c6188be5188e331c5e047ed8ef61fb47cb8925174d122e0788bf50bc209645c58b69183a00ac2458beb08fa170c3d882fd17e63e4c7cb805b175640245ff4bf387fe30aa245cb6917e6122c2ec85f51ad62ffc03f8771123a3052245c6130916315c02b90091755315e2e880830882178460e807f0ee6204476a85bf1886311c6638bc4988f01347ec4c1581ce212c5d54bf584b20d641a6824f17ea30545c58bf30056315c3958c4698af31146158c2580ba3b6c2dc48af915e14144534c1581e20d341ac824f040a184c602c5ed09152fd612c834d06b2093c5f98b6917ea08145af4bf596ca083c5b08f4d17992fce0c0817f1d1a2f2c5b283fb16c52f2e209840718310966078835902fe0d340c0825917962fcc5fa8e8d049e17825fac41d16ca0ff45b14bf384b22fcc20b8b6697e7096420d840918512f2e12c841d0dc52ef63298c2e8fdb00ac7cb807f174e016c1388bfa8bc3173c2f046e38ca62db2031c095090a018a174c65b16cd0966078835902fe0d340c0825905d22d545b185cf1d1a093c5ae8fa10ca63a045b6883f0c261b8c3738b6f16ea1c6431c46e3830205fc7468b5d0b6e3c745b242e985d21b8c5c286531842309c3f687711da630642dc872b18491fb67cb8e4d17491b8e078835902fe0d340c08e8d049e1b8c77c818102fe3a345bf85b71e3a2e1a371c6e3030205fc74685cf0ca6196c5f781890bc3117404142e981e20d640bf834d03021b7437586e70dc21784746824f177a1fb45c88c1517e22d14329805b00ae31546028bb105d233f25decb9317e62d14329805b00ae315c603900917651fb60c0817f1d1a0f0c5e587ed172a2fd45a2865300b62ef25e5c18102fe3a345e58b950dc62fd25e5c7190b9e0f0c0bf81810c7218f42d48e268bc314bc29c8c0b1846309c5e58c2484b303c41e482590dba1bac37386e10bc214bc29c8b6116de2dd45b88bcb8b9a1fb433187191f7e13724c6c98d0bea17cc603498d98ae17dc60145e181e2096400080310dc21b9c2da877310220f4428485e10bbe00c42da83d109822aba2f0c0310b6a1dcc40883d109821dc47698aaf0bb701741fa42598b6a05fc0bd85db0bfa096441f884310223a0417e800116aa2d6401b847d07a23d245ae84c116de01342eec2bf0251176e2ed85dd0bc21dcc4c680011799178640885e0931b00045b645e18bc2177c2ee85db0b6a17e44c68bcb18b32db45e6cb710e562dd25e5c0311ab23b541e8844109822f2c62a8c5b0e5631725e5c5cd177a315c79f8c5e977b173433187ed18b23024585c6131dd52abe6198c350fda30c24c6c98b131a2d946198c351ab21bbc618498b878610b24c4c4ed131523de0bf81811312262c01347ab8b9e) (ReplayFast.packedGroup 6 0x30a40558c3d009a09d45fe80e904c62ea42428a2e809b014c0418b67185201744948b8904b201340bf8181037e24740c4823f0412303c4a98753004e0f0c60d83ff0ce51d4e02e8753009e0ffc60d4953981e2f0c5dd81c68ea708fc03f8f930ee6170c7408c1b038e1d4a48ec05304b2081402640ab923a03c4309825900a601342f6864b01062d9c614805d12520d641a980ab04e62bbc5fe40ab81e20964029804d06b20d340558205049d02ae30985c50f1a18e40558ed0923b014c0418aeb16cd176660c805d08ee11e46108ba50c2617b4325827115de2fe2041c083123a24a424985d88eeb1dd45c3492982fe06044b58e8d040d176648e8929170e100c0298083088203c412c804d0b8a0d342978edd0bb2178c2f585e7171e2e045c98613037e1cac31b88a11d5924a612c8053009a020c2238929088203c42e2835902fe0d340c08655093e308461386130f1a18dc1278745037a26b47384929923a00ac02980830882096402680f106b205fc1a681811d1a093c3c68655093a2fbc617805d1dba16047c9491d8106110412c8053009a03c41ac817f069a06045aa844716c63a34127878d1559020e078825900a6013429d817f0a5e0604041891d16ba3a342368aad0bda06f42e289290c2618dc1ab853909322dd438c872b0e8a19bc4cf85ae92532d940c0817f1d1a2d8c1fc8429168124761a68359038a093c0418b55047e03c412c8053009a171429d817f02f624745ac89290c2617b43c686391da202ac027842b1d7604a4495c32d042924a65b2817f03022db423b8b09124e24a47b58ed0923b2ab41a68359038a093c5aa823f01e20964029804d0b8a14ec0bf81810c2617b43c686391da202ac1e1842b1d760f64013892b099a1bf65ba871916dd10ae1a6852f0c1a1bf410a408380a62bac0298259009a020c2158b868eeb11dc5c7442b80ba05fc0c0842b16fe3a341038b8500fe1dcc4088ed50caa16045c78edd08f22c345bc442b80ba03c42e28359069a0714017824f00fe1dcc3b888111da63d1c5c28655171e184c3c6863901562e047c385eb123a2de2041c25900a60134078853b06b20d34297802b0eea0714041824f085611b460c878d1e6a3082215c42b0eea0d341ac81c5049e285c1e1834d06b20714127817f0302254c43d802692a70d341ac81c5049e0f6450a477580a6096402680f10a760d641a685350a5e14e43ba824f1c2e017401585c51e6a01fc5f787710c261e3476986391da202ac55d4775885600ac02980f104b2013429d817f0a5e0604746846d15e208141078bfb181a016c03f87730ee21dd43bf80e70f86305c7aa895295e300ac02e8edb00ba14ec029852f030205fc746846d085600ac12c804d01e22bc403f8f350ee61dd43bf87c3182e254e10281bd02fe060457986130bda1e3432581d1039e096c0138953050e25f4184860b13412bc60158af095e714ec1ac853506a614bc29c818102fa09d47994af180ba08141078bf71f0e17ac48e8ba295770174579442b80021dc476980e70ee608fc11c802b00a603c412c804d0b8a10ac55d8f3515e22fbc309878d0c723b440558af397be3e1c2f5891d173902ae1e185ed02fe0d3429783570a7206040df8eeb004e0f64055860c95e33cd44088239005614ec0bf85350a5e14e40c08e8d08da1e346108ed50b023b7423c8e87123a08146014abb847e08e429d817f0a5e06045f28e8d08da1e344bccc2f1eaa08145fd442b80a60964026805d00b62fec1028be4809b14ec0bf817b0a5e06045c58b69187230ac0158403077a01745788af3047e2fac0de8e8d08da10ac60e8abb12f225f40548027009a2f143c4810390221d7408183cc95e72e2c5b48c3918562bc402e8403005614ec0bf817b0a5e06045798beb037a3a34236842b183a2aec583897d004e01340ec8bc51646041c03e8edf07992bce578805d080600ac0c0817d1e6a01fc7c98c410ee616043bf8c1717562474074827117fd2bc602e8403005605fc0c08447183a3a345f58f930b02124c76e4083881e020a572c57f077206ca565c46d0c752ab632a8b6c8fdb01fc7748f548ea7013c5e146ff80b63c9c7aa40ab8d0e19bc37a8724810711f472c8f3880a70964029808306b20d4c61580ab04b2014c5b4808318822e2c0c0817d080e018c0748baa8c1f2e046018bfb00c62e82029c0831c9a0d641a98279030205fc1a68053049e06f40e88205004e2f9c442430b84ea2492103c02b00622e12029c08306b20d4c02980ab9c9a09e2029c08301e2081c055805306161714492860f0ea62f9c37f4753869a0d4c2f882090c1a0ee43a984ac8dff2f2c515460f80a6249404180f1040e02ac185860f17962b92307c28302fa0a045808acf0c86035c5d7430b81e2081c29d835906a6398c7268279061617962f282830502284a2f2c60f14190c2e1ac835304f20fdc07882070b8a0d341d485e517ce17c41048e730c1608141dc82cd12d61bfc00087770fa60c2c14f87ed0e32208e73686388fdb0fdc4b580010ee23b4c3b988110fda2b2c6ac8be28bcb05ec29a8353146a28344ed8a2f1c0a20b4430882514721d1c39f405381e2081c2e2817f030218ec2d385a9004e014c2f2460f850a28a22f2c0f10c7a14bc1a6860f0e4a171431d859d040e02ac041835906a6208c1028275155a)))) (q (q (q (ReplayFast.packedGroup 6 0x11e4617447793ce28640578a7e8857381c4f742d98a7614d4297853917523a1c23b8ba6850f05ec0be81b2826b0ca41dc40db875206ca029c03701b62d5c0398b5f00e22d6c09a8053041e2d8416a8b55050e2dac121834d06b209541ab835305ea2842029c03701b62d5c039828700aa2dac5aa8b6516be17ac5ae81cb0f52039c0294287826a00dc06d8b5716ca01cc5af85eb00e22d6c02a835906a617141438b6d04ea098c16c8b750bde1bd430683f71eaa2af467d42878c2604d42f685c5006e036c5ab807116b601cc5af8b65003600741ac834d0a5e0a1c107824f0c7210ac1fb883b16e20bfe3958eac850f184c2f685c500e6192c10a82ff0472073c0388b5b16ca01cc5af8b6110621ee43e182d506ae0d4c17a817b02fa096c1438a3b07520c245ba8a5d09e71d240d942ff803a006c30985af001a0d3429783570a7218e433981de826b00dc06d8b5716aa04d412d87f2826b2d5c0398b69026a087216ccb5b16be2d9429a835306ae14e45b882ff0a0613cc16c8b1a826b2d5c0398b5f00aa2d942f581eb0cae2dac3db8e811f422d742e8800d0ffe08e409a47ff96ae01cc5af805516ca17ac0f587b90f860a1c32d83a916ce2dd40bd817d0afa06ca3f9c17d01c91356710810a81b7036c5b242e985d22da209ac32d03bd036e01b85350a72036c5af807516b613ec27684d5026a2d9a26ac03701b62d7c03a8b5b09da14d429c84fb16aa0d641a6817d09aa096c1328b6d0d6209545b5824315a6035c58846b18bea197a26ac03701b62d7c0f884d48ce73f9c337872b0e49135601b807516b613b429a853909f613545b68485164113562fa84d516d2197c32b8b6a89ab17d429a8539006e01d427d8b5b09da2c845ad84ed0a6a14e427d8b550ce6135458f40db81a200dc0f0835306b209cc13085eb16aa025402a8ccd01b61ef423c848510022d9c5b6867309862f32339cb5506b20d3429a8539080a0fec1f78b6916c617b4358865f04aa2dac1218ae90a3f1b1427c44d5883e2d8c32f87f316d5020e041825989da1352041c02d02d62dea029c17d009b07ac021c25b01c900de026809101e201340298443069a0d6401b824f03a210dc0e981bd088a020c31685af041a084410181cf02f614d41a983570a7205f40b181691cd2123c17a84fb130a236c480894f12c223dc0838133176d00de078804d00a600dc0218211088605fc0c0848f1c5100de078804d00a6110c0bf8181006e096443d887f0ce500de3ff8037009a014c07884430106147c47a844108fa08fc3d68781182e214a47ac53b0a6a14bc29c83fb1c2d147e0bf8539030238a450a804104b208fc734851f1771214e026805301e2110c7268ba502de058c0b480f1009a014c2218539010639a41fd8bc10996123c026835306ae082c17a8bd1011e30345fd82d515f51ffe078804d00a6110c5c28b7f0ffe2e140b7816917061d945bd47ff87f62e1a041c04d0116020a247c7ff0822123a3ffcc19080a3072247c3fb1855020e0bf8181010616642cd8026810703c4026835902fe0d340c0848f004e169c3ff821101051ffe0c0817f091e009c2d380f10c7606040bf848f004e10dc078804d00a6110c1ac834d06a6093c10187ff11ea30645fc885304ea3084492826312362e923ffc35906a61ffc6158bff06b20d4c13a8c41124a098c5d5891b890a251247ac35906a623d413a892517ce24f41fe8bbc91eb10dc429c35906a61ffe72682730cbd123e0788359069a06f42d480828887173c02284210885014e0268053037e1d4c078848f0c2614ec297846d06b205fc1a681810406093c04580270b3218ea339c08b004d123e247867317161dd63298b8e8ce70134029848f04061ffc339853b009a014c29781bf0ea611b4247834d06b2080c12787ff0eea28623ffcc3d0ca630e23bac7750ffe306423b8c208ffb16642d3863a8ce708fc32a8bee891f0134105805284b319cc5c240539c9a014a047c53b0a6a14bc29c8b87047e385a029c34d06b209641278053009a03c41a98273091e023c5f380e9088e08fc3fe8fa10f621fd44298b4711e9214e43d87528ffb2eac1308bfe888f2f7c1308b9c81d3184c7ab408f891e0d4c1ac8273088e0d3412c824f011e246c11f8be4811f014c1a9835904e6111c026853b02fe14bc0c0875308da03a404780268ea705fc0c083c3008a009a247c447170d023e29d852f008a11b45168a2f091e023c515444780a60d641a98e4d04e6111c5c08b7908f23b92223c35306b23934139853b088e0d3412c824f00a601342978853123a11b43a987fd047e1ffa3fecbdf1c9e2e742f58479012a09843fe491d86a60d64139817f0302011421b80270b5222043258be690a705fc0c083f90ea6011421b80270b52192c5f3891b128208fc429475397c62e945fc823f08f20984573430b86b20d4c1854673847e2f8a223c5a7069a0d6412c824f01e2166429d852f07862b2a12cc053009a03c429d835902fe0d4c2978181037a3a34021846d086e009c0748e4d04e60964223865f17cd111e49f8945088e11e45d2425997022de423c8261128903a65c38c19088e2272055c1bd0086009a041c24f0c75014e7268bfd171201341ac817f069a0d4c0c08273175209844428881004e010c1278189047e2832026c35906a606040be80530106) (ReplayFast.packedGroup 6 0x25ac020826900fe1dc476982bd025e09645a28774857b00dc03c821903f201d402a896b008209a403f87711da61dcc740801b17d62e2c5d58bd308fa3e4c0318833183a17046208c451736310a134ceed080e30ac20d8415185230642f08bbc84b32e743ad8bee82db121476e416797fe194c601412f8cbe0102081ce650e2d03c622e8e8281b3003401f80368157118c782406782fe06042d385a9004d01362f9864a808302ac0268c3b01e22dac6168425187e177c06c8c1f00ce2fb42e183f700821fbc4088ed3107e33ec78e8bd50dd6059c60840418156013461d80f116d630b42128c3f01b2307c0338bed0b8600f41fb817f02f60f443df84c1178e0104094816d053e30443758d3a81e330b402e80d9183e019c5f6803d01560fdc0788bd5010202ac03c80d9085a30b460f806717da170c01e83f7069a14bc3b9877110223b4c6ac83d10b7233ec62584c1189e178c2e386630de23124353872b0e4d03c6616805d01b2307c0338bed0b8600f405583f702be2f1c077c7bf1dbe3282033c067001a0124078406781b2307c05583f7009a30ec0338c3f084a2dac616803100ba08140408c010ee20964073893880cf02ac033809116d5019e616805d0bbe036460f80310b6a02ac1fb8103014e03bc7cb8edd0ee212140738ed31892212c60080f100ea314c5ea872b1066019a077c0a70156036402e85df183e00c41dd83f7009a2d440b98bad00fe3b7401b87730ee201c403980e71da62f5460085db0ca63cac278855b025e03ba081c05d01b2307c01880ab07ee05ec0c0817d171a040c5d680c71c9a11040398ed501ca30043f7818584b623d2081c0d9183e02ac1fb804d16a205cc02e803100fe3b743b98771090611fc4088ed31f1a176a06cc04d187603640818b8c81b3013461d80ab08422dac15e8bc701b22fb40c0817f1d1a00ac616805d077a107c61f85df07ee2d440b9817b02fa02043b9877101ce3b4c2ed8cfb07e6156c2748bd500e201d45d68c01012a11fc0db83cf03d61d74146826904ce035c4eb8185102d0af606c8bed00a2013461d80ab08422dac0158c2d00ba107c61f83f702fe05ec04082fd10861de462584d90bb903660268c3b015610845b5802b01b22f1c027804d187602ac2108b6b0056107c61f85b7185a0af462585d78dce218a15ec0d9178e013461d80ab08422dac20f8c3f0b6e30b40bf817b09b204a415e8c110dd6218a06cc04d187602ac2108b6b083e30fc2db8c2d00ba177c1fb8b5102e6328443187710dce1bac3708ed31896304462785db19f6139c1518f29180102ae055878301b22eb4035885088ef17041558d4281b31e0c05580d917aa01b442840d988ee307c055800d009a30ec06c890116d600bc0158bed171a175c42c40d98156021c5b5804d187611dc60f8103171a025447b8c010156015413080d8920323dc616812b180214d41a983570a7205bc27d8c1105ea13b416a8a5881b303647b748f78f0602ac0378851985a101c5b547838156214461683bd00ea2f540398bad0f062dac23b8c1f00aa013461d817d02062e340158f97012a27f4449877303ea1d740968a5090a31e0c5b58477183e02ac0268c3b02062e34015885091eb039c0f54783815614d429c806d185a2f5427d8b4288ef02ac3c1806f16d600c4616847700aa00341ac834d02f6060403f877310223a0447a85810bbe3b5461f8441040a2fb41288ecf019a3cba47ac0ab0f0630b423b806f16d600c402a807f0ee23b4c03a8cfb17a91e0e23b80ab0f062dac018885198022dac616825980aa17ac12c8bd500e22eb4796884a8f07300423b80ab06b214d41a9853900d601b45d68273185a2f5427d826109da2c7a23bc3fb185902ae07880ab1859040e025845f1e0902ae0818c3f009a30ec2c5845f183e0ff40268c3b0b16117c60f8441020630fc1ac834d02f614d429c818108ee2dac01f80c502c609445ea84fb131202aa23bc5b5006211dc76a458b86b20d340bd8181018e032c024825088ef00c402e88508207013461d817f02f606040be858b08ee30b45b583bd00ba03c42408c1f07fe00c47268bad09521104449807f1c52278c4fe8773008e034c0818bc68eaf011c062458b809a30ec23b8b6b185a00dc2408c1f07fe29ca23bc359069a05ec0c08211006e094401f80c48807170c01e8ee11d9d01360268477171a12341ac834d07f3094429d817b0a5e060406580c5009611aa026c477171a123429d817f0a5e0604024858b185a0fe4600835906a601345d6847904e63b92026c06b16d60fe46008c2d0bd60154201817d00021dc4073804c8807100461643f982fe06043ab840316d601bc7468c1f07f230b2201c4030eaf1d5c02a807300de2eb45b58c2d08f2081461f85df1df91d5e23b8b8d03020124246852f0a7605fc2c5ce8d08d63c1223bc477175a029c2c58c0100e600da2c5c7570b16100c5b547578b162dac02d802b08ee2eb403f877101ce3b4c0be8c2d0bd60f3c76283f503d60b345ea84e704b605722c5c477175a029c03580f0815705fc0c080aa88ef123429d852f014e11c41ac834d02f6095423b8c2c8807100c61640d9836e1e0c07381eb03ce03642c5812d0ead11de23c847691b730f47aa8bfc90a730bc3ffcbd704b2300a3f9c3710e2d1f0e75b86739c160eba23dc2d908f6)) (q (ReplayFast.packedGroup 6 0x17412c802b00c60bac5c480010ee23b4c2618b930caa2e3c3958b9485d701040478259005e00c4175816717c50bae020808f040f05ec0c0824d0189018e017803102f606040b6820717c6118c0314259811e01041f880ab07560fc402e808f00860bac102841b00fe1dc4769825907e60b6423d875b18790fce02e807f0ee62044020817b03023b741f985e30472033422084691e8e308220dc17d080701cc78042eb86b20d4c0be827501ca106c76e82d908f60bac5fe43ab87e2010402185c50c2617b425286370c7211042318469047209341d5804108d2118c2f686130c96096c20181f109b1100e020846900ba01fc201877117f2039c30843ab80ba01e41d58be300fe1dcc3b8881101ce3b542c08edd08f2192c5ce825b04e218445ef44a58082023c25283f089b3017403f87731d02010476784030b02306c2ec8edc894b05ec0c080c70c6a031217fc5ed0c2616ac2d682fe88ff184c17f43f1806e010402183f1025e01c403985ed0c26017403f87711da6039c325825b0c222f3c4198c070e563022097c5ed0c260d641a98ecd0bda184c097803687e3017403f87711da6039c01b804308fe0fc403a84a50b02178c5c78f93040a0962252c05d00fe1dc47698edd07ea12942768bd6894b12142768b9888ff017403f87711da6039c01b807300e2106c1fa847f1eaa13b45e7447f806e01cc03887fe8837178c2f58c0287e3183c5f3861086173b5472c8ece82db107c3d5408f801a00dc0248047009600a4021816d06160fc420d8209011e017425284d909d2020423f87711da60962274cc211cea2e9226cc00d006e011c0148bc91cea2e5a252cc131cea2e8a23fcee10075023e60c8bc117ca023c60643f38ee61dc47408ed307e616042f18ecf17dd106e0068e4c87e3003401b804b17950c2e021816d0be2003401b80150082171430983f11dd505b623f800d006e004c00a80410086171420d800d006e012c5fc8bfb07fe00a4601830b0bc605b45d0447f801a00dc02580430082078402d8bcb08fe0c2c5f384a50ee2039c7aa81eb0bd630ba252c029010111fe0068037002600542e2841b8c2617b42d783f18126184c009801505ff0d3429782fe85d7016c0f0807f0ee2039c7698f5511b63e1c6174269802600542e2834d0a5e184c2d782ff012718dc0608638811f170c049403b8b8600ea021c08f083a023c021804107ee20e42098c1c836b110428c4173837a0124013408f811e010c020817b030230ac0b98beb049a0124062417380ba05cc60e81b5008e2f142e1805d01df00c407741b582e630740c2c5c3006205ec0c0807f08061dcc11c88111f2203320b9c0410096059e2348f04816305f4780408f8086023c05880290062196c0c280408163196c0b980a7008205ec0c081b500ba01fc3b9881102ce033412680b10309059e22084d902cd06d602080ab185105ce0208613001a09a40b98441036a204426c865b02cd09a6024804b001a029c29d85350a5e14e411c81b510223a044148e1701622f8a0dac78900af06040be805d00b6015c25241738092011c02580a702e61dcc000417380823a040b98bbf17c616dc0e6863b055617346114173902201040588bc107e230c42e6863a816316d41dd817300ba177c03f8edd0ee23b4c1fa82690e1a1c3c5a781b5106d023e02180b1177a029c020817302f6060402e85df1dba01fc3b9877110223a0476983f50ca62d4c17582691842023c234882904720332134c55b0b6a196c1348ed485d72d4c2ad80a702e6012c0248c2117de16d47a3865b04d310d47c641859e0a059e2318469183502c60208029006200bc329808e810714ec0bd85350a5e14e40c08e1701063062047c17b030230845f7808388d2018e12680cc808700dc03180730086059c01b806300e6010c0208083011e02c40158774816300dc02a807f0ee2039c79b8263006e01cc0388852811f00dc02a8b8b17fe310401587ec80870104021808384d2101c0588c2a8087018c0208613006e01c40398055011e010c5c38bfb17a200ac03f877101ce3cdc79d825b009a30ca021c03700aa018c03980710082184c04785df00862df45c082eb01062e0a021c17d005601fc3b880e71da613c45e780431e6d023e6158b8b17fe2f4c01585eb107601fc6228771030a0132031c08f00c6106c61542ff85fe14d41a983570a7219bc38c873c88372e9c5c3804101623e5c3b880e71aae2fec01b847f177902c620d8c2907ee10540788c1880c700dc02a80630812177c2748075016200ac03f8edd0ee23b4c2ee807509e22e622eec03700ea010424284f108fe2f5a278c5df19f502c62ef840916fa02c400044e98bbe102401b805500820d641a9827309d200ac5bc8b8110aa09ac3de8b8f1002184c1fa804d09d62e4a274c0370812015429d85350a5e14e403f877101ce13a45d08f551d0e30945d9872b176913a6204803700aa01fc3b88ed301ce0d4c1ac82730eb610240208d570c1e184c3258c25131913662da8ed480c700dc02a8b8b175600ac203807f0ee2039c0318bd300ea2ffc241c5eb1095018e5d58b8b006e01e409580770082101c0318c4108ff17d4309812f83e2192a047c03700aa01041ac835312d609a403f87731d02023c09782bd83e209ca047cc2b011e20a45f2412f806e01e410c81f900aa) (ReplayFast.packedGroup 6 0xf5430784da908715340c947658dae1d9241fc23104f920ee1d286d70da220ca41bc04b086120ce71d8ccf06b520a614a835a902f165c2c986da9003176416447ff86b638ec11785ae8f570dec3d547f180ea216a3f6c04b07d91efe33485ae8f7b0bac02680ce8f570944159c2b306b51e262b483a70e811e0e09281928eeb19242d747658da216ba3aec1ef012208723adc22f1d911c3e1c587c08e1b1db41d746fd9e7a03fc33884e08dc70e3c0cd46c18a9a1b02370c38101860952365c6471d911b061c080c302d6064a358c381018638e232ac22f0c39191609986118aba0662307c53708d517f631087168bbb047c27045db87aa13822cac5af0b2a07f417b45d986aa095a2dac2b504ad165636086cb0b5d14660e7821e89e708ac12842e780720b9a223c54b088d03ce1fe80f2816300e4058436786da3fc211dc367047513c620887f083d31a740f443ab8ba60eaa029c5c100a513a61d08fc289b312cc7e644d589223ed2262c37b1bdd11d620e8474838f00e40e344c3807a3522030c061199908a60dc8228894b0db47fe426b86fe09aa247c3710319122e03486108213171408442b988263562055c2b90155023e2e9808e890b0de47e0447d8a9e3f7a23dc423165111e60bd83850e5218bc314853d097216ba232c39b1d623e0c39e444788ba11547738726886f0e9432481f31c89106e24f856e8247048c0c941e9852204940f443f386e21d644308e1d1b9e3cf21f8c37f023e1a8c16243e583de3c521e6c56307421cf21d5c3e50a9a3f92185c351068e094204ac0950066135217fc39d0b290bae2b483a70e790ba621a852685b31a7476c428f828e0e7c17a426b8d2e1c8a134c3550692073c128425984ea09e404c8db0840f0dec6aa8dee836b0d9469941a18c6a3aba0c2c6c30c8905ce1d38f6082cf115c232853c81e700c42da85df0102218c3b9877110223b4c1e885090bb503660d083a501c9033601785b710c502c626682ab021502ae0798d3c812f016c79b408f809e332a031c17f030205ca02bc5cd1e9d014e15581cc80831a5439240018002015c5b280ab00ae00040318b67011e2d5c029804102fe14d429c818102fa11e42008c9b16be06fc1028b5d01622d8c1e1804b004e01d45ad84fb09da2b840fa81f1012e2c62058cb67080214d429c83c9085208245b0876516b2057c5ad84fb098902ae02b800105d2018e000805716ca000402b80b116d2010402984050bbe02ac025806281630104047835906a602c413c861304e6000402b805308c6171410284810f1a18dc5ae8b6316ca08e401e83fb1a92132437e40b18162023c000805700a6010406680d90be208140b382690155059e1048b6100a612045b18b5d037e2d5c0bf818116da09942458b6507f625143b28027008e2d6206cc00100ae2da437180cd0d620102066c00100ae023c5ab804116be09840308b650c221ef440080cd16d2101413584c316da3c345b840cd8002015c020808f16ae2d7c0308b6500a612045b183fb04d603a45b640b180ae00040298041001a02aa04bc25b04ca09845b686b116bd023e000805700a60104047800d0156000402b808f16ca01c45ad807316be2d9c2008d3710763162047c00100ae02c40294083810630a42058c1881070fec2008c1a80af03640208097006e02ac782846900ae082c0474057812e00dc0be8f01012e00dc06c8041040e06041ac817f06a609cc02b844711020a3a02bc05707ee010406c8097006e02ac78284690105025e044805780ae021c01b405781b2010429a85390156081c41c8167086e01bc035806d09f6025c041848f0bda015a041c18102f6031411c8f050882020c06641678082036441c80ab02ce023e7828041030205ec06282390882081c247808f17d63074041c5c30105059e02080d901563c140c0817b018a18cc306821302ce1d2c0be816702f613ca0b3c34d02f614d41a9852f02fa2b92097c16309f9033660c8c1b17f2326c5d2408f82f606040638441018a08e404785b50106339a047c65b1835020e01e830a80c72d8c2da804108c605ec05580cb0052011c024823916b22d740218d490f623a0426787f5107e2dbc2fe85cd0dba2dd438c806280ff17ac03480e71dee07aa031c03d0b863d1c1e8844109823d3a02bc0570a7614d429785391806308461e8c2f1a9e3a1a02bcbe706b20d4c13a8056808700f42e18ece80030104047800100862f2c0b68aea80af05f40728a2f08f60b642428c2880030104021808f00ae018c0b680010b8a30640418037003a006c02a807f0ee61dc440880e7019a01cc5fd8f55185e184c2f685af0c9611fc12d8637036a07aa066c535000214bc29d85390082010c047805702da30640418b8700c600dc02a807f0ee63a0423e8e170ee2039c0978978810702ac0204057800230a412c80010082010c1758083040a2f942f881bf011e1714309805718320f0c23485af05fe18da02bc18500aa015a041c00105d6023c020804302f606045fd805b02ce07141268083041e03340188c0d088201fc3b987711022039c1e68ed5010a13042df8aae82cf00045fd805b05d6023c0208be5030a059c60c42eb800230a401b80550002010c0208b87005601fc3b880e704b204bc039807117f62f4461a872b17d230ca12cc655185d000604780430082))) (q (q (ReplayFast.packedGroup 6 0x3ba423a44d98a921362666c0f706b52c6e1978b1a9713152426e42ef874e05ec1c28e3b171103de17780f697bf003c5ef4ccb801e00340704cc7959601323dfce2b0f7e14f265ac29d06b51c8e31886930e45326e21684ac992723d40264c0b842e302c10a4c5f8aca3f2207bc0f718bb19ac14e4c5b85162ede1c98bb698b30da46494c578a8e136a5e9c14117a5210e1c08842824715241c080bd0245315630f86e098a73c6c0ff431f872e0c7a627c28b185d312e1bc8040855f0d7c1574c45852e3112624c3650e2d311e1b587128b23164c2e88590988b0c8c1f2421b810e086a621cde90c3637b20d0c38303412fe6337814706422fe23f3c28b07162f043f382dc9883074460a4c3f87061a1c3924c3d87060d6a61dc1ef06420a3a619cad90a6e308a050c0a118450bde19182f685570aac70e4c238a8a11cc61184709863093c30985d10c6d30be1b48bb3178d30b6050843e96f30e9c0be8e3b16f21c9a071c01f0032038a614c6c51e85309636387408d73208435c4c2387aa12b25f6c37517d92de63158b7888b3151429e845909c5308630f8252983f0e4465a4c1d8db23d0a60ac0c1049d2fae1cd874b17d5304e33684bb0539304614c82f6981b0a2c156466f83de0e7472244bd897a19ba605c0910c19302614d835a8867007c00880c6827b10cc29e4139827a001c09c4bd59c3a3cf407f8bd4980f2f1c71f8faa980b0744045821e8e1b2ee43864c03837a06fc10b431f863e0ee2020c54700812ece0838bb298030744060825297ff00fc0634bfd852e0be25fdc309075d209e35a882697f31cac7e84bf7812205c25facbe903092fce1fb84ac97d3152c5f44bf1828e05ca5f7c39917db0ccc1dc4beb866a0ee25f4c62f0d261c82594c3a116512f9e2a58eaf0e4a18a43178cf897cb0e5c18d83b897c7041c33d82ae97c31a543904b4f8e862d3a5efc00d01c505661cf8158972307bc17f827706aa2e425ebc60b04392f563388e10927b065c0958fd107ca1cac49e4af195e20f925dcc37117712f4e14b83e4813f09bc04f48238b9a208a5e8c1fb04e52f3e2e582528d331a643448774979b387469c82ab85563cf25e4c6990e112f1e1b481071c392f160838d5a97871f945e0c38b075d2ef61b8875910c22ef2322c3930c892efe2c986a8977b123c71e871697731d644308e1d05523cf25dbc1330aba0b7c7518198976b0e641dc4bb39caa0aba5d8c6990b5d2d7e1b88b5f091d1a160108013018d1a061e383c309b5012602480470581160e34285830d011dd6323877496030cb45804baf804600540624bad87c2049c7344bab8a8a11cc29b84e2907f16842f9883f004d2e9e11880b91ea52e962e585c7058d2e8e13a8277046238325d0c5a50b3a1b6a5cec4b317370f547344b998b9a18e25cbc1dd058d2e463958b90972b07040df8274972715943a0440384f2100c13a459585221a6c3458594972309b417b4b8f896615141ea84da82af167431c415182ae05440134b0185222c025c6c37f0d2e2fca5c5c5451d15027e04f8f9a9713153c0bd834316f2184c0674b118d2e1d0c23e49538a9a0df44a9499f897614f2090c37d02422c424cec99d133e009a092c69d0a9204925c3c3a11f752c3616085d5058904960928e108f4b188438943458f4a0d122c8c217043e01bc73941e582362c320f1c1e503c616425c2ce191e792e0e2a2846a82b3159c0ac81a296bf1e6c5af4b818a5213725bfc1cf1fb52df62b48e2a96bb17b45ae47938f260eba5bdc36303191d8e0a5876296f30bac06785690be62c5a5b8cd4707712d1e1bd81d9168d2dbe3a383b896db0dec35086310e452dae1b88e1c96c312e435f868b10c51bde06787890dee1d52569c37b15a50ff61fe8c7e85eb0a4417a4b55814e2d52572c37115c92d7e43587128e5b1b6c3968de696bb17bc3a04b5b835203925acc4bf0a790ad615a835a96af03fc0b84b558ed6123a570c37115c12d4e0ed820696a33a8c1704851874a21425a7c6c705d52d362648d80968f02f412747838a921e0a5a2c4490e2d2d0e2a28f8480eb15a41d3807496830d947194b298db21d02591c69d1643047c16345d986f617641604b1f839e094a58ec6491d4d2146324864710a12c6e34d81d7058d2c6629b84fa962f38ac7564b1183aa0b02586c1d5058d24961d2864904ea17dc3c44075924a01d43c44b098d46176a583c35104ad2c060f7828e95e707bc17b4af182c63fea577c14d09fd2bae295853708e52ba608f829315592b9e0b1817303652b9638b8e3f091d2b86430875906f60fcc247871706aa35d2569c11710852b2e117835a957b051467f48438186210a55dc1db155f1a6c1634aad827e37ea4c6c12b1e8526262598f22930b029c749497982fe0a4c70f494f86e2253c70e46058c0a1a6c38248f581be23d24b5c1d902360b1a4b0cd731a360b546c7495382423f8a4a7ce3f1e7925160ec8f0692830f547f5493f83b6095a0c8c19101863f7249ec35504e924e6705819a9263184c128492986f60d5415a824e924b0bcc42d807302e524762c98f7280eb34bc42d8075034524061aa834b06b220ca47bc35506960b0a47ac0dd004d236e305870890c70a543374859925e24c42d74855852a1a2c75443eb8d8a0faa429c293004d21461bd8e1f1c760a542d7484b8a8a) (ReplayFast.packedGroup 6 0x1154220805b169a13041f0805300f61dcc3bb877f1d123a0442687d31e821fdc004829f03be2e5420386ff0e6a135a004c00903d616042c4868280130c3416882cf04ba0022029c4c10dea1bc45a6807d016600ac02d84071ba201ec15480530ee502ce2038cf08013160c188870b06ca09fc05980b502f200243eb810b0f22387209cc407195902c65a683f707d23a0c01487f71e821ec417e80b081e3101c6b640b18052016c03d40618dea1bc45a686dd0c0e01f400284810df217bc6438c710bd631845ba848d07ee1b7410a8e0d01e21adc7418c950982110422d84550486000c633815f18ca2b647088033055214c43df8007059a1b2c0308c631aea0572030c061182e1e043dc40538066090c3bf8e890216002405940079d820f3a001c06909da20c416a87b70f761dfc16587d31cfa04e409d830f0a36000c60b8d42800b12041fb820b040a1fdc5a68007009e0fa40b6844100a600bc7a087ad0f621e0417e8af9005e32b411f800480a7318464a81cb047e00d43d681ed0f020b3460b8c631a5e194464b40078fde001c6328c610066014c0f687af01623512003c02f000e3d02058c38b0f5e213c3c587a90b820784359800716e62ddc6328c61075a1334058823f0d060024076828d0b1e319c17082f30f96096c114875e800f1ec417e87af0f163ba467880b1000e0b9a5a6cc99080e375a37fcd6d0dfe374a40ec81d080e10646e2481d991e100464347f798da101c6a642b9857237142058da08fdf0a941538cf68ef7375c6b68db11a291d862098da08a3b104c6d644c387f6101c63e42b988023d1a03fc43908e101f603f807d0df21bd430382b9008a130a15cc3f71eee0fa415c84c398e6101c6c342b98422082c6c38d391ac2100403485eb1b1e110c24084551b26329c0e587a901ce07ac030825b19ae308c0d580e480ff1be437a807f18e6130c37a86f900fa01fc6398d870c0e1bc46cb84230a3a1b741058d610bd61d8203fc6f50df201f415c8d0b1b0e1bc46cb86070dba182c28e807f18d6207228ec4c1099a3ddc0278cea85731be437a8d870dea1be402e851d0572358228ec07d0df21bc437a8d970c16081469c85c1005e3e4c65384811072363c32c8d9285731be437a82b90ee2039c76987ef09ce17ac37c86f500c20f3c2458ce319ad0ae602e8ca102be33aa03fc4ed0a3901f637a86f91b021bc46cb807f18e60ae43fb877b00623d3c03e805d1b0d1fbe2f58ef28987058c685407f8dea1be42618d8f1e9e1bc46cb8d810bde2d346c982111a7200f47a487ef0416358403f8d951a6e361a03fc61300fe361a5a6c6f50df2130c32c8d8e89873d3c37a86f10df22d346c082111a72130c11c8241047e364c65384630c7a11f40654f4f8df21bd47a6cd8707f636027a5cd8307f635f27a3cdad07f6371279fc6830b12019279dc24100853bc677881cc9cb300f472c4f39854e36a25a6cb4d1b2d3cde29f84da9e6b35b41fd8d668a5b14dc29684da9e6714c42bf4f2f8a8a136a796c1891bda0a9c6c74b7186ea2dc272cce5907a53cae6a683fb1a7d1d463a887249e4714fc7084f1d86f6073c4004f1b9fde3d7c31b4f1396d63d2c0cc4ef585220c5c77a4bf58e862f84175862917e9312e3a78c4a9e1b0e9439d4efd850a2762764c6291d913be6317869f0e513bde1af8bfa9ddb0da470e4b09823e2c22775c5491f9903ce02e80f29dd300bc57c472387061c8a5e9c32117a5079619681e4955b044455646cb84661b2a0f4c37d03d1014e01c8052897b0a6c25e4b9586b2000430f834d04a90a8e01c82a288f3153c23c4259972a0962772c3651f9d11fe2cf847e8f270d8c3c94ee182fe30225a9c5c716a53b7e1b6818c9dbb053c7b34b2386622c8a76dc50b0a2226e23c9c79303191e3e087878e9cc717247314ed99c7e189a42bc38f10ad3b36416856e9d8f005c00680c48f3b1e742b74ec589be13743528ea580960fa23f6c4690fd908d611a861c9d4714dc29684de9d170db470e4e8786fe1ca2742c34f068e0b0a73ac01f00220322736c2951e0539560de8e54928b0dec128894504a939962a787288f070df43c14113896e044a731c04b1eed39560e082508ff7187c000478f89761fea09bc78f026d393e0a782f49c9b090411f8cb09c7b17247bb4e2986fe3f9c3944e278a9611aa5acc293052a2d623b7c76f13e538360de8e0c8edf275c25289fe832f15643b781969657142c2868b2a82270a4c08947fb85261fea710c6a505851ffe1bd87fe9c2f12e436784fc9c1b06fc10a4def8eb212923f6c5cf0fd9373e1d086d118211e763ce81989b630b540f64939871e24e215dc7650e810ace15d82b2998b0a446624d75833e05c26b5c37b03b6171c128820706aa05ac16440fd8526043c07e4d5b829213ea6acc07100e60bd26abc645149d35561be817b10a738ec429835a9aa73fd454c851714e935462b58d030a1a144c54a4d4f8b3e164c3534d4980e201ac0b8492b839e24aa6a3c1b506ca1f026a1c559071e34ee2b7879d033533fe566830715a933f61b08365144533ee1c58a5699f316ac2d086da9763006400681288d131a245d84be18a8e2f82666c17d199a068a673c5471d6a1c92610c3710eb221842478717014e3082617c67b185d07ee0a581fb05f5333e08c819288eb17147244097812e)) (q (ReplayFast.packedGroup 6 0x3d9436e80031b82370c153866102f1071e01283ad07860ae41fb85a10b3210041fd84051b46084c108820b1afa06246b28069038e369c7658f650dba000c6d48dab0cc2057604282d70f7620840ae41c78e22169c2cc83c31eaa1edc74086510fe63694434876b0c722dac11c81c6875b0eb41e18582882b22dc24a88a087fb10541fe45838b0631d42008c768b07102c1fd8c7e875b104c1d645818b122daa291c29106f63e9228fced9094911ee18b8e4e88c30dd45f5444f97e600921e7cf6d0fe500961e78025114d0f3e23d844e804b160c00a802500460074230851f133a0f3c1b887110b4e16842cc85ab0786133c4d684350c6e17f4310886710d2201c3b5845116d6129405380ff10b2138458f86a88a3f0f0c1e38e690b0e1a02267c6bb113111861e7851f0a46118422783c3105a1d6443084cf16d6123c79e87f301fe029c338861f1756229a291c44f0a4620b43ac8861091e112c3f94523879e147e2b785530ab215542ab83c70ced11861e7851f0bd615bc2a984608a3f113c1e1882d099e1cd2230c3c70ade155428f899a889f113c1e7845b0786148c2c085c1105a118445b45818dfe1a0c1e7845b0b0226ea37fc6830a46113c1e7845b11320f1c37f8f3d10d21dac4048b6b01fe2e6c4dd846188c215ba37fc6830ce2229c340c5450d011aee1e1860b012210b2341c523089e0f3c22d88b708c215bc416875910c22dac2668f3c8a470f3c2a985230ade20b43ac886116d63cf426683c50786154c1e785290a4615bc41688610fe6187c3ac848f014e11cc2e085818d06265a291c3cf08b622da230c3c70aaa155c28f89aa889f0f3c22d8371078a0f0c45b84610b02123c3cb87590f36201c416886b0ade1fcc29185570c3e113c2f58b83136234cc4d34581814e11841e7845b116e22643888599078a16ac1e186bb0dfe1d444ca8ebb0d4e16044d34751879e116c45b8461014e1aec37f83c306e2155c2b7882d10c21fcc699861f08de1cd62e089968dff0f0c4d089b108de155c30f86fd8ade396c3f946bb879e116c34188b688c311841e7845b116e0f1c2478759105a15bc2a985590aaa155c33bc9091ab626aa2f5c56f0aa619dc4d04461879e116c45b8461014e22f42f5889d0d070dc40f585fd0c42148c7b645eb878a308c2f54461879e1c442d385990c3e1fcc31b886908c220242b785530ab2155c715817d121119de1e3856f0a1a15644cd8d5b120917ae28988a688b717ac2be857908b517ae1e18dad1836179a2c0c6771b510f3e44c848d079e17ac2c08541116d17ae44e84931141179e2ba857b1c550f3e24685eb0bce0f3c45745f5937214344df45eb891a0f0c21485e70b0214a40b18ff28bcf126424f89948b831d6443086fd16d5163e2b38d5a8b1338fc3f944cf8eb221845b584cf1e79160e1e183c70a7e160c26e85878ce203fc4a7458387860f1c79b4581878a0f0c7f4846d0a37187c261c0a715c911ee26484cb129d116e1e18c270ae638aa1e7c3c507860f1c2a284db170611b4338861f014e2d7a1d6c3c30832101c6cc4311807e20da186c6130c2e09e217ec5930b3a18ea0bcc5c1007a3bc40bc42f389662e046f342e78d463bd2170c36f0c461c5a168c6ef0b9a1c6478b42cf808a3852166c4dd1c8e137a122c54304890aee4168e04851b0dc43e087f284bb1adc2518f9e848b0de43a8422984823b3a0f6c5d31e4507ae24f86210205077e31286231511072e2f685f5043105e626485bf0d05057627585e70d7504e63788f1681e30dbc3118102816b156469d40b38ab2040a032c39d057501861bf85431f61014e3ac886103163cf201ac3071781001e1bd8e1f1596192a001c6f50006001c01a820b1e6900d637a800309861d8464340078dba1bd4378807d000600d46db8da10986084479582a702c6001c16a8d0c806b1bd4378807d00060fdc20983fb0572321c6eb82110b7e1324795803d1e821ec43fa83d3088212a2004c2a70009000e37a8003001200d4200881d041635b201acd7304162072004c00307ee01f430386f90de21bd440e804504223ddc0048f2d1bda130436e800502c6346a004c0030dea2074303821100fa1bc436e840107ee35346eb82a70b8200243d480e7103a01147bb84c10f5e213c341858900ca058c68a40098392352c1208cad10723742002c2d5061a1f3c00280e70b0d00163e887cf109a039c79f4003890201f430386f10dea1b7400280530422110c0018cb9195a328c65b8ca5054e170412081c90f52039c41881631939000e30383f700a601147bb84810886084412986dd0dea1bc403e8005000635e469882a7047e2c8c50740038c0e0fdc02980451eee130423d844108860844246807d0dea1b74001803500c1000e30383f700a601147bb84c108f6110422186dd0dea1bc403e8005091a02cc0048dd71bf2091400181631a51002626086dd054e3d043d787d3109e1e2c3d687810f52039c00481630ef5002603480088167181c1fb80451eee130423d844108860844246807d0dea1b74030cd4d1aba090c00181631a09014e36e86f50de2181c03e800509020184078805b027200ac79380610dea120409c86dd0de2181c03e800500a600ac078805b169a0fdc35b87f701632eec7a0405380c21bd4240813900561b74378860700fa001407880b108ba) (q (ReplayFast.packedGroup 6 0xc0c5e042a58be2085211bc00304aa094404c8e7082f3000c1ce822b052233a44bc8181172a01240138d5917a105761cd8b9281c30d541a582c080c7000c0318036804b000c6e78774802b045c7d24003802a22dc267802507860f1c00189150a1a144c488890d0aca136427d878502be1772001c015116e133c2d0823700061d442d34003802a22dc26785a1046e15640708179000603fc7018759105a113a001c015116e133c00182a50bba05722d3c015116e133c474850d11dd168600a88b70ab203841e3856509f604ac7008e091056113e41b856e836b03fc7014025889e06d42b58024836b06ac45b8781115d069e1b1803481c3000c4484025800606d406787c1099e151c3aa40238ac61ce200ec3a10e7d000e0da8003003a069c012401d8ad20eb2001c003036222dc0da801d004621e440e88a101c23c2c442865d072a02d22ccc39b109915d61cc8e44893703fc70e43ad8e8e3ac219ac74f04d5087e1db821e854b16642d583c30d0108de2fa85130a0a2722001c1ad073600745d78037066a0ccc0d4800307720de401240038046169c11b8003091a06c445b83b506b60a243a3878502ee156415288d1119a23cc111836f072a1c2c3af8ecc866b126c3a38003035a12341d685a1105a15d419a45a1836215bc45b433590c20cd4461449b803a0ccc1cc81b500462ed41a581a920090f161cd873a875b06c445b81a90f59000e00181ad07890cd638b87f306de2332001c1b1116e0eb424d863b075a16842cc8003066a1832001c3c300061ff46d28dbd0c760eb42e1820b19160ffc44c45c380061ff41e18da50ca606242e181b51bc636f46b780690f3a098c7aa87b71d02352c6588f1119be09dc48d479d842a194e0da80030ffa378c6de85e30786369431d8205042235bc645826307fe00c4436463b8b4e166431d865300070eb400189210c4a25f2329cddb036a194c6f146ff9bc6194c6ed465d910a035c43c449b8cba265424d89808cbb124424a897c8b070dcc37f44158482328a17ac37f1f5d06d632e879d002a06d43e081b2836b10542468015116e1e74417865d099e1d543dd88910f72155c2b7882d10c21d6429485a70b42192c1d2873d078e06cc255858f0a8a33e42c18147036a206c0b9831704e20bd2417c65d0f3a105400a882e90930814139482f836612ac2a587c08cbb1e7443981791186005445b884f082a123432083790a960e6c3a387c11d5e187c3d6856f105e212432e85f9077212b40b7898a909f005425584148f3b005445b84cf082a0f0c1e384ab0f3a15947758d50909b0de45b743678c4a0d9a1e2c5a70b320f141e18baf08da11bc2a58638906f005440e88b690630d942fe482186463f42195c3730655207624c88a0903723cc5e3895c8813102463b47f78e8606823f5c807105d1f466f7882c8f9f0e0c39347cb892215ba3e0c17d16f91eee477817913a91ee6470817913691ebe1d3827a8f0b1e1446347ad8aae1564484479d82f61534715432b86560ee23c2c17912311d4608c87508f030f1c2c7477f89263ed23bdc11910851d8670c89228ea30f0c1e38b888e6b0e140c946ff86261e122dec3730b791aee14583050d6a2eda340c4e10d5217761e183c70a8e13722e0c269098916f614883130589162619781cf058d160e4e1817911c9133e00184ce8ae30dcc19584cb87360ee2227c015116d05764bb815d1386144c4ea80030d7626420aec3c302ba2754179c69d0bb905761e1850d139a136408f82f30292053c479812b123225a41b18e011c1600d200ac003082a057400a844f082b000c44c83ad8786024421442d38a86158c3a2857e804b000c461802510e5005600e80151e0a00da152c1791185057625188988107158427d403b87323b5a001c3ad07ee16842cc83c30076000c152840101061bfc1098f4b0c1a3d9410586dd0dea36a46b28dab0cc201a40ae42b98fd63df2152c3f70076000c1e18c190572000c01d83ad07ee16842cc83c30dfe36641098d7b082a18347b2821104161bd46ce86811ac6367c15382d7094225642c4896480070fec20580030107020c5f9403b875a05bc2b88583075a0f0c04182d31b4210440b181691b96345467882110416132c7958f350b7a0a9401d82d50a2e206a169c3c307f610146d7816302d2082c6868cef05a63cd22c1c3c31e9915c6285850f09ce0eb41e183c70106160c4e781690b8213744e8854902f215c22dec3c313760bcc4e242298b7a08a237fc3c30dfe366c20b8d988dff10142008da28d731bbc067468387422e4215cc2b909591a061e18e23031115de35c87ba875b0fdc2bb83ac8cef101c20e84131b3517ae2b2853c8bcf0fec2028c788b831a541e183c718ad16267428e8e8b073b6c4e28507137515de25683c3075a15dc1fd840716c6113a2bdc411190115de1d6857716ca113a2bbc3ad07862f2c22745759186188c43f444f878a0f1c227457187860f1c285850711d6327c472445b8ab20e4c3ce4179804a020c0bc42b9878a0f1c2b885770a79020e20a83c30572020c2be83fb18690ae61e283c3078e179c15c844f8af215cc29e4415878a0f0c1e3845b091a0ae42bd8575010614f20e3c7eb1e8105e6012844f038e1054001c3ad078636642088dbb042608446c18189078636642088dbb05720fdc2d085990c1a) (ReplayFast.packedGroup 6 0x4c26740278026009a2c2c5850e4911de266803908ed244630f8ae4921b0dfc356453586a614d439f490986f6331200dc3a5003524161d18c3c920305a41d948f583a613ca477c74f06f21e02178c54b0e51054606f80dd004e054462242ed85e20bb41ad48e98e32015a472c2971f8d11de076847691a3181c5e448cd82f61594259846709b122fe1c28e648b1b104c2c648b984560bfa455c5650d8a1d0c1d2873c8e6b159439a47e78f3e382443085e79056312432c856e8b2b0d7c3f3431986321652206c4070bcd0ff620683fc8e6b053c60e466b8a7e1cd202dc05b1ea9070e0e1866a911b151c47241538ace054a444c37517690b9e1bf82e68eb7152c77c41398b8e04e232ec3510cb90f363a483cc83c718b43ad41b7836e078a41fc5f7107d06460bd8190910f139c59547e786061f9a155c369055516561ce859491030d5c5ac486f8b8a35aa2c8c5c50b2121b62e28b528b5b0e0c5bc447f8b5a11fa41cc72b1e8516a62b28ea7046621622d1c56510b21cf22cdc565076b0de41cd83778e8e21b41d642f782320eca020c7430081092e34a838502323acc2ed84e110720eca0e0c39b0e9609ea0dfc7450495004e1da801306ea395430f80010382070c1cd835a8027004c44682831101004e009888d06ee0ed2009c013076906f61d2835a80270ea40de85a9002621bc1b188bf037e0c044828321111106fe1d48013117e21bc2d1859b037e06f445c88870ff6222417b8c0a8ff70d8c48445a9838206f41c0824f018639542d4859b0c6e0e94468437787321fea010c16b09b9006e2b1873e8027004c010801b06ee22ac063401b838206f400d88ef06ed006e0e081bd06f2093c00d48c986f60b02272c32509c90bde0df81c30d8e0e8417b46858ce21a1245cc37b1171096618a82589173070c0de88b38586161c160489586061c3e1b2870f1c6521ee3f280348ec30d9418487610e2921d65c283ae8e6b15842bf468581fe3c8a20ac74508f90ed600d83768767153c39a4377911a0a1443d424386de07aa11fc36f0c461284081401b873607040e1801b06f221d200dc23f0382006c0e183b3048508fe44a823f126e0ddc4648373123e06f41da841512661a1449788f5105a38144934415926e0dcc2cd85ad0dba23343548373123e0ddc46481bd076a253c6cb8d5f01fe1fba11fc23f1129090e1ad817b116600da11fc3b506ee08fc45981bd04861052459c0130042031244ac1c1038621d6474835a847f000471d837706e60d742cd85ad07660ed411f88750d5108fe4378875117e06f443d88b916be08fc6af4875917e300c3058685035222cc44a8875094202ca474c013003600840bd80c5006d1fee0e081c306ea39543fd835a917322e445f8679110d22ae31a83831ca9228e231824e8d0b1a144748301110e22fc48081af03620594192816b10de2234444828b178a228c48887e31c1219144558561121924461b58922921b14fc2598e110de613f2474c1b10d0a22fc4468901110e0dac0df81c3037a06bc4378285050621ec4408c211c1a1f940b189231e2a23a2484c303120b30845e14901835621d247ac8610eb20dac5dc8bcc91e714fc2bf4685835e1a12475c4a30afd1a163a6868511e623aa342c013004203140d0868491e707040de828510f623be1c1824e91d706c444648e986062222272c14f09c9239634a8e1091c3159461448d182f60e1471d48cd923e19e449b48c78606316a461c6531d3d22f636a884c916f0c0c62748af892636ca401c08b03a208522fac6a3100515d6250849914e509660f78e8e83bf077c50b86211445024e049837306ae09647d243b98a6a14e427c40938732387c134839906e60ee412c8e53049a0b1c11588290b9a17d4049857503523c02049c099049a0b1c2e687190456184c0498d490f6d17d613c85f504e5229e24c81968aeb3c2c039857484b308ac1b9839904b224a45ca835a84b308ac12c81cf0f3122862f38c7484b309642e281690a3109661cc861f000208ac02389790ea2096244ec4cf0bda109a44cc017001a031a339c67303310bce1798e831645224614883170589221638587d8846708cc764487f8a9e04340c948798d86192478648738b8e397a436c5a10e79054e25d815309f9216636a86cf099d214e31a86b090a31d644308bd4909f182c748484d8aca1ce241dc75910c22dac7128e32906f1d141bf87248497158c2a1873d0b421cfa124c24904960d6a335c5ef0cd6133a419c08d0112009a297c7250a5214bc39e8e3b030920be1c18c3f0e461c9c31584ce8b4317cc39386130b410f3636383cc903b1b1c750409596d60254247481b8ac235023ffc6630dde1b6a3feccc50db5012e02587ed07da174c394400380062fd2032c00300c91f0600187fe8f77000c71447b98006324a3dbc00310a51eb60018d548f3b000c673468980061a220a8c00302a11e160018abc8f03000c5f34595800616523bac0030ee91a6600186988ecb000c47a475180062142340c0031065197600189008ca7000c3b2463b800620ea12cc00304b1061600181848beb000c5854479800611e2232c00308c911fe001847e8bbb000c73745c380063f9a2d7c0031c25140600185008b57000c77f45a780063ad22d0c0031d59133e00185ae804f000c013444f808a0f9a1e3c76d0787)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d424c89ae8043233c0ca804b030600840d981c111990eee45a84990775233e45a898711aa233c45d48d5916a1564025817507820efc46a85270f36235e34a854700961d0c0208be1068e0d7470e80ff09c2137c2e785310e7a1cfc309818491ab0ef4469c743186d233e456850d116921de0d48876919b22d445285131175232e1bc879c918f151c2d38720918b012c4968998888f012c0ba83c1077e111a43fc5470e4a1c841a4862f0c52194c4618f030ee9218e1b181330aba19ca410c3a10da21d02409c4b910c514d639f8535068e245429e86150e4d20361458305185d20061c186d510b2170c31881db10011fb60a488e08bcf1b1c41044898ba610b2025c8b50096237c24c804b013a38143208643105620b441a88cf1cc221843b683a5091203442f388f10fda23b4289850d11c6239c2a387350b3617d446a88d711a60d7c01a47ed80960fac473850511c6151c6258743171a235c0678f0d0d56234c46286b3118e23522f3c04b05c2232a04ec4991019012e2f3809d009625221ddc9a90a0a26921d5c91b1059063e1c283b310fe0454013404b870a063c4c5874308fa0d0c1dd804b08ba0eac3c085ff0d861c1c0b7842e87770eec1de8da0831f063c4098385119a0eac3f683b2902724040c783bb077a204c6cc4901831e0084256418f9202063c0258021012212ac21449018aca12ec0a184fa831f063c362899309fd063e2b28901132613ec27f8537031d264e0a680bf08f3057c1d9418f82f615942a7853d09721b5427b84791326265422f842d031e25ec0b8832d0d5926561d981170d5a18bc2e98aea9203022405f8900932710a41eb86ad022e3fda05fc0b9017e009a4c8c72b0b41242e4c8890a92f7171c2e288be92932704289850513a6272c0d28917128326cc24c880d0d0a19041f58948813b179c04e88c111ff0e14020452d8a5a11b204ec5e7013a22ec46cc50d1159027646c81a509b20f742a48119128221dc447812b029a050c0a78027096604642a4817b0aca14f404e83b31346259c47f845a91b313644c485d3023225ec28b88d913a525ee26c89890ba604644c788d987660bdc752488f8aca379a406ce05101a25ea2f3c1ad11b2223c2ac870b02ee0efc1e087dd10be179a4c8c5131225262e4c589c70a2626da4c5c50d0a0a26f24c3c8ad0a0a2292466c04f1f1e3e5445f47ed8fda22fa17bc8cd05ed26062ab889e92ff1d54175497d8aae26a24bdc3bd077e155c24348cb9cd6232a4b4c365006925761d38ebc89130ef41df85570911240e19c870291ff12444d948d9834a21da45ac02111690ed62a383b4912f12644b7404b870a153c02583b3009e023c1f685cf117d222e0228f94804306c40104813912e125c44f40218042223a342c39511b1111e65d8b6a879f2d7430640219026008444b427b90c21d645b586851e7900860d58877113e09ec28785150abe0f3c2a0827b0dba0eec452895d115a12cc46085610e6a1d14169888b088e0c1c0108d80879f0f3c44d48dd8bba009c1f084dc91071d340d0427b835622ec40983bd077e21dc44b838f113e125c2af88830ac61d245c383a51f92222c13d864111ba22b2441c89f11b2220a1e7c1af079d21c64ab8b8d138d0f3e438819508820f3a46ec4871cee191246cc0d712d10f3e1e788c1102621b2442c353069a06fa436c4a905a51f661d281be879f204c436836510260eec1df83cf11b223742fe8621093a3db21e7c813079e1884385897b132605dc1e083bd077e157c24b87d9101e194424343cf82ee0f041df8ee50abe25fc4c983bb077e12741e7486d87760efc47f8903118a127449444e985220c5c27444c387aa21b4338884b0a5a187c2618eba90fb0c1c6a34813902621c60d58876902722141de83bf05a61d1424684a31136227c2af881311060e9400d81bf0c820e141c1848710e221f46f7880e92ef0e140df4969877a0efc2af8e79033524b6252892c92cb05dc1e083bf0a4e1e9c0cc493386ca248a442c8c112662594442874912bb257445d4885913e0efc0bb870b07821f6440783bd110a220c00d86411dca196424349658abe227a475c54111d525761b2870b02ee0f041df87dd0fc6217c49189598dd22d0249bc6d909fd24ce0d8888e925f18843f949298c420f3a493c5630e9215fa490c70b11812216490855f02ee0f041df88849027157c06b83bd077e123424488130f4e3ada490c79f1d6d247e2b38de683471d940d140c9848e032248dc3bf07821f62436c545129e3cf407f886916aa261a300c601039e1e644368207045e1a2c267437787360de42a5837692331d2401148ef8bde1bd43064013802623ba0a8c01302a10dde0098376876b004c1da459b8026166a2d1c0130b4516a600985a89187004c4614833802620ca42cc01310b12276009889c8b43004c2d0482f802620ba0dfc013037d05e60098178846f004c11b402580260092001c0130005019600980648f77004c3dd47b980261ee23dfc0130f7d1e76009879c8d13004c344478580261e123c0c0130f0120fe009883e8633004c18c477580261dd234cc0130d311d9600987648ca7004c329491580262c5a0c2c013030911e6009847888cb004c232475380261d4a2eec0130bb9170e00985c28b5f004c2d7450180261402423c013108d169e00985a6899f) (ReplayFast.packedGroup 6 0x187c1b881eb150615ac6038c331529076e0ed83ba8563126407841db82a606a4502415387562a742ac83ab153a0b740a982b1151a12640ed874714d20f0451988531506350c0688435083620d43b6882b04560e943a18a9f02ee3ea4139873103de296401a833d06be1f7452384af032238ba1e0c15307562a740ed874707770a0c53443ab835e0ac20edc15305ba0ac41a1862b0c62187c0d08a8308fa153c0bd8383083620b440281db14660e941158c3d0b0a2a343ba84d51186029c05583b285630ac453482dd02a60e0c1d587d9050628ca1d5cf7f05630b740a9839b0e8e2fb20edc3bb1055054e0a98aa103b62a740d789eb036229a41418a3307821d2454f8a8d071e0b741d5819b0332017c0958371047222a415880d30d6600cc3f283af034e0c047e88a5887830b744f581b114d20e3c1418a3307560e9440f86b305610eae1b8879f1c121d6443087e316d6123c79e87f3075e0aa4053861f1306291a158c2dd04560e941c7819b01a209cc17f81e114b21654523837b039e38bc28d84f283b72a8416e83c114660e9411581db13d605ec1c0835b051206b4534836503d62a0c061884315a603fc08c8a47152a3eac33f88650f8e364415841db85ba2a8411c88a903b629a41c787e71c02066c546805f1c0a034c019882c83b70dc41e08a3307560b741ba874b177a2a7c41681eb0ade144c0ed8a828777382475b8a8c80671d64430803287570b741dd83ab146608ac54681ad14d20d9424c81eb0206315454143ab877606b45348a8d06ca0e5475b80d70f3e38246a188610fc60eac24a8b41075e2a7c53b86710602236a1e0ca8d077f0e5424c83bd81ae02d21ddc56b05ba06540d9833b87362fb216ec2dd06750eae3f1885f12b20eba1b7ce5b0f950d76311836f0206126454642dd835a0b7419dc35d14d10b7619d8a1d0e8e0a0416e8a328677287419d828514d10cee4f58a1d15420cec41288691012381454641db891a12840ed403380420dc45b5818d0bfa03b4019877c86bb0a1450e433b83622a7216ec37917dd07763e8841a83b729dc2618a9483170c9c04941538abe2a3204ec1ab1409012e1ec84288043008445a88d90095008601088b5074e0ef41df889f013a399c0688ebc813b22d424c889e809722ec01088b503160cec36287890c82012c04e89a4809700841d3833b1d7a1b143c48f250972054c16e804b0f5e1d0c0ed8c070c8222d4141809d128625543b287750662046c0ee8aae85bb008419d86c50f12190416e88b5013a25ba19dc18b130e22d20edc641116a02744d9418b80421fb419d818b1182076c01082dd0e8601045a780031d7e0d744b1896d078625420c5c8b503160eac416875911ae23021d5c41b11690cee02588b502ea0f041df870b06e20cec1d5889b115a15543ee87911056217c2478b450add0eae45a818b00960dc438588b502ea0f041df87dd088e1e44415885f01fe123c2b78f3d0e2e029c24686710c3e2d0a19dc7ed0041076e3f488090fca1d6401088b506760eac22487430f5e076c2aa83bb0add076e01087430f5e033c1d386dd05ba012c4db8971178e380c4ab887101fe0cc434b826b06fe152c16386130a5e076c4624449916a38144d943ab8fc6012c45a817507820efc38589810fb90cee3f287590fc6008402588b502ea0f041df87ed11ae230438587dd031715544be4021804222d419d890f0a1a244c224818a8677008416e88fd116a012c1d5852712260cec4854527804215943628907004222d404e86410c863a9c47c444980420ef438588d3122d0eae01088b50fd2202470289068677069c39a88fa85bb008443b418b920e012c45a81750aae0eac7024021916a1564025817507820efc16e80210e160dc429387db0f3621a479e818b1149008616e8021116a2704289850513a625044e542dd8042248401088b50ab2012c0ba83c1077e1f6c48d8869105a15bc19d82dd0ce23cf424c89b28677012c0ba88b50ab20efc1e085270f36008407f84471dda047c4ad42dd809622d42ac83bf078205d429387a700420b7419d836306d20dc44b2897512b604ac2de89670c8a223c4e542dd89c2012c0ba83bf078222d42ac87db10d2008416e861f0fe611244d183d515b2263c259850b139511260258175077e0f0445a85590fb621a430f87f3123620b4010844885bb012c45a8559077e0f040ba85270f3606340538ea3123620b42b7848d0fb621a40108e9305ba1fcc4d184498f9626ca16ec04b116a15641df83c102ea149c3cd818d123620b42b784491135008646780210966151c16e85650d0a3fbc2d185a1109a22f429a45a18b4213e22d1c5650b451a162b284b30a8e1c84393869f0b470d1c1a685a31fda1cfa16ec2dd071e233c01088df0d0a225c70487e317f600d439a8838912f22d44678565004238040958de69073151c2fa894a8d0b233c2b28743004222d42ac88cd0ade0a0c6a1882b128e0a140688e09074a24d47008e6b025620e216ec74305ba1d1c4b942dd919e008446f8547116a166c46a873512be0a2c1828897119e00842a3859b0e6a257c1c98565096622d42ac804b0ade116c415882d025638243e487591e86066c70e86b30e5e1cac36786d501a203fc16e896f09be0784342869f1276197413e48df80960d8c1b4874711ab151c2fa894c919b)) (q (ReplayFast.packedGroup 6 0x1f94548856d0d023bda490c7750b5121460488d74908b1d5475c46cd971e161c5ce44a78aca1d0c5c34495829221da155c0c30ad61b345308a3d13c2299424a85570ade20b44908759178e299c77680ff10c20da44228a6f055638cc42886710a8a13842538e8303111b362ba80c30ad63dfc3668941128727f428b8a0892831b340a4891f1aa524b6259858e8d9b030c366892d128221144a185570ade20b441a87590eda2f1c1e181591405250e539851115152506366856b1282155c2b7882d106a1db40d983c30eb22f1c3f6815982b2295a4a0ca011526301c3f68a8a925b27dc51f85110fda2912366c9dd13ae279c2ab856f106a1db41e189df02b31b344968158927f2b8c28b8ade908b12cc2a383830d2a22347598e35108924f629b8e268d5b0e0c29584b90e4a1ab4393493b96ba24d630685cb0429241611589048f5f1d0c3d7492d833e13fa490ca6d0a2e298246fcee311bd246e41688350eda1df248bc3dd0859237e46f8a98922b299c487ca451532244c501490194ce27a454c81a714ad23862b580c3036522f61b2836313e122d60bf899e826f04dc040440993ae27dc5018c071415048e20480bb004d030e1c08565018612cc2a481230232064c05b88b3913613ea457c2831459227e24c849f14fd213614189f48187030c2eac6d9029e13fa0c7c5590aae2802086ca291d6e2992061c0c3021a21340c7410d8ad6030c56984ab1166240408685d5115e0034044842f085217241f645d58aca122629584fa821b059424440c3916615942b58901021a1cdc0c786cf0daa21643ed897b117e211c2ea889f0956030c129489f8a9e05ec48a8431116a022405e8252831f11e42a781a50aca0e0457784fd0a6612e425d80bd121e22f40c7410d916606942b58755113e04342ac88e0837b08ac0de4915818618d42374913871e3bda485c381004e02f4485490f870202f42d5890b822a064a480c8b31aa5227e4fd889f141522ce1c0890110ee05340a188b292031b142b28900920f064c480c52b09f123f6565885891f7127c53148f9845e095245ec0d901ca1d0432487db1c7111e60a68143017a11e2426c54f115e05342b283810d9e1b544c887db0f7608bc58c861c8e6f18ac7cc88be8e1f186461645b58d9e1b543ed87bb0b6a2b2a358c04d0e7d04360d28565070205ec061884315a60454086870f074a3f2432386b10e7a18cc42c470f9d72159407284090e1e0d44426873715dd213642688bd0d9e230412a470f8e7a1cfc6268cc689132dfc00a80911e62171c24446c98ce21c3a35fc54f0d921afc41748f194ba144c52b436f94a6295c51d8a5506de3eaa44fca0313f2227c4fb48ed8786297a473c83302e123864738aa7150e2a441b788e091cf144c5338a9b0ec22912457c381022e1e3c45748e38a5634b2470ca4b1f562a6246fcaa70cfe292a46dca670a2629b246cca9b0a262a9a46bc61d099d235644d84fe91a7280c2898a088b6b0d542da48cf828614ca236c4ad08d92306319862d099d1026460802687fb3f841fe84091b3122ee2d580a48d7f1afc37788ba83470e8c0d148cd9fda078a462c3df1e5d23062d58f5291771f6c45f48b5803e12ec5a548a9845638bc45a8b47115122d619681cf010e3f5a1e1c35f0785226e0a6889a9167057c457c193017b02dc05e46ad8c621ab20c7c0a5031d22b614b8c3c915302dc01348a58456093a44fc3030cfe1c3a16cc4b30a8a0b6244dc143004d225e24f8a8690ef1b1427f485d849e094c2e2885c802b0e0400a487181c237cc163484b839e38bc129871911ed02ae2a780aa901307bc1908c108fd7128c1ea84288d030cfc61744538e4606121a1c7eb08a50bf60c28f0c817b02f401340ab90720e941c2817b16221d0c404847d06861a1c34982fd0eea1a0435580ab053a39d41d94809870a1d0c23e8be90f021a1c40448398e861c8c4178c3f10131dd43618f0c8ffb1d0c41747e98d7a1dd23edc6310c56133a321c643115d0f1e41a835f078d1f4646881848efb0d945dc89228dfb0da40c6468391323c02313c61f15d5179e1f084e086230c4478345bd86f622422d1c1470bcd168605380ff186516162b78e5b0c4d0bfe251884a812b0bfc7bb4021804202520dbc021036d002e010800a8593091c164453587ca058c10e45278cfe311a28dc5410946249a26ac0a71845112641487fc888f2b2c66680e305390f0624684c287770dac0f543ab83de1a0c068893c82a7157c0a9435d814e0eca19ec383037d054e32180d71d6e39dc457409d82a628140d5809c85ff004425f41db86f6073c14888b2813b027454e8557151902760ed8a9d02a602720edc153140a06940ed42dd845619bc17f864101a222ba0edc153140a27ac0ed82dd0e861d1c54f8a69151a381441a876d034e29641428a1d05062fe451942dd93d62a8416e8a1d151a0cf47028499148e20b437e875910c2187c5b5848f1e7a03fc05386711e390b761ae8aa083b727ac0a98a0502fa0b740ed8aa103422a0c1d380cf0b5a0bac2a38a95083620b43ac8bc7148e2db43a885f30cbe0134003826b05222e820edc2dd13d6054c502817d019e076c519822b151a381424c882d0dfa1d6430f848f014e0cf4523837b127e1d4219ec9eb151a381441688611e7a19c43ac848f014e2dac07f84990dfa) (ReplayFast.packedGroup 6 0x20b44308155016a1594785872b054a3d0a05ac89f0052019c1cc822b06ea15ac2a88129072602d40688f0b061a3aac0e5858b0001072e2da85ea832300042c58b9482ab28244fb8715141504a61b78a5e821b28dc06b8a90818f28dc75b8a9080df2a445458a5513ce2034521406780520dd403383330995019e0148b5b018e019c30780c700ce01bc014406780ce02440638067005204341d883b706ea15943f8885b05da07e4304820502aa23da086c0c700ce00a41ba83b707622f5c10a821d03a6073c301880107620edc1ba85650e8e05640ae88710cbe0644369820680cf031c01480670c1e01be18d83970395019e033806f00520ec438d8067018e07042b287f110b60bb40fc860d11ca1b4c6a94067818e00a4033831b0c1e085410e81d303a223bc08682fa80cf1c6c063802902520ec41ba856503ea164c5ae86d5042e1f040e783b9010e21bc03341f583820dd40fa82170c1a18cc600825106aa24520fac56507620dd40e981cf02b2200427c412980520ec438d8565043a070449d40c78f760394094802906ea031c10f81f7040607d2094c02906ea031c10f81f7025207d646281559202192a094c1f503ee0dd418d839703a60744031815505f223e41ad84cf052e009c21e80a5049a1cd4094421f8052031c18d86d9029e0bea063c7bb01ca031a037c06f02c61762063c0c70122031c0b18029038215946f38d52818f031c10f856b095600a41ba842f0be2081473981ad11321d1c42e421f818e1c6c014821d0c0608540e781d103a60dd41d8880100cf159427c84fb10b20534033821e83230644438421f81ee23f2063c89f0ad612ac3dd88bb126e1c6c0148935043e25042c881d3018e094a4a0c3e91f460ff249bca71145629cc0a989fc91771c6c014821d042a074c47781d1126a031c27f8143029a226c7b888ba926b070401449318a8a0f7c26e491582c605a40438fc702452406117893091f30e5c74a48f782b2057201dc37507323c2c01d822b188208ac72081f10eea3b8409145038aca1cac281471d8e3a18ac5a548e784e20bea2c5c61f0b1523962e28bce91c314a47ad48718cbe21c2462c565165122360708e2e90e323e4325406d80da379a369c0c10176226c44742a5896603dc27c421f801a074446282a5043d183e0a7808b0c1d072e2b28b290db2072c08688708397074460081cb0cbd0be61aa822f05f21b4c267487185f60be414b81f5024514660e7887085db15941d88375043e087428c81d310b605640fc83b905d9091e7b98eca818f06b444c88c50b3e031c2f785ed02b9031e0d683b106ea301410f85191e0a031c123801f1969183e043888c840f300405d889b02e2183c5d881cf0a32081c43984fe8c1f030409185d9042a091c30748c59ce607fa446c16911ca048a0ffc935043904a61ba81ad029e05c402381ff1e12007c0e7812890df12ec2d585b485db0bb428148018a720bb23e0c1d1042d1eee0d480288f73164c66447b38a7216d2029c0530f3d1c6e1db8028861b0e6411583751cae095418686368dff1bfc32886571bb9183e0bf87b28beb073c47b8e2e8bb33c3c27f425584aa174412745b598260d6a2c7c027017a0292176c4b918262b2c267415582aa16ac176456794da27845278a670a3b203451e448986d60da455c444d82a62992188c51d191d0ade2b3814903450ad607281228567151c2fa415b8a56183a086c15b02aa048a071c11f1739030e1c5838d144d00a6061856b0366038c086822b06f605243c785670346076460a8028826f022403b40e38ad6030c0868029036611343dc83a702921e3c143837b11c21b3c36a88c11aa604dc071822f0f56095412880bb056a239a09bc7550e56078c15540298ad6030c0d981490ace379c446856b09560acc44f856b018606cc08681490f1e159c0d1811b0052065427382b719e6346c6a980ed07ee02346478059026d0ade08680c30ad606cc1d1837b050e08ac41487550292163c27f852b0a6e1cac36a87db0c3a1eea159c88d018615ac08688c5056e227c2b580c303660524143810d06f625741d384e9019e01d40718bdf11e208bc3098f0712c20acc12b42b7836605242b3828706f61d541d3895d0622238436786d50fb62f7c78384890e361a842da87c1056e1762244c4891d0d0c460b588e10d9e1b543ed894506aa08bc3e0880110de0c42470c14909fd23166a9888d8ad6030c3dcc4950365056639581588f5f1a94462444d925a06ca071c95d05d6033c0718bdf0f710aee5648513158d0aae2a587ba83d72b0c2898ac482b3078c42c410d81860aac0ac8a3d13c229941b482bb14ce3814415882d1c121d6440288611dda063407f80a7173a298c21a849103d629b47188a6f0706151c7f583c9089a187c49689fb1c7204320f5ca6514c628f407f8a670aae0da444681eb14dd0aee5e387590575129e0f58a4082b3030c2b581b3125a030c47081590f5e129c4a0882d106a1d643b68bc71229129e06184a711c205643d781491c0a20b441a87590eda2f1c49b89008f5f27bc28989e882b3030c2b581b311c2030c25387af128220b441a87590eda2f1c1e181589283030c70284a68f5f27a43d789f11f56396c70248e191c2291424a86818a26292a253ca4313ce2a2c6038bc715261d643f283c314aa129c5218bc70eb2))) (q (q (ReplayFast.packedGroup 6 0x24dc453421d874605f47a285c3058907ce0f98603043924de2478edf144523f63ba8788917707cc70743b986e60ee243ac2311ea5155e2598bac86ef1d1c75f4053813a21d4029837700ce15642ab88fc8f5f11040ef875910c2229c25287f31445155e0d68029083620b43ac839686ef21d40268029050227ca0c7c9f313ae063c0ee40538aae21d402983bf14fd014e47e8557035a21d40268052818f144c4f740538aca0ddc0e08029065215ac07280530966151408f80e309be1ebc49b8e690aea12b42ce84391d3a18345d48c0f18721bac0864053917624fc02983bf1515014e0298513018d24fe1408946926f12cc2b287af10b213e22abc8fd10ea01340e089ff035a15941bb8a0b129600a42ba893f0aae25042b7882d096615144308587126d252e01480e312830a044a049498aea03c2029c37100a5251e58985131629251650d85131441250656a851315a124ee1428ab0926f2aa41708aaa8487298c1218a6e8813217c4348e090ed606642048b6a926b0a0c43a45518aa22cba490c28305022b3a48ac499140121d6512886f90ea21bc2b8c74b0ae121d643785e510ea0852480c7e70c89228608d817090df28dc44e88a110de283202fc04d1d31008602f80211c391f0607f87c091fb08542f248a1914228e247cc49f11b9032618b829106fe05ec08b83b3198a0b04024809b01912376099845a89370db424d48c78a960bd2437c235145d19b62cf8bbe809b013443781a914790a76336829c888f05f43de822f088d01360d488dd10de23e4463856b11fa146402648fd91f2047c34e85888a333afc08f837b065a1462026c37b0eaa013247cc8c711ef0274473c50514cd23760d485e4918f06a401485e49187075c7104627891e1fcc053862691770a044ec404d874e05f406782eb009a17cc1178448915b38142828a8a914f27c417089d888a7127c229422d845a3d4a450ca37111a0acc2898a30913b00a4446486f850621bc51b8513146224b4446c50d013921fe13f8a2090df21bc1418a2490df21bc10a828310eb073c2828b23146121ce1418a3890e31264549486f875217920fac3a703e9218e07f884290bb0e546fb485b8cba09d241dc54511b920e60a08bfc9027187c4c2403381a6017c019479d819e1e2437a87548f030e1c1ad473b87fa102c20b841918f11cc6644840518fd1abe3c3891d0d5d1c062f984ce8d1f18c434f88be852f0a5c0888dfa8bd712cc2f546538e5639b43ba45a982662d4432244e389c621fc314862f0d1a1dd446141fd8a960c5c0fe8e87107207e20fec37f074a1a840fe44e38d9621fc463869f0c92230a1abc74317d2010434a8be106920d1c7548629030a133c39d85ed0e010aae15586290c5e248442c868f10250aae2a58e870d960aac35086490b5107f634786530eea3a3c11981fd0b850bc63ad854b0c8e19244c887750f3a169c25a8f030e620bc4271835702cd194e2a589910466194a17ec3a50e862fa417e878106921a1c3ba8233099d1a1e3a186871d510bf62ce864905f920e6314862f0ca51c8e21a8722854b1d0c152480986d22f8a400c36918b219ec5d947f186063032321c3a11849035e06b8642821f043c08d80268cfb1aac36383250d321c0a33ac3391ca110260958b56854b0e9441c85291f921cf432382a486832e1c36386ab064a14a43fe85ed0e0d0b6e2598408844f15941a041b786e219fc5e38e3f0f4904061b8870b0516040433a82a90cfa1d7c16d8227036d1f2e42c88128f83073c196888c83770c1c17641b9837206ec3eb40eb8ab603aa3ddc4b11f1234ca394c1d9004d1c8e2ad8fd2837f0dfc0df45f58a7e137a2c3c371107503860e78e2f0bea161c070471b8c4a02bc2528c510efd1b4e32987408d5b0c0c1764673870618c42e387288c1f0e0c31888f48c0308ac1ce88ac8bcf19dc45045d98c8a0272010c0ed004116d633c8309032d16460bd83810379163e3a48fd48b171b1448c455195fa129455a452f8d3a1c22248c64515e907d61bd87430d2e09ac391862b03e9019e2488066863f1d2c18f43b784620eda281c35506960b12265ca13094a2782244c0d11171114e24c8ac085eb1d3c17a44098a8e3fbc34243bd86c20d7c50743b9864e2ed21dbc39d1ddd0ec628f8a0a868338240bb843509f213fc257812b0fba0d040cc431b863609941318cd4824f1a940938b96872f279c2528a1886df155c3e5431b9ae20984670430d8b56163a17cc4b30d590bb61c9886285630cbc30042a58e86114a12cc39d101100561968014849b04742f342358aae0ac210fc1431325085e1af8488842b00a404e42078de221ca0fcc39d04b107d63a1852e832f0d8c43a41798c2622720aac38f0ce503be20980ee829f0dec0bc41298aae156456d4067872a0ef201dc43d046900a6014837500ce00ec5f740b58aca2ca436c88e6807700a4033803b029e0c7436c8fd0807700a43a3806703520e6411580b50076332c09481810a722e5444d8503080504a601481a91d2e03440d685650382019c0c5839904560dd42da81bd18ba13f40958d3d02be2b6420488a700dd02d6014806706ea02d40c881bc816b00a4033818b0e8e06b40d4818f0382227c2b7882d10c2055405a85650252034474b819718ba2632094c02900ce062c3a381ad0352063c0e0889f0ade) (ReplayFast.packedGroup 6 0x2e4079815c817f03cc05f80b9024a09b41218449050a2b5c5548cff159a1b244c4426d865a02e405f811f01e61a8c1f88b210a06090c0eb8295069e1dd44eb84030f05090e09283a901e63a6a0f4c9fb03ab06b44eb4125824a02e4079809d03731434504415d8a1a2b52092c0bf056602e4079815d13f5008642f88691c121dac0cc8e090e1605dc0cd81b9004102e605f811f048602e434e81d5035a07a4092855904da15bc04e882b1c121914162828514210b1604e86450bce12420eac0bf017215640ea811f0d3a15bc136c89f0bb615d20eac0f30ad6036c05c8677048615ac05f80b903aa02744158e090c8a20b417089410921075616c82f30c160244255842e819304ac5fb88868173090c0ea80c9050a02fc12181d5058a03242ac826d10be02e404e837d8a1a288205cc32d131202e43388b4108362c3a064c1ad142603241bbc09d0633143453642c5905609b4142882b04da38240ea8121035a090c064809d0c8a1bbc59340c9835a0cb405c80c884db382405f81d502420b14700812b04da1e0c2a4832d023e12cc05c817101223b12162c46503ab0cb412180bf023e03cc2b582c506321d541b9815d013a0ddc669821d05222f4c3b181d486ef143452e86450f3e21844f78825154d0c66079856b06310b1612180bf01e615ac510850d013a06cc0aec15d058a18f2170c86105c2209452f42e185c22aca18cc3b903650b1608f84b30aca057473482ab8c3e00040b3426d813a1914508415d865a047c1b9815d04da0aac59082c51d46075c14a877511ad0aae1d286a50d221dd4267827519ea18740f88e7a84db19743488502848702fc19683f10d46047c28182430e7e1e0c1a78ebf01e6194c2014243817e1564079856b0486036c1364243848615ba136c0bf05660274173882b1c1219141bb8a4e8487086c58485748437227c2b74121865a0df41488bd3043a1d8c0908026817f086c05f41eb850a27ca05fc0bf03d603cc0d689fa817f02fc10dc28508bd07f608b837d02f60a441ce83191121064e57a8aff11f22c1205fc1eb017e02740d688e68193156412140bf899603240f58b11066215640d6824301731e3c08b837d12a615340c980b9017e226c1cc40c983d61444064845f075215ac3aa8d51065a0e9408b837d0f1e13a42b28c5f03fa1cf432389530a9a21640c981d7174a02e405f826d0435032628881eb022e0324196845f03fa0aac6a841fd86c215646a9809102e204ac0aa88f108b60c1c44b40c983fa032239fc32d03ae3f6a288c1eb035a236a265c1eb08cb06b45094399810e05c2135cb030a0a2c120f5c1eb04d603cc1cc8e9884d725140f5826b08c90e661cc874f06551196079846511a511261ce844888cb0a140f5851108ca2adc23281eb04d6031a232c28503d61194265426b874a1d0c1988697171a0bf413585290e7e1e3438444cb8a22299a232c1eb0ab211943ac882d0ade144c282809d11560aac44b4465874a3a2c25280ff09961d0c1988697171a0bf41358855058e14a453185d108c9132e28884cb14da0aac382c509013914463a383b88923124458241eb83d6117e50d89450a0a1444198809d08be2852334ca1b128a284c302c50508f7070404e42358bb2297a0f5c1eb01e6282c07981eb046a280215dc23513cd07ae23d81eb06621c143348ab9158e1414288893b08be2afa0f5c47b03d608d415d41d583aa009a23dc47b0e0a212419886050a0a14441428b3f08be2cd2424c7050cd30a1419886690a0a1444424845f046a2ce2424c235166120fe11a8a648e0b070404e85050d372a2c11a8a9a8cd308d459b447b9aa213a423d4605850a2cf223dc5591aa623c40488393065a2364204882488bf2d8436283eb0c0a1dd2224c1ef08f50ede2618a7a8747123444f84c30ae90ade099815484f30a443b1810f043b06041db40f3874603cc19881c3043a037406f810f058e140c13c82110e0a1c24395820304e909e6079833112ae08760e18331074605cc0af82c70a062c6c13c82730c8e08140c2870483871a2c34d40f3834a03cc0d4856b15ce0374048808b056e253404e850d0a16117a079c1a501e60cb41bf89551142255c0b9815f03861e2432486470b86087416382951185070e0b9815f06fe205c5d081c30892079445d85c28893051409f83a302fa1e1441f82310891070e1bf856907462d740e1821c81e70cb4079445f8a0a2d22079c56b035225fc4aa88a1102e255c0b9815f01e61d5406787750d2219a40f2850315b23a8c3c280cb014903ce4ab817302be15ac4bf89551142205c1d18e5f03ca0b1c28187850eaa21242b5845f1eee15d42568de11b5a37140798c8e88bf10b42178f9f08be21d24abc0dd01be043c6ba49558522051c18b876302e635d406e810e90b71dd442d48a18292228415b495183be37a215bc78f056d25365748785004e021c7fc494b8a1a142c53d49478ad6143468144cb8996298a3d6c09103e51bbe11a8285164919de36381f882bb192436a815c8bcf297c11a8a5484db09b40f887ac8af718843bf440d8bce19dc206857a8d371a6c377426b8e8609aa377c6ef0eea033a4a0c74b077124fe68d84ed1b8923f62958f8086333d1418c46ef8d361a2c37788fc9187075c3ba465d86aa230c32e413783e204da49bc6030c12133a453c8610eb2)) (q (ReplayFast.packedGroup 6 0x4c50189e90ab20774540869b153229141bc854b0e8e166c04e86bb17ca295a009c05f035a031c34d805f018e000c50189e908f615640ee8a8100261d3c19b850b14ea17fc361870682330dbc54840c780be06b408c8129018e2f1c3ac882d1c0a07ea094c0530d010466302805f8232017c50941198252017c0c181eb049608cc2ac811914da143404e84d90792189424f80f104d60d7453741eb8252017c46d412980be284c02f81eb000608cc10f88fb0252161210fc21f00be29ba137c5550ab22b72136c16b076509ae24f83430835092e02f800313f508ce02f81eb14c5087e0c180ab0bc907ae02f81eb00be060c11982f7043e21dc46d423380be07ac04e805f03061414533824b0631086e2848a6680bf086c142800313e6156402f421b850a000c4f9838f00a6283c1de882b106a38243b68e0107863bdc1d7812b1422288418086c705f607bc2f2405f80be15ba0fdc513152102365d3808c83d30e943638af282c324c478b8ad8829312340a4849902c1064e1d889fe8283050414b418380063a620b0c4c31675057654d85b51531052e14583450c890526250849916610446192814b02e103de0c0815c816b0c0c15b409f874a3a9c13e86b303c21652046c32503f60e7441c8026800706a4001404181960102001c0030bc90106659850d0855000e0d280b50082000c2b584ab113e18f404687ed0eaa2542046c003113e15ac255809f016a014c0208387013a023404880df01ba17741d3817d1aea10a437b83dd07b609bc0138c090ee9029611986990f1102362aa80030ad6067c2b7893f105a20d43aa876d0b46142c046409f8ad6257404e855502e6057c0a38ae700060104029838701960e9c05a817d0956227c2b7882d106a1db4285808d013e0f741ed842f0f0a1e741188775014a0d6c3338ea2811b1d640298a3f0aa20f0c1708af68083000c0658569016a05f42b585470956227c020808d01ee0f7408880dd02921d940cf80cf0f122ab414b84b7053614f421f859d0e5904462b48111074e2b9c0b98785085e08c45ae80a51d4610f42d340f7816a24b405a80030ad612ac44f804101ed05262b4817d0e1e14f425b84b50eca0f8c3ba40f792960272046c0030ad612ac05a8547011a027c06e80df0bba13741358428813f064c0b9408d816a000c2b584ab113e023406e80df0bba138434f868d0eea1e2406788ef00a602d427082d10dfd023605a80030ad612ac44f804112ba2b9c0b9809d028e057c2aa84e104361a7c346882d0eea1d64046878880830e9c3f6869500821d0c04e8349019e2f8434387750b9e234449f816109c1023640b81831c361542001c1a9016a069449685e500a6000c05a856b02920e1c1d3856902fa03dc0b980dd01be17740f482330eaa0b9478b8823019e39a440b809f048612dc171808d1e3108ce34c86b8829315142b4878912fe1a64126811109c2137c1ef84b50ee90446088815f0345000e2f283a70ad202d4001817301ba037c2ee81e90d3e1a343ba82330b4e2d740a483d5173610b4135c4b7106505262b480b5000605cc06f80dd0bba07a434f868d0eea08cc2d380530292033c168856b095a09ac1f08765155a0d54492426b927a39a2001c1490ad205f405a85450006051c40b8ba1028a04fc0ae85370f7e17dc25a8775033e09da121caeb1cd107ae509883f14dd07a62a284df09c212dc09cc3e1034503de2a2817d028a04fc07b815d1e8a0d6c29b82310bba1e141f084e102722e64611846b007e326a0c9c1630851060e18888ef07f905260c185e50f1205cc05a80df01ba17740a441838f1202d40af81490bc905762a2853d087620ea0a4c6490c8e0bc42d3834909c23c0c1ef8774811b1514007800d023a0f8441d81710a6e00fc046846c824b34642768dc281e70ce438340c98482362a05ac1a5016a060c0ae80b5832606a405a8513092a29b205ac0c9032602d40268495178e1d643f28513146e0e3413f8ef7144102d6064819312ba014c0f48363029204945e387950eb21f1c3f283c3016a0ebc19f880901e6297205ac301061202d452e41e9835222ac1c381e881e71b6407941e9874e168c1f586c5013e1ecc79241938a0a02720c1c1a914cd05761428a1a824b014c1428a0e81e70c847e840c983523bf44f040bf815e0a2c182880081731264521405f89322862029c29f01720324029804d124221ba029c0b9024a0a7c05c886f017e014c273805f0d8e142c0798283066209ac4278afc81e70dcc18f405f80be0a7c05c886f017e014c27380c90a1603cc08f869d0506064c2ed8afc81e714142aa84e704d62c4c4808afa819315c405f405f817e2c4414f80b900be02fc19882f50a52231c3a783350d2e1c243c683ac817f0a7c05c804d017e06e402940bf853e02e4029850d017e21bc43f8a6c817f032405f829f0172014c43781ad0a1a0df44f78395098215541b68aa700422092064c0c9053e02e4029886f01e609fc18c40f3853e02e407940c9853e0ca405f82e7017221bc1ca811f00a61554286850b01920664704882b017e0a7c05c80530aaa15bc44b8b0914f50496140886e81e70df402940bf853e02e405f805281b7143452e40bf89ce251a05cc0f3017e02e40f581e8817f03cc2b5818301b603cc05f80b9128227ea05fc0bf050a049205fc0bf013a) (ReplayFast.packedGroup 6 0xc47382148543075403389e084df075414f8065000629bc0f5c3a70e862d3c1c182a505d61af415040a1808202640504139905a187c3ac85870dfa14dc26a411594520efc532408d8232019e0d2800300ce04e4014877b013a155408a808d113e15bc41a876d078607ac6a180d10776294c45c8a2c822b019c014809d0aaa019447f82c4811b0eec4ff406781b6027403380030a0a09bc4218115140604e4282855500ca0acc3f386c715163adc3718a3101a20232033c00300ca027413780670aaa0b1609c8a0b10e20a0c1628a38856714142aa835f016a295a137c0030aaa04e415982d10a0a09ba168c89f10e6155450582c58ade20d43b683c31a86122452f42b38aaa04e41af80650e8602ac14189f5016a0d04513426f87762a0209cc1a501b60754137813900ca23fc001877b053b29bc1dd8a628273036c0ea88f680cf1fdc00140658006019c16882b3053a15a4162863507061d6c71a868d02722a441418e05146e20d436587750eda019417142d185660b14168800300ce0e0c71a875b0d1a08542aa835f0272282405a8a5d050628dc3ba866e85a304e4168800301b602742aa835f0272282454380b50506106c52e8a371056398416c42b382723404159429d81b602742aa8139053a20ac41a8e610eda0b4414183c3146e000c52e82d995220b7454342d183aa29b214bc775080506e630782ba8273036c446411983aa3a6206dc0290005019e001829700520274286850500ce036c3bd8a9880cf019c00182970052027428680db8aaa0eec5434067858a019c14b800300520274282850d06d627bc54c8119037215a4168882d043e1d64430838b1dda063438b8e3301b603fc053861f0ce2051c0a0813917550b462aa82d8823314142868a990aaa246c28582d10add019e03381a5058a0b8414b8003005202742868a8713de28dc1c6821f02310b8e1e18a5c85c30b1414b800300520274282850d0aaa27bc51b8a99071a087c16cc56f0782252a033c00300520274282850d05b22a643bd806685b30b1414b80030052027416c800300520274033c50d14122a1c51b806715210b66282850d141227bc51b8a9903d6142c168c48d076d0b160ea800300520dda14bc003113a2a9a0eac003052e062c001837517d6075400181dd805202742868a4a83ab06a40d6829703aa0de43a38bee83ab07740018375042a2fac14e882d10c2000c1ba829717d60a7c1628bbd03a90b16001821506ea2fac2868aa6853b155428688970add07760ee829d0005077614b800306ea2fac10a80291c820ccc0ee82bb8cde07bc01241dd8a1a35444a589ef14ba2a9c0ee88dc8567085400142a18ad2111a14bc1a9052d04061c88100852f000c14b8029013a14341ba8beb146d0a5e0018029013a0a5c14ec029013a11840dc4297877e14342308a9084fb152466742798c8e1a643e8870284ef0a0451c414b82ee052a135c28b072616a212fc62f0c522162125c85f0a4d035e06b8e7710b9090e2928486847f15a406786430ea904460a081111d1908ce1988ae0845b20b441a821f0eb21db45e383c31659087e1b4882d0e1a20d20fdc5f9122d053e18b814e83d71c2c1c7855902ee0d7c6a1856f04be20b441a875f10c21db45a082a1124503de07b883a83d30c5c13c418f864607a20c1c35f0fe104a62cb87ca81e305fc30040c782fa241202fc0fb0539010605d822c80270e941d540038006010402f81ad03d627cc2ac801308361ebc41640138082285c0c18559025203c406380130a8a01045118a1509860f54246856f105a1d64430823e8307000c02089f28253017c00985450252166c04e41298082004c02f8c4b06f903c6020818f0a2e2882063c04100be06b44ec404180be06b40638559043e03c4020836d113e15bc0ef882d10c21ebc38b8a888083004c2a380f10306017c0d6856b0956227c2cd8747008103c60fd812900260f54063821f0306156402f81ad00a603c4438856f105a1d644538e8b014e03fc12188230bb507ee009805f0466031c00985450306017c54882811c0a28dc415859b0e8e138c70481fb0139087e10f805f035a0aea10fc05f035a27c40c1801300be06b42a3859b0e8e087c2b5845309560106020809c843f017c00985470e8e3f1431488cb00be04a40d6828113b60ccc3d64183818e060c00981290ab203c410f423f8c4e161a10fc01300be312c0e0809d02521d2c0638183035a2a4c1b38e05151220ac41683d51c121d6445386451d16029c52f80ff103a1aac23a824281e303c40eec48d0986227a0c1c05f002606b462582bb13e104a60098183043e04a4063805f14f615640ee8a710466252453e42338a8a166c446421f8026031c02f8183189629f42ac894883f7191452e41838306063c0f58517154d07ae02f83330b31063e0c7805e83ab277438a89ee8253017c0d689e3030604a20c9ce4d031104a602f81ad13c6017c0948517035a27ba0c7c1c10a1602720c1c0c70ab208fa094c05f002606b462589f0818f004c0018183018e04a40c78555013a282c3668192831f282c0c983c101e1060e00980c700be06b40018129076a14c42a98915031e15bc4ff882d17361d6424d41298006075402f40c780be000c063809d0382250a063c50b13f9004e009805f075219a2009c05f035a014c001805f018e)))) (q (q (q (ReplayFast.packedGroup 6 0x45210acb6b0f3621ac49741fd884601147bb41f38dd6000a0eec3a10eea3ee20eac4b30a861584442868505b614f430a88591a81000e00184f083a3000c45841c38006296a0dec003150906960018520833b000c54b419b8006281a0c7c003166505ee0018a48828f000c50f413b800627b209cc003151d04660018aa2822f000c53c41119a9e3d92081c32103de040c33781110eba23940124111820619bc08888e501e20d242f6818f0c190446081866f01e20d240f783210a69040e0078103069222e461d8682820719bc45c81ef0456026444c84331e0e2ffc11b81d11a6a171410c40f1845630c471c40d78abe035a076c6d5163903562e28d3481a7150c3a6857e817b0e5c53f40b78e9202dc05cc3a5103d02de3f48fca8167000c5358a5b06062922007c00f002a0a4c45440338066066201dc72b00762162014c1af001e000c0144039800629ac01c8a1e813f000c5248a6b06122a8a01cc27f146900a60a38066801f06b4050809d00721b1401c81a5001e02cc050809d15de027c1158381014202740bd83a507d63a5c7808e7b0c8e09c4014825509ca18dc2a681ca8167003c0d280e4801f028404e80390702159436280b3001e057c0a180bd120d02ce0d781a5013e028404e80391dba1b142b28d41029a13f42578c130b22000c5248a3514d62a945038a5b152e2a3c385817706060a2c33f855f1d6e1e7c3d387c505d20abc4318a848157000c52480b91549003e27e853311c612ec007409f8142027401c84790d7e13fa01cc1af0072000c5528a49154619e4050809d108a296c44a8a6a8073019c055885300062a3c5248aa306122a14050809d02f615942558493007211f445f89890c6218ac54b88590cf63a9c6c6877504da12e405b871c8073000c0bd8381037a0a240d28a0714922a8c458854f0456028404e86710aca157c1c7830906be244c0aa87e30fca38243e2819b055e0ab406880d501a603b401c800b059604ec1138991013d02ae0018a6b14922a8c184835f034a281c51a8003071a02ca050c1ad000606bc5358147000602ac0d780a1034a281c535838f01e207f452d81330aba040c08b8843150a04640ce80d106622aec0bd83a50ea239aa081c103035e0452081c0ab162203c60d280ab035e03c408a80a102420442078c0ab035e02840338121000606bc38881a501e2287c1b0810281e302ac0d780db01e102ae0d780aa816b1c2c3dd40ab800629240d6813900ce02ac0018a5b06d6069405a8a06827304e403381c300060c940a3800301420e740bd838104561dec4218e95152e05a42838a790dc207cc46041c380ce02ac00180a1034a2a1450388310aba217c730814700060b7454740b58aba02d209cc00300ce02ac55186790272000c388875515460c2433c8285143e1b043bd8fb28273000c3888755150a188454784ab0926310a055c00302722a9405580a0827306940018aa514d604e40d1c003028f0a1450f4139800629ac1af8a070aba04e405a8a5a82730284115817b070a06f41d28299027209f43478296827305ec1c281bd05321cdc21b860f099d0466026879e822b000c552411180ce000c1b28103940e2a8c52d855d060e0ada078c003154a146454b40db8006142455140b99f562a5a040c3f7010102ce3e18a8e814302840d780a5800628d2050c283035a000c0d78a6a80cf000c535405381e2019a026c8611061003e485800f061900a61c080bd1c71000e026800300a60e944bc806703aa00a4115837b0ad60284052817d0ad220a405940a583aa000c0268053074a25e42b588a903650286026800300a60e94115837b014a000c026805304560dec1d281cf1c5e0284279840308fe20a2059c0b30662070c4b581a302be1622059c75512fe033c40b8500814b05f441480a186f6073c21b87db09e502361bd81cf086e2304279406786f60c5c10e81e90522334c3b1872880cb355c4fd4003800602840338065011a013405c80b3014a0d9410a85550206187c365856f105a21845a086710ad201944ee81dd086e300461081d3030a133c25e81a30eca01043c240b3811a0462052c0a504290236001808d00ca06944fb408d809a08ac10a808d00ce019405280b9149a0d9462a80b2814b019c2aa806501420d9425340a1811a0194526408d8006013404682fd00ca0772046c067009a000c046806500060a9406d809d0aaa290452589dd083620d43b681a714760c840dc408d80ca06944fb804d01b602742aa80651482106c4158e091cc2036c04e855500ca19145218a4105ba28ea033c1d500ca28f2026c04d00ca24d2026c065009a07544fd81d502290196046813900ca02842d18067053e000c0f5835f042a15542b581110a0a0eec0a380a50746040c2b7861f105a087c3ac838b1dda1bf42d08a52828f22b467d822c822301942d18003042a1554438856f106a1db447640a180ce0d7c00182150aaa01942b582170a0a0eec13783a302060a0c2b7861f145a20b410f80a10a8a1d6443080c30b0e30843638147064a0bec31384d304060442137c2831461085e14f8065000607ac439406780ca085c2d1806713ce277c1e38e04842f019c0a4c28313b504e60ea8003011a019c032829f03d609bc15082170566000c10a85550ad60a742a28149020604e42b7429d800608542aa829c8567) (ReplayFast.packedGroup 6 0x92005c01300ce00e40058285001e051a050c0a10139027e2a283710eb221842c3818d0fe614dc40940258156009404f40b3896203aa056c75708b1027e04f818e815706c400940a589663c6a012ce4b004a08e470d4033845a215a012c117035e0e9408b8025067a2852012c9e3014a00cc3f28a7d142a08ac0128a3f1c5e073c05389110f31009608b83c3004900ce4f18a7d014a218479e86710fe6187c4498a1513fa29cc0198e090fc624cc3be83010b8228fa019c55f071e00cc37140a9862a076a052c1ab022d027e0d88a60812714ac799405f80be1e02012ca510e22392c0f7866f1172040c32483cd0642373c0ff80251182021c0e98f0104a502361f481ed07cd018e1d28fac802b38542e988471d3a10e41f44013835a002e009839b002600541b9800b0269005609d808d0016004c00a80630676051c08c81c302f620340ce84b301260e6c2b2873d02f6046408a8679101a06741828ec30a3e03fc0b081bc8127151c2cd4063802a002c75c4015813a002c00a819b011a04ec031817b013e070c06d8645033a1e7c75f875910c2024c08a409f8026002c2c14063813a004c00580150336023408c813b0d76070c03181151c62217c704831d073604e475b80a517ca0d2c7dc86490531018e0468119002a066c35d81c30026002c1bc8be48017002c009c0150365002e00a819b011a04ec00581c3013e0294031817b0156004a031c09f014a002c0e1829106261d8c1b981e9042e2c34031863b03f1004e08c819b0e8e0454718885f063a3824009409f802a066c04681190276027c0bd8747022a38c411f885e813f002c0e1829106260dcc00a819b02761d1c08a83f30f3e07ea005c00b0e8e0452005c13b011a002c08c81750e160dc404f817b0cf238c442f886510d2307c3e3876b0442088c7db848f028e07140538f7a813f00540cd800b053a04ec005848f014e0acc193829681272dac07f848f014e0dc44128e330fe6051c338861f1e39002e09d808d002a066c3a38115014a0464199800b0b02253c3118679028e024c0bd400b8e8e04541b8870b014a0e4c08c8175013e002c0bd828b060a19e4718885f10ca21a43eb87c70ed60ab424781c5014e08f4452814680170ccc08a80a50726046414f818b028e2094311885f15ca382405480ad00160664055c55f0271002e07f81d1025604b40988bf70016045c3c585150215027e388870b02320dd41b9814702f607dc14583050cf2219443587df0f8e08ea00ac287028e0054059809f17e206e4093409f814a06a404f40158352019c0d181a900ce023408c81c30276069c3f28759016602ac00a819f018e037404e891f033a04646ba80910a2a045a06ec50f10a2045a063c1b500cd00561bd81a900ce023408c81c30276069c3f187c9074e0e2c059801502fa25740b9809d025605140af813f0d6a0b7c144835b058207642d540ab835202aa059c32d03520c84055c1c3011a046409d817b101a06744968067034605ec0e1806702320e2c2da81a70fc61f2404e8827025605cc35a859503c20454406819d074e02ac72280388157151c2d68067007215a40be80dd01be031c307823705361dd2046c26b03520544152826b011a04ea04fc28300cd02360e1806707160d8c0f58115011a0abc0cb828d075e1e4c338861f0fca029c3ac886116d603fc61982330155023608a8067060202cc14180e1014a029c046809f15c907ae0fa81ea82a30adc033826b054a0c9401c88b903de200c0a842b7835209aa152c14704d60a1e0d4828500cd09ae13581bd03360a1c0a98138850f09ac0de819b0276029414383370e96222409c871b028d0a1e0338287101e0a940e18139050a157c16e8146854b019c14387e50f3e0d8c1c78645013a22ac08a8139125e0f0c2af828f00410a1e3ac8861094a20c40a382a5022909ae135874b0365023604681cf050d09ae0d981c1013a0e6c19b819b02760adc17e8889022a051c5f5832b0c460d2c0bd82c3033a19f413c81c3078a09d435981e104d50b0e5e38e3f0a4d0ade052828108c2051a159c281028d0abe0338711013e0a32150c57b0fc220c20c1c1c5030638b41e1429d8f2208fe70481fb9d6e04e2051c0a306b505061d2885a824f06a414e809d0276045406e85a3002a25fc08c86b30da214240ce81410eca07ec0bd8317024e1dd411f41fb8a12067433c8e3110ca143c3b381170dda20cc0fd429d8b46211211bc383045634f402f8e350e3a08da14cc1ef1b9e0d241a583e503ba2bc40b1860903fd09a60e7825104d201242d5429781c2212c08a4295808a3d8a149c3150a450a3e4188867100e18842498f5d086a21a43b581751c06131c772428786f60a5434582c284ff18cc1eb8f1e84fb09f420c84170802320213ec731083a101c6dd426d87421b4a12ac4eb09da3472117c347160d08b613d87e4844f158c1a8822b045e1ac440f421f8a8620da10ec32f0e0d033e3a480ce843306ac4f941f7822a20940fb421783d2334a0fbc1ad027506962e386a682af164c0ab41218dd6069201bc03700c60d641a680010c3e0fe204fc1150c4206f201cc2830149005608c8067002a0c1c0e14015813e0a440fb8015024200e20fbc06705220c0409d828703660e7c1478b0103ee029413f814706f6073c2628acb19a619c42e180ff129e)) (q (ReplayFast.packedGroup 6 0x2ac064809d144204544ec81891436002c75c8a11101a283c1bf87d90bc906260a3800a821300fc1e740c9819202ac50940c99442002c1d480c9141e06245118cfd031a27cc2ae838f021228440d7831713b214240108a1b1e7a047c33885f51642140c25a81d703ba17920c4c0c9141e28840c48a1105ce142450d418d8356002a0c4c0c9141e04244f983a702750426510800b037606bc4ec40c99442002c18481af0192284435a828b176e0862064c9d914420c241b4800b035627cc2ae838f0b6a288c2a185630e8a00742bf8641091a244c0aa87e31cc2067408c8a17143210d427684868067279c0988a9110fa0c1c0198a8a817300fc76540b18bda091a056c5690a790216105827480d315043fc40438316353201fc0ad007e172430480430416087a021c18d015a00fc2e280431b16171c6f285cb031217246d2803d1e821ea40738d6f1b7a01a42458f55016101ae36f8084808716c42e385c50b9202b40c6803f0b96062412080430f521ed4073860900d6194405c8da7031636fa05cc91d0e56096c05c8d65031635a205cc48b1b86360c6e086df05ae17a440c40438086072479c8d7c80d7172c056803f031206342e485c50b8e01ac6f48dad1ae6371402187a90ca2039c10e8dea8163096c48e8de280d702b401f85c90c12082c0fb8dac808700f402180c91e8209046f2403f8b8a172c30380b100d60c2c0c6822316e2239410581090b8e194405c803f123902e67228d951bfa1ba40f7406b8446002c058820b0362171c30484a9088204242e585c90b62179412d803f03d601ac6d08dd71a9a1324116406b8316122c6db8d3f057232aa01fc0b1007e002c10583a5017201ac0d140b9801609cc0d780b8821318242e285c7038e37340c58108838f18242e285c9031a071c6c2818b1afd071e30485c50162082c256857d038e35dc12d8263123a37d20e3c5c50b92172c058820b1aee36d46e88d5d038e122a058c0b1001508b672c8f3a816318242e4857d004900be01780b083d7359c0c58d6c810b021416b85e90cc215da0e3c03d038d00960f58199004a3682114c22918f6062c6424229833200946ce422189920f4a0c6c18d0442088e2be800a831b063410985c918fa36843048198831b182401282130b9617142e385b1044631a46428c83007a0632111c6090315088605682130b92182410f418d845213243d887f507a60634005421f843e31dc0cc8d98843f00940c58c7e843b122c12d891c83df29b41418a36831b11041048213015a172c2e286090952062410e823911ca010c3d480e7031a247447a838103de22640d1c1ab1e0106360c68c7f18de1f54646418d831a068c02d8d68843b110425485c50b8e087410b844103bd08766de818d1915085e3a28cbc815b18240d680dd14fe1824056848d0b92171423781ad014e002c0d789e70cb22b92056c609035a171c056800b048a2a4a056c00b0c1206b406e848d0c0e29940568a890a8619cc09cc285142d02b62e485c50b8e23840ad8b9f08de14ec21d8a93152238d409c897b015a290c545867b038904fe351813e83ff1d1475c41a3831a068c6df40a3814614f20fecddb032e36f20fdc36306c227620fcc93910ad07d601c857d03c307840cc81f483ef323c0c68dc483eb321c0bd8dca83df0d1c7b441ed8a8a14b204fc09f0f3d049609284ef09d6343a0f5cc7d0316321a0f4c1e919ba063c66d41e982e6065c66c41e19922065c64341db995206cc65741d58b56094205cc23104560312023c749017100a602384850052314a0e9c093010507060e0826504c2341a0e0ccbf04c63302093c1c1024d06863a281a083a3172476541c38ac6002a096c6630e0102fe382800b017e06bc4f040d781ae299205fc00b0e8a3ae452781c30a86130436e80bf03a2198c12f812d0d4214720e8c00b0e8a02fc0d08a130172074205fc00b0e8a298c05f82eb017227ec2268a28817f002c3a28eb9149e070c2a184c10dba198c0e9812d0e4e1a841c18a3d017e284a0e9c6630daa002c38f87db0fb2284c0e8c2811451070e00587450a86158c390813f082a1c9451e89e1068e0e0c39e8a130a12027475c825f149e02fc5314045808a070c1f341c5838a063c0c58da8838b367409a8dc0838714fc16641c189da13ac69341bf9bb2062c6dc41bd87ee0f420dcc3f71da906d61fb83f4804b104c01241b3882200920d6c497004906a628a80248347103c012419f883200920cec50f0049066e28380248333101c0124197880a00920c7c401004906361ff802483170fec012417b883a00920b9c417004905862fd802482970e4c0a5411784aa045a088c6fb022105461c78f12828f1d140ea4121883a0482094c5a5025105162e481fc827f087c00540ed8aca03b209dc1bf001504e606d8e8680c3018400541318016163c0e081390bca04c4441886c8263002c2c7858b0e9204c42b286c51a821abc48141398c16002c3a486c50e0e059443b413588160092098c00b0b1e162c3a481c10d8a087407482b10bc904b6393890d0e41049e6ea8d1309fe13bc04e41198946002a08bcd1109de372208ac1af001504362a0800a821714fc00540eb821a282206fc73b0862009206ec49d0049036e2a1800a818f3a0c35b84551715019e1f78024807310bc13e802480271034012400f8796) (ReplayFast.packedGroup 6 0x6347b884f909fe22d425c80731135005e010823f021a08e40068159031a018c07280411ee223540068021018208fc086823902b22e4c1a8834705360144127400d802e008431c8e490872185c02b8021047e043411c800d0156231408a838700da1cbc01b81ca80db018c2f240578156231430b8115070e015c3d983a50bc9005e055823f004204c400a8001031a187c08a878f0252079402b806d002e01cc0ab8e49010a028c0728ea709ee02440b880ff006a0a144f0858114dd028e31c86171c9202ac7d385e4810b015c29b8015047e00840868239026200040c681fb1f2a00e4118829b038a05a40b186e91e020b1c27f81e904061cbc5d180ea80e7005c157406d804200540f2823f021a08e444d806d02b213fa036c001004200540f2878f004e226c055813100ae14dc094818d0c3e04540ab80c505363e54419817101fe01b40728073028101b609b803504ee16040ee4057804208fc019823f116500ce08681811c6d005611f8021021a08e409880010b9a1c6400a8f510c7e3cc4353878f06f612e40db815f029a0b040ec8123004e111406c80a2802b08fc010810d047204c438c85cd0966350436a8f170f1e038c2ab80f7057201b400a4021826208fc010805700660992010c061022a02ac09881ab004203440008a6513c2054c2af871b145200d4115825d074a03545378085118a24bc5278393081103460558021014a04c40008ddf14d90296030849314c900ce38c863d03220292010c061035604c408a825d0c7a00844f789f113ce0a0c15089db0ec2029c1158e2f13b90086098825d03560e3c08a802115222a4c3b08033148613a452a402180c206ac0a984930abe097431e81310002187c11f8021154e28e41d28191014a015c6ef85c501aa0aec7358a5f01a20c1c0fc40a5847e0292010c493086a157c1b1838f02ee08fc2c087f31dca0a3c49480ff081212bc01083c9025e0a7c12f86d902b906ae098818d0156187c08a823f035627ec4eb8a0100c2097421a84930562282c4948581079203fc12f8a0300ae0aca0d5c18d015627ec15b8131031a187c08a8a0913ae097450584c30b02280c08381ab13ee13a44fc42b7856e04c4162c2b90106058c01c42b9847e054427c42b78262063405584b30baa09744fd8a031412282c0d589f8856728245058581058606ac07f89f70b7a27e2158c25d0c790abe460812301da039202bc8e900ae036c11c415d91be04e445b838b02b9097e259829c80df05bc01c400182de00e40b2823f00de043411c80ab0c3e04542e28321065a000404184ff04be1cbc0ac88590c2e017a104c1410bc906de11f8e1680df0ce412e806e82d7054427f40a582160292037c16f00721ee40b5818d022a171406a863706420cb410485a50c36050412d806101ca01bc0db8493063506de51889db144a06dc51c42ad8196026c3cc4231855a063c11842ad9afa062c6c141f783ee05cc0cb8dbe83ef371c0c78ddc801707dc00542a585fe002a019c033001501a6034800a842f085c00541d383a6002a041c083001500a6014800a808b0114005429d993e002a0d0c1a10015011e023800a8537397400542998bea002a14bcf7500150a56475800a8127024c005408d811a002a146c8f30015033e067800a84ff09fc0054227844e002a145c9770015034e069800a816f02dc00542879f96002a140c33d001509f628d800a84f724640054273910a002a011c023001509be3ec800a84d7249c005401b8036002a132c66b0015098e1e6800a84c3206c005425d85a6002a12dcf230015095612e800a848f16bc00542459e42002a11fc561001508f63a2800a84771d2400542398afe002a11bc579001508ce2b9800a846304d46bd406380c6002a116c3a5021103a600585410bda03a46ff864a843b03740304013885a004a0fac1f5001508663f5800a83ff342c2768d8683f700fc306413d827a11420fbc4bb010507ae142803483bb05244f041d79bae065c6f841c99bae062c6db41c7852a38f20d7c19f031e04d463a41a3835a15b20a8c03f1c85005606f8015028f051c61c817b16cd051e0cf817316d104ee1378a668273295c51d82c314bd018603080ab14c50186030813914820e8409d8a89022a279414280a9142d018608a89e5027229040c689ff14a60184543830705da02740a38a8902760e944574147822a27941b1818d13fe248c3f2838f0016351c13d8a8080c304544f28139148206344ff800b00c204c4544809d050a15740998a1705060bb40a88a2d060203fc55d80b68273002c09c81af13c904e60c689ff0156298c1c781a3001616d4544813915021424406809d03fe294a09cc00b034606344ff80ab14c60e3c2da8a89028e027435d8a530b5e04e20d1ca87031a27fc00583cd026206bc529809d13ca1ab40d141b19a2a13bc6ec41a38362298a064cda10366372c0128213007e361c72186e5037d02c6084803f074a390c0588738806b002c51080c9013a02ac5098035035e27640fd81a314361d145118d33180e21ac507876d09d2069c50841a39442032404e80ab1426002c0d789d903f6002c0a387351446284413d887a806b002c064809d038e286c51080ab1426068c5118cfd035e276413d87e51d7200d450841c7944202ac50981a31446032404e8eb9142206ae1c5887c8347))) (q (q (ReplayFast.packedGroup 6 0x12004c3950f850016002800b0052082c00280290006027400e81510de20724108816f0011007600281bf09d606c2002c029000a05a40498045021a070c11c4005805208dc001809d046605bc0b484a908aa00ac12a8203098200740ce84ed03fe30d46788d6d019200146eb402b8052000c2548455046e0274119816f02d20074015820b09da002461a80c91bad00ae2768c351a9a33c4064847703ad002600e819b033a13b40ff8d6d00123532014c04303c200a4012801d09da02740b584ff111e1be40e34029803a00a4012804f00a233c46a6802d013a06c40158150805b00740b584ff00571bc423b8dd680530094014816b02a206c404e40299c7a120436e8c87195a223c015809d03621bc403e8dd7003a016403d802f0ee21ddc6a680e70fa608146b682d503ce0a0c187401d9a2a01cc68d801d023200a40cc8c66805300b468f80731a36007408c800302d205bc014809d1a160544033818b0de208440458d0d1a520b1c682816d09020a9c691825304822bb2016c0731a36007408c8030803b016c672802d18ce007468f80731a36028c2108d0d03e605bc685405b805a05a4633402d803a347c68a805b19ca00b402e8d290b66175a02ec01d1a3e01cc68d807900b600a4009805d1a0a0954036888f02e208cc6728bdb0de63a7479483211a121b6c5d080970be630b40e0405d803a347c03c805b00521acc0b8830119ca00b468a805d0bbe028c5ee8bd90b6e033404086e70ee20a8c6948ed31a1206d42738f2880b7007468f80791a2a004c0478d290dce016c0668d0480b7007468f80790026023c6948d150ef2007468f80731a3601e40098255098234545ed883d1082039c73e81211a160804684823300b6120c26b8d250e1e330a051c01d1a3e00c60cb8d14803b01cc68d801d084a12a2014c0d31a29007663380731a3612a420f8d0d0062345402e80291a4a178c301860b0146020469487711da616e40da8d2b09ce198c36d81c30039034e69584ff09d60272051c0731a36345402e841f0b1a3432014cc6700e6346c20f8d0d0062345402e858d010234a43b9877110223a0476985b91a56028c69185bb1e7603bc0dc81bd1a0a339422584c1057e3274014820680e701cc069818f1a29034e0e1829481a31154064c6650ba614f474e8094818f03240cb80c681932da40cc8c2a818f05ec5b240a38c26028a062c00f0446002a03fc10d099e230403f403b885200ea051c5cd02590086051811d047e008205eca4f026627ea057c6f502a1028e11f825f07c200860108d408137088c01240918216161a046c18d13f502160b48298810704342384073891a097403080ab0926029454986211892217c434886b1c121dac3b6808314aa01cc5488131031a02743228a008107029408a80bd0506040c517407392d20292036c4b50cc60a6202fc1fd03ee19346dd84ed1a2d015e2f685c5006e197a021c043033e06646e24043990e063c647403d8b26181c0fd4023830a008a01dc1af043d00de0e180b70459008611f889b09ee00ca00bc23f1631003e00781730041003e007818f026a366a007c0371b45002e00b818b0366372a001c16302d2024400784410016015c11184ff00be1b74001821104161bc403e81c9007616fc02187ef007a07343d887f50441000e00b818b19e2000c6e5405f82d6005c0c58cf11b960324001400b810e022c048800b001e08fc3a980c70886088c086816302de05a444781451c2a1c8438482c711be075a005c0870ea6003c08680910baa022c0b1816f02d20454055823f001a08e444784ff0106002c35b8e1511fa009c163809b01760974397805e80af00340078163047e056c27d403b8dba01f46778d0d1ace1334002c2a90009005e6d081971b5d003e00780910951003e01d81690122022c0468061043a00340b4825f012217540b781150156003c6be8ced1b4a015c54c89ef020e292c00b86571b45015e0d48a57060e299a01dc1690122022c046825f02de08740308057001e00ec6be40578122003422080dd0c42113c0078da4807708fc06980ab0122110422785d5010e022c0068a6f14be0c0c526878f043a36945378303149a11040ef81cf06f60752007c1150122003c4f48441089e003401d80cb1436064c057821103b500ee04885d514ae0454006805704a600ec5ff4057841a08440e78a4500ae0c0c0558a6680af06cc6c4403b813604544f4800d055a094452283750706299c3fd8a9a806f062c6dd4021832e06cc6cc4017802e00842c985c9174a05bc21481fa8043005c3c78015001a08fc12e802109fe13e40b28163029a12e435382c7006e07ec07681cf0bc900de102823f09f212e42148f9f1d1a23f405d86030411008612e878f02a20cb45fb8091029a10a411f84f7040e0b1c7cf80331d19005e00a811b001a045411f816902be020c0e984ff0a5614dc29c85ef0e5605ac21485c900761efc1f6810f0caa3b1c47e4015802a0994259800d04b60a742e9801707ba0984447803b1135005e25982c4802b057c447400d847e04c40108015001a12cc5c78f2f04b60ae40b38169028d003612e8001801a00542e880010b8a173c06f8169058e04c421388df03890036010823f021a08e4098800d02b2005c01b80c11ee213fc14d816307b2074401c4037804208fc086823902b2) (ReplayFast.packedGroup 6 0x1792001c1510c0e02dc2f24001800a0004086800304d604c411d822700160054303800d016e003c2f68787099e10e401281c30d6e398c04a8ee704ad00560e1810d018a00b406380d08017000c000823b0015003e0f18022801b181c31680570045000e0e18005000206840078003016204240fd8111007e0d3c1a383510b3e131446f800d038a08a410888a3061500360e183530d6e398c117816708ba003404a4003800207d408a81c3021a00040028017031a0b3c44586b7001e00840d0801502c608e40018169013a0b1c46f808d024e1cac0fb864f00bd005e00080c4801f0014000800f002201bc007c1c3021205bc107834706a2093c1858e6308c600ea002c1c30002003c00b8109068e0d440028213041e093c185846308d200ea002c1150386005c0d0800f000207ec01083a9000a02e43c48109069e00643368d41013a10dc426855d0162088c07280410be222f4126801d053212dc0138055010e05c409581550ada068c0338dc31ad201ac6e0401d82be17740b480768033073c08f88c8802f070c0078001000a0434135823b067209ec02382eb0e7a1c0c02b85ed01ca0d4c34480410872233474e804f096e030401380870135003e002800f047603ca007c001000a09840fa809d0022058c0928117035a058454840058342005c0008005001e031417284d1038600cc0fa81630226021c41d401780020014007810d002209aa007c6f102a100163598001001e02bc0a8803d04c604c40c280b7013a078c320802101860004002812b002e063442640178042157430887a30f421da440a80810115003e00780158002004600e81f4801f070c000810d04d608e40a8872b03c6003c1f083df04da056401c8011002a12dc0c68437010e0ad200ac085007100460a8803902d200c2000c1c3023209f414a800107aa004400a80170e5e109c5ae87ff0db612d4028401780020f5408c801700a207b425b8062802f070c00b8ea70002068408a8021050621cc03e89da802f046400083d50056109c0748775096a2e6c0b48218802b070c1ea829504fa04640d080150e56005c00c801f0057171c213401f8d52047c149401984b21e1a00bc3d502320a94668863302f100560e183a107aa04640f18741104209b436b84271182171c1524011800209f408c80148003070c14a810d0002005c45a88cf02b20f5c0e180170002004408688b5119e1b3c0f18119000624dc06f40178002004404e818d1d2e3ea404440118386000400c801102fe007c14a827d02320684086872b0e66012c0348017013a01e4092807101ea03ec32d802b034a045a015c02b06f60b243db4071838600040868119052a1cac03481a104fa1ccc025817f00e101e60e1817f0232043403c4017838622d40a1801680f303e4038cfed08ce24dc00740698386068413e8001052a1cac399804b023209fc353807f16ba109c01c806911fa13e404e807111be058c093407182c603f2034c1c302fe0684086845702ce22d407a80f901f6027409382491df6237a025c787097a25e431f40018042068413e811900d2012c0c6807108de09fc768861f02f21e1c3a881150002023404e407180d20464031c0bb106600ea025c1c300e200cc03481191066037c0258027007e018a038c069023214dc0ad829b0c66030405d807880d3070c14a83d707b201a404180711d4e1e2403182b48107070c03483d907ae00cc03cc063004d01a60e1806905560f5c03c8775022a01a4316861f07b200840d0827d0a7212e43a8809d01061d94046407983860a54395806908ae18b40868787010639fc07284ff097e01e2038c1591f7901a61ec83d7023201c403180270246026403440638126018c048409383860a543978159013a022411581f104e9022613e8089004101c60e183d907ae0a5408c872b00e216942ce86cb00fe02ec013809184fa0084577809d01130ea409d850903dd01c6041818d00e1020e0e182950e660f6408c8041024620cc0e1803916ba192c11582bc80e30464072827100e23c0473d808280e3070c14a872b04fa06840448aef00e20274495863f005502360468a9b0a122a9a046c8df117a1c4c435876d011e0234487408f93ae27bc48989dc811b0b0c2848a4a800b070c14a800481170a0c51740218042175404e80210156098c536819d0116046412e8a6f011a04544f0408d80fa0672045c09d004202ac131821b14d90086055808d149e022c08c808f026229b401081a914cd0086010888e811f29942af809d0142019c4f0819b14ce023c5378357027e29b435d8a3c811f0e4c09986110f4220543cf886101223cf4257867109ea06743598a6d0476240a045ca4f0726043412e826b022a29bc53689e10116027428481330c22027c533408b822a278412e8a6f021a09ac5368a4f0726000c00a8a670ace3484532855f065a1022040c1ad00ce090c27a404582ea011203ec1190985012e08c804a801f109c00740238476008a03dc10b0bd501e60be80ac80e7036c417406d81b616b202ec699050d016e06d87ce80b308f417740518216136a027c10d08e50116082810080870dec134403180da1b6a014c4a90c1600c443c80b70d261c24014816f002500c605585e4805f05a4270402d86721c22015c8df024d00a611d80db0ffa085c14b85e104890076111800b82c6)) (q (ReplayFast.packedGroup 5 0x20c4435876d0006001400583c313ed002e001800900020184505883110d21dac3108a090ede2b9414189f506f6029c078828680130004030800300121f8c3f28e0910c220c45538263026208d2004c001050a000c42b8009154e288c439810314be0c0c5268e53014e2dec3c88e0902621762004c8570602000400180610c4220c4572885f014e382400483030c8a02740988e0701c2292a004c00100c2188457280a70506215c1808285000600241318a27142208ec14380e104f204e2004c0011c0e29740818a36800b27e41318a088007063400186dd022a0004030800b13ae002400a82850009002636e81150016275c000806113ba023c1af83090fca21842fe89f10012276c1d2828103d5002608a800913cd002e00186dd050a00d40058383048e0a0411e826f06a20a5c338800d0506093c51381831449003636e8285006a002c1408351000638ba005c6dd050a00d4001800b14160034007809d09d2297c0d387e50eb21f04701400f8dba0a1401a81bb14be053c439400d801621cc0058a4d1416244c3f28759178e2a6c70180ff0dba0a1401a8a4d06121b74000810314be0644176809d04b6097c03d82e51ee1002e36e800100c20a1401a8003106221ac3b689690506002c006800f0ec2040c51d400f8002040c4fc400d850627d43b08a24801702a47298a26800b394c01a40038002045406580a700c2003c006800b00060d8c3c98b7b060e1e6c43585fd000a00440c68053109900460c689f880070454001400d80020454065800f06f600440068291062e012478388b902910036008838f00020454065800f06f6029c03089df060e0034137801593b6054c4f34011871e000408a80cb001e10cc44c80a700c21e4c5bd8301060e1e5c40380110086187c3bf8a548023000408a80cb03220c041bd843311320a4402485ab1211003e00081150196029c007838f00221e4c1418307061228ec512824702050046007838f0002045406580a713ba0c240068011048e277a008c1c30dba0454053800f071e2774184800d01b6065404787e5100a1f8c704800101960184322809d047a0974139805b05f2123430f813c801f029c08a800b001e1e4c001400f861206344fb400d917a000403083af0f261f9402689f08017000406580a700c20e2414080050c422b940014005831a282a001c18d13ad00060108001000609f40f5400380420ea40008003000a070c08682390042000411d81ea800b002c1ef8011004200041d480048017000401083a90016000c0a282cf03d608ec01640038386000c062400b80420ea400081f50386000e00185e5074a011c0844005806e) (q (ReplayFast.packedGroup 4 0x345148131013a098c0008061000a27ec05e80d6800b003c00180ab04c6293c0068a2907222784537837100020184310870b000a04c411d80cf00ea070c17585f30c820e9c0be809d0006299c2588a29000201840ba80a514ca1ef432f8007086a156c17480b30c320a243ef8267110208dc6b7400f838602ac001800d145229bc4f080050262027411d826300020a340078a3d002205f41d380cf05d617cc11384a90cbe182c3d5852e802302ac001800100c211344fd400f8006293c1c883710e160004030818d13f602f4032855d02963c4c3cf87a1044a21843e680450f4900360e1800100c202ac0018a6f0c4227840028131013a08ec00d80b714ca181c00680a701e20dec51e800f14ce0a3402e84a907b600bc009400f8e1605d4391824a801b04c404e80ab000629942ad800100c210d405283710c421c2c0ba877f1f16202c25784b10f36299c0c3805d01fe0a62002c0ab0006284c00289e10013000c00080610e362992002c1310141000e0028115000606340048a90800b0014005c00104ba12a411e8029047a01cc361867480130014001800900160e0c137400b800201845048153146d0026000806113de1c6c01a4005831a0454000800300c200144f889d713de20c442f8e0904c604c42ec89de800b000403080091416) (ReplayFast.packedGroup 3 0x55800500062994005809d0ab600040308a6d001229bc3858435014a02844f0817506e224bc49480b510be0f2453387dd095e001c14e400b800201840018a6d001229bc3858a65086a029408a89e1125e24a442f8215079205d40008061086a000c07f825f14ce131c3ee818d0abe27ea004c003017e299c0048189013900260058003047a29944f0800d00da0024509400d800627844fd8003017e299c09f8a3d0002018438d86bb1426091c527400b800602fc533813f147a016414589fb07421aec527400781fe0852002c13100160284055800313c200040308a6f0c42003c5338005058628f2002c0ab0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31009 : (runProg 6 (evenMask 217) (s31009,get4 s31009 0) p31009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h99 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1823 44),Z6430,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u84 Z2663 84)⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z3994 u8 8) u72 72),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4869 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1994,(R Z6850 u99 99),Z1994,Z1994⟩,Z2969⟩,⟨⟨Z465,Z4216,Z465,Z465⟩,⟨Z1413,(R Z5456 u103 103),Z1413,Z1413⟩,⟨(R (R Z2240 u99 99) u108 108),Z7314,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4560 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z6050,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z7696 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z4810 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1857,Z6554,Z1857,Z1857⟩,(R u56 Z2748 56)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R (R Z4892 u8 8) u72 72),Z1311,Z1311⟩,⟨(R u56 Z2047 56),Z6951,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2990⟩,⟨⟨Z502,Z4332,Z502,Z502⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5560 u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7390,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u80 Z758 80),Z4612,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6118,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2513 113),(R (R Z7740 u64 64) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3797,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R (R Z4829 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1924,Z6658,Z1924,Z1924⟩,Z2787⟩,⟨⟨Z292,(R (R Z4043 u8 8) u72 72),Z292,Z292⟩,⟨Z1354,(R Z5157 u103 103),Z1354,Z1354⟩,⟨Z2136,Z7064,Z2136,Z2136⟩,Z3029⟩,⟨⟨(R u76 Z541 76),(R Z4390 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1476 29),(R Z5753 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2357 109),(R Z7531 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4667,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6198 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7773 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1154 24),(R (R Z4849 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1964,(R Z6730 u64 64),Z1964,Z1964⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4160 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1386,(R Z5286 u103 103),Z1386,Z1386⟩,⟨(R Z2186 u108 108),Z7148,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u76 Z594 76),Z4476,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1502 29),Z5986,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z7587 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3324⟩,⟨⟨Z936,(R (R Z4757 u8 8) u72 72),Z936,Z936⟩,⟨Z1756,Z6358,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z7807 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1024 84),(R (R Z4781 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1828,(R Z6446 u64 64),Z1828,Z1828⟩,(R u84 Z2670 84)⟩,⟨⟨(R u76 Z176 76),(R (R Z4002 u8 8) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1254,(R (R Z4874 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1999,Z6857,Z1999,Z1999⟩,Z2975⟩,⟨⟨(R Z481 u12 12),(R Z4224 u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1426,(R Z5473 u103 103),Z1426,Z1426⟩,⟨(R u44 Z2245 44),(R Z7331 u64 64),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3104 u108 108)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4566,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1553,Z6070,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z7706,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1065,(R (R Z4815 u8 8) u72 72),Z1065,Z1065⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6570 u99 99),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,Z2768⟩,⟨⟨Z255,(R (R Z4025 u8 8) u72 72),Z255,Z255⟩,⟨Z1323,Z5058,Z1323,Z1323⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6993,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z2994⟩,⟨⟨Z510,(R Z4340 u103 103),Z510,Z510⟩,⟨(R u76 Z1451 76),Z5666,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2313 109),(R Z7396 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4627 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z7745,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R (R Z4833 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1940,Z6674,Z1940,Z1940⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z296 u72 72),Z4130,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1358,Z5190,Z1358,Z1358⟩,⟨(R u44 Z2150 44),Z7085,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3033⟩,⟨⟨(R u76 Z545 76),Z4415,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1485 93),Z5771,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z7536 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z905 u20 20),Z4684,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z7785 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1165,(R (R Z4853 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1969,(R Z6797 u99 99),Z1969,Z1969⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z352 u103 103),Z4168,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,Z5425,Z1395,Z1395⟩,⟨(R u44 Z2191 44),Z7207,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4508,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1506 29),Z6006,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7597 u99 99),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3335⟩,⟨⟨(R Z958 u20 20),(R (R Z4761 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,Z6371,Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R Z7811 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1832 44),Z6514,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4008 u8 8) u72 72),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1281 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,(R Z6873 u64 64),Z2032,Z2032⟩,Z2982⟩,⟨⟨(R u76 Z489 76),Z4232,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5482 u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u44 Z2253 44),(R Z7364 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3158⟩,⟨⟨(R u80 Z712 80),Z4584,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),Z6090,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z7725,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),(R Z6590 u99 99),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2778⟩,⟨⟨(R Z269 u8 8),(R (R Z4029 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1332,Z5096,Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z7011,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2998⟩,⟨⟨Z529,Z4352,Z529,Z529⟩,⟨(R u76 Z1455 76),(R Z5709 u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2318 109),(R Z7500 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4640 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1642 80),Z6158,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2522,Z7760,Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3850,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R Z4839 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1948 u46 46),Z6683,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,⟨Z1365,Z5215,Z1365,Z1365⟩,⟨Z2170,Z7091,Z2170,Z2170⟩,(R u127 Z3038 127)⟩,⟨⟨Z550,Z4435,Z550,Z550⟩,⟨(R u93 Z1490 93),Z5935,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2381,Z7541,Z2381,Z2381⟩,Z3306⟩,⟨⟨(R u84 Z921 84),Z4704,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1736,(R Z6258 u99 99),Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R Z7790 u64 64) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3979 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z4859 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1974,(R Z6817 u64 64),Z1974,Z1974⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z4183,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5440,Z1403,Z1403⟩,⟨Z2204,(R (R Z7264 u64 64) u99 99),Z2204,Z2204⟩,Z3080⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4531,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1510 29),Z6022,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,Z7608,Z2469,Z2469⟩,Z3351⟩,⟨⟨(R u84 Z968 84),(R (R Z4766 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1787,Z6390,Z1787,Z1787⟩,⟨(R u113 Z2605 113),(R Z7841 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4805 u8 8) u72 72) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u44 Z1836 44),(R Z6534 u99 99),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4012 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z4886 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2038 56),(R Z6882 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2986⟩,⟨⟨(R u76 Z498 76),Z4248,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1443,(R Z5524 u103 103),Z1443,Z1443⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7375,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3195⟩,⟨⟨(R Z747 u16 16),Z4599,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),Z6106,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R Z7733 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z4824 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z6606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2782 u120 120)⟩,⟨⟨Z282,(R (R Z4038 u8 8) u72 72),Z282,Z282⟩,⟨Z1343,Z5146,Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R Z7035 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3021 u63 63)⟩,⟨⟨(R Z535 u12 12),Z4364,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5726 u103 103),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2324 109),(R Z7521 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4652,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1654 u88 88),Z6178,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),(R Z7768 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R (R Z4843 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R Z6698 u64 64),Z1957,Z1957⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R Z321 u8 8),Z4151,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,Z5244,Z1380,Z1380⟩,⟨Z2182,(R Z7137 u99 99),Z2182,Z2182⟩,(R u127 Z3044 127)⟩,⟨⟨Z557,Z4452,Z557,Z557⟩,⟨(R u93 Z1496 93),Z5962,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z7545 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3318⟩,⟨⟨Z926,(R (R Z4753 u8 8) u72 72),Z926,Z926⟩,⟨Z1751,(R Z6289 u64 64),Z1751,Z1751⟩,⟨Z2575,(R (R Z7796 u64 64) u99 99),Z2575,Z2575⟩,Z3591⟩⟩,⟨⟨⟨Z141,(R (R Z3984 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1198 u88 88),(R (R Z4863 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,Z6842,Z1984,Z1984⟩,Z2959⟩,⟨⟨(R u65 Z447 65),Z4199,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5445,Z1409,Z1409⟩,⟨(R (R Z2236 u99 99) u108 108),Z7307,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3087⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4553,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1530 93),Z6030,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),(R Z7631 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3357⟩,⟨⟨(R u84 Z972 84),(R (R Z4772 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1819,Z6410,Z1819,Z1819⟩,⟨Z2628,(R Z7847 u64 64),Z2628,Z2628⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),(R (R Z4777 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,Z6434,Z1825,Z1825⟩,(R u84 Z2664 84)⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z3995 u8 8) u72 72),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4870 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1995,(R Z6851 u99 99),Z1995,Z1995⟩,Z2970⟩,⟨⟨Z466,Z4219,Z466,Z466⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨(R Z2241 u99 99),Z7318,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z3101 u108 108)⟩,⟨⟨Z671,Z4561,Z671,Z671⟩,⟨(R u93 Z1535 93),Z6058,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),(R Z7697 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R (R Z4811 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z6558,Z1860,Z1860⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z239 65),(R (R Z4022 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,(R (R Z4895 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2067,(R Z6958 u64 64),Z2067,Z2067⟩,Z2991⟩,⟨⟨Z503,Z4334,Z503,Z503⟩,⟨(R u84 Z1448 84),Z5608,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2303 45),(R Z7391 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3206 u125 125)⟩,⟨⟨Z776,Z4615,Z776,Z776⟩,⟨(R u93 Z1593 93),Z6126,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z7742,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1931,Z6662,Z1931,Z1931⟩,(R u56 Z2797 56)⟩,⟨⟨Z293,(R (R Z4044 u8 8) u72 72),Z293,Z293⟩,⟨Z1355,(R Z5165 u103 103),Z1355,Z1355⟩,⟨(R u44 Z2138 44),(R Z7067 u64 64),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3030 127)⟩,⟨⟨(R u76 Z542 76),(R Z4391 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1477 29),Z5755,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R Z7533 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6202,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7774 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1155 24),(R (R Z4850 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,(R Z6747 u64 64),Z1966,Z1966⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4163,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1390,(R Z5289 u103 103),Z1390,Z1390⟩,⟨Z2187,Z7165,Z2187,Z2187⟩,Z3061⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4479,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1503 29),Z5990,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7588 u99 99),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3325⟩,⟨⟨Z953,(R (R Z4758 u8 8) u72 72),Z953,Z953⟩,⟨Z1758,Z6362,Z1758,Z1758⟩,⟨(R u49 Z2587 49),Z7808,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3679,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),(R (R Z4782 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1829 44),Z6494,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4003 u8 8) u72 72),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1255 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,Z6858,Z2001,Z2001⟩,Z2976⟩,⟨⟨(R Z483 u12 12),Z4227,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5474,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u44 Z2247 44),(R Z7352 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4568,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1554 29),Z6078,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z7707,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u99 99),(R Z6578 u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2769⟩,⟨⟨Z256,(R (R Z4026 u8 8) u72 72),Z256,Z256⟩,⟨Z1327,Z5071,Z1327,Z1327⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7000 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z2995⟩,⟨⟨Z512,Z4342,Z512,Z512⟩,⟨Z1452,Z5669,Z1452,Z1452⟩,⟨(R u109 Z2314 109),(R Z7397 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4628 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u24 Z1611 24),Z6146,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2518 113),Z7746,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z4835 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1943,Z6678,Z1943,Z1943⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z297 u72 72),Z4131,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨(R u44 Z2151 44),(R Z7086 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3034⟩,⟨⟨(R u76 Z546 76),Z4423,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1486 93),Z5776,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R Z7537 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z906 u20 20),Z4687,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,Z6222,Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z7786 u64 64) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z4854 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1971,Z6798,Z1971,Z1971⟩,(R u113 Z2934 113)⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨Z1396,Z5434,Z1396,Z1396⟩,⟨(R u44 Z2197 44),(R Z7247 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4516,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1507 29),Z6010,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R Z7599 u99 99),Z2435,Z2435⟩,Z3337⟩,⟨⟨(R Z959 u20 20),(R (R Z4762 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,Z6378,Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R Z7814 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),(R (R Z4802 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u44 Z1833 44),Z6518,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2708 113)⟩,⟨⟨Z194,(R (R Z4009 u8 8) u72 72),Z194,Z194⟩,⟨(R u93 Z1286 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2033 56),Z6876,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z2983⟩,⟨⟨Z495,Z4243,Z495,Z495⟩,⟨Z1440,Z5492,Z1440,Z1440⟩,⟨(R u44 Z2254 44),(R Z7367 u99 99),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3180 u64 64)⟩,⟨⟨Z722,(R Z4591 u103 103),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6094,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R Z7726 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z6594 u99 99),Z1871,Z1871⟩,Z2779⟩,⟨⟨(R Z270 u8 8),(R (R Z4030 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1335,Z5136,Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R Z7015 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2999⟩,⟨⟨Z531,Z4358,Z531,Z531⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5712,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2319 109),(R Z7513 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4643 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1644 80),Z6162,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2524 49),Z7761,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨(R Z1144 u88 88),(R (R Z4840 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1950 u46 46),(R Z6686 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z315,Z4139,Z315,Z315⟩,⟨Z1366,Z5216,Z1366,Z1366⟩,⟨Z2171,Z7092,Z2171,Z2171⟩,Z3041⟩,⟨⟨Z551,Z4436,Z551,Z551⟩,⟨(R u93 Z1491 93),Z5939,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z7542,Z2382,Z2382⟩,Z3309⟩,⟨⟨(R u84 Z922 84),Z4723,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1737,Z6270,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R (R Z7793 u64 64) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3980 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z4860 u8 8) u72 72) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1975,(R Z6838 u64 64),Z1975,Z1975⟩,Z2952⟩,⟨⟨(R u65 Z440 65),Z4184,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5441,Z1406,Z1406⟩,⟨Z2209,(R Z7271 u64 64),Z2209,Z2209⟩,Z3082⟩,⟨⟨Z618,Z4543,Z618,Z618⟩,⟨(R u93 Z1527 93),(R Z6025 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2470 80),(R Z7611 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3352⟩,⟨⟨(R u84 Z969 84),(R (R Z4769 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1788,Z6394,Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z7844,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1039 84),(R (R Z4806 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,Z6538,Z1837,Z1837⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4015 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z6887,Z2041,Z2041⟩,Z2987⟩,⟨⟨(R u76 Z499 76),Z4314,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 Z1444 84),Z5526,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z7376 u64 64),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3196⟩,⟨⟨(R Z748 u16 16),Z4600,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6113,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2510 113),(R Z7735 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1096 24),(R (R Z4826 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1906 109),Z6610,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2783 u120 120)⟩,⟨⟨Z283,(R (R Z4039 u8 8) u72 72),Z283,Z283⟩,⟨Z1344,Z5148,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z7039,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3023⟩,⟨⟨(R Z536 u12 12),Z4379,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),(R Z5730 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R Z7522 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7770 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z4844 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1961,Z6702,Z1961,Z1961⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R Z323 u8 8),Z4152,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1381,(R Z5260 u103 103),Z1381,Z1381⟩,⟨(R Z2183 u108 108),(R Z7139 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3049⟩,⟨⟨Z558,Z4463,Z558,Z558⟩,⟨(R (R u93 Z1499 93) u125 125),Z5966,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2393 45),Z7559,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3319⟩,⟨⟨Z927,(R (R Z4754 u8 8) u72 72),Z927,Z927⟩,⟨Z1752,(R Z6290 u64 64),Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z7803,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z3990 u8 8) u72 72),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z4865 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,Z6845,Z1987,Z1987⟩,Z2962⟩,⟨⟨(R u65 Z452 65),Z4207,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z5447,Z1410,Z1410⟩,⟨(R (R Z2237 u99 99) u108 108),Z7309,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3089⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4555,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z6034,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2477 80),(R Z7688 u99 99),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3359⟩,⟨⟨Z979,(R (R Z4773 u8 8) u72 72),Z979,Z979⟩,⟨(R u44 Z1820 44),(R Z6414 u99 99),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2645 56),(R Z7848 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1019 84),(R (R Z4778 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1826 44),Z6438,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2668⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z3996 u8 8) u72 72),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4871 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1996,(R Z6853 u99 99),Z1996,Z1996⟩,Z2972⟩,⟨⟨Z476,Z4220,Z476,Z476⟩,⟨Z1417,Z5458,Z1417,Z1417⟩,⟨(R u44 Z2243 44),(R Z7319 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z688,Z4564,Z688,Z688⟩,⟨(R u93 Z1536 93),Z6062,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),(R Z7700 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1863,Z6562,Z1863,Z1863⟩,(R u56 Z2750 56)⟩,⟨⟨Z244,(R (R Z4023 u8 8) u72 72),Z244,Z244⟩,⟨Z1321,(R (R Z4896 u8 8) u72 72),Z1321,Z1321⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6970 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2992⟩,⟨⟨Z504,Z4336,Z504,Z504⟩,⟨(R u76 Z1449 76),(R Z5655 u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2306 45),(R Z7394 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3207 u125 125)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4623 u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6130,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2515 113),Z7743,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z4831 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1936,Z6666,Z1936,Z1936⟩,Z2803⟩,⟨⟨(R Z294 u72 72),Z4123,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,(R Z5169 u103 103),Z1356,Z1356⟩,⟨(R u44 Z2140 44),Z7082,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3031 127)⟩,⟨⟨(R u76 Z543 76),(R Z4392 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1483 29),(R Z5762 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2360 109),(R Z7534 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u127 Z3293 127)⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6210,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7775 u64 64) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1158 24),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,(R Z6763 u64 64),Z1967,Z1967⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4164,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1393,Z5421,Z1393,Z1393⟩,⟨(R Z2188 u108 108),(R Z7187 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4496,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5994 u99 99),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7589,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3328⟩,⟨⟨Z954,(R (R Z4759 u8 8) u72 72),Z954,Z954⟩,⟨Z1759,(R Z6366 u99 99),Z1759,Z1759⟩,⟨(R u49 Z2588 49),Z7809,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),(R (R Z4799 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1830,(R Z6498 u99 99),Z1830,Z1830⟩,(R Z2675 u120 120)⟩,⟨⟨(R u76 Z182 76),(R (R Z4006 u8 8) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1266 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,Z6859,Z2030,Z2030⟩,Z2978⟩,⟨⟨(R u76 Z486 76),Z4228,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5478,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u44 Z2248 44),(R Z7361 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4580,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z6082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z7709,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6582 u99 99),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,Z2770⟩,⟨⟨Z264,(R (R Z4027 u8 8) u72 72),Z264,Z264⟩,⟨Z1329,Z5088,Z1329,Z1329⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7008 u64 64) u99 99),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2996⟩,⟨⟨Z524,Z4347,Z524,Z524⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5691,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2315 109),(R Z7492 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4632 u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u24 Z1617 24),Z6150,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2519 113),(R Z7747 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z4836 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1945 u46 46),Z6681,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u56 Z2841 56)⟩,⟨⟨Z298,Z4132,Z298,Z298⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨(R u44 Z2152 44),Z7087,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3035⟩,⟨⟨(R u76 Z547 76),Z4427,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1487 93),Z5875,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),(R (R Z7538 u64 64) u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3302⟩,⟨⟨(R Z907 u20 20),Z4688,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1734,(R Z6230 u64 64),Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R Z7788 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R Z4856 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1972,(R Z6805 u64 64),Z1972,Z1972⟩,(R u113 Z2939 113)⟩,⟨⟨(R u1 Z408 1),Z4179,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5435 u103 103),Z1400,Z1400⟩,⟨(R u44 Z2198 44),Z7249,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u76 Z605 76),Z4519,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 Z2440 44),(R (R Z7604 u64 64) u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3339⟩,⟨⟨(R Z960 u20 20),(R (R Z4763 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z6382,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z7816 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4803 u8 8) u72 72),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1834,Z6522,Z1834,Z1834⟩,(R u113 Z2713 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4010 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,(R Z6877 u64 64),Z2035,Z2035⟩,Z2984⟩,⟨⟨(R u76 Z496 76),Z4244,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 Z1441 84),Z5506,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2256 44),(R (R Z7369 u64 64) u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z724,(R Z4592 u103 103),Z724,Z724⟩,⟨(R u29 Z1567 29),(R Z6098 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z7729 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1873 45),(R (R Z6598 u64 64) u99 99),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2780⟩,⟨⟨(R Z273 u8 8),(R (R Z4031 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z7029,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3009⟩,⟨⟨(R Z533 u12 12),Z4359,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u84 Z1457 84),Z5715,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2321 109),Z7514,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1648 80),(R Z6166 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2525 49),(R Z7762 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3855,Z88,Z88⟩,⟨(R Z1145 u88 88),(R (R (R Z4841 u8 8) u72 72) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1951,Z6690,Z1951,Z1951⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨Z318,Z4143,Z318,Z318⟩,⟨Z1368,Z5219,Z1368,Z1368⟩,⟨Z2179,Z7099,Z2179,Z2179⟩,(R u127 Z3042 127)⟩,⟨⟨Z554,(R Z4439 u103 103),Z554,Z554⟩,⟨(R u93 Z1493 93),Z5954,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z7543,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u84 Z923 84),Z4724,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1749,Z6274,Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R Z7794 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3982 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R (R Z4861 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1976,(R Z6839 u99 99),Z1976,Z1976⟩,Z2953⟩,⟨⟨(R u65 Z441 65),Z4194,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨Z2215,Z7285,Z2215,Z2215⟩,Z3083⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4547,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z6026 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2471 80),Z7625,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3353⟩,⟨⟨(R u84 Z970 84),(R (R Z4770 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1789,(R Z6398 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z7845 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4807 u8 8) u72 72),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u44 Z1838 44),Z6546,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z227 65),(R (R Z4016 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R (R Z4889 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u56 Z2042 56),(R Z6931 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2988⟩,⟨⟨(R u76 Z500 76),Z4316,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1445 76),Z5532,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z7386,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3198⟩,⟨⟨Z750,Z4602,Z750,Z750⟩,⟨(R u93 Z1590 93),Z6114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R Z7738 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,(R (R Z4827 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u109 Z1917 109),Z6614,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2784 u120 120)⟩,⟨⟨Z290,(R (R Z4040 u8 8) u72 72),Z290,Z290⟩,⟨Z1349,Z5154,Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z7054,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 Z3026 127)⟩,⟨⟨(R Z537 u12 12),Z4384,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1472 29),Z5736,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7523,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4663,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6190,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7771 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1149 24),(R (R Z4846 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1962,(R Z6706 u64 64),Z1962,Z1962⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z340,Z4155,Z340,Z340⟩,⟨Z1382,Z5262,Z1382,Z1382⟩,⟨(R Z2184 u108 108),Z7146,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3052⟩,⟨⟨Z564,Z4464,Z564,Z564⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z7560 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩,⟨⟨Z929,(R (R Z4755 u8 8) u72 72),Z929,Z929⟩,⟨Z1753,(R Z6291 u64 64),Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z7804,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z3991 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1200,(R (R Z4866 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1989,(R Z6847 u64 64),Z1989,Z1989⟩,Z2964⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨Z1411,Z5454,Z1411,Z1411⟩,⟨(R Z2238 u108 108),(R Z7311 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3093⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z6038,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2481 80),Z7689,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3372⟩,⟨⟨Z980,(R (R Z4774 u8 8) u72 72),Z980,Z980⟩,⟨Z1821,Z6418,Z1821,Z1821⟩,⟨(R Z2652 u20 20),(R Z7850 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1023 84),(R (R Z4779 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u44 Z1827 44),Z6442,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z3998 u8 8) u72 72),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4873 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z1998,(R (R Z6855 u64 64) u99 99),Z1998,Z1998⟩,Z2973⟩,⟨⟨Z478,(R Z4223 u103 103),Z478,Z478⟩,⟨Z1420,Z5464,Z1420,Z1420⟩,⟨(R u44 Z2244 44),Z7328,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z692 u16 16),Z4565,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1552,(R Z6066 u99 99),Z1552,Z1552⟩,⟨(R u49 Z2494 49),(R (R Z7704 u64 64) u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z6566 u64 64),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,Z2754⟩,⟨⟨Z247,(R (R Z4024 u8 8) u72 72),Z247,Z247⟩,⟨Z1322,(R (R Z4901 u8 8) u72 72),Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6991 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2993⟩,⟨⟨Z505,(R Z4338 u103 103),Z505,Z505⟩,⟨(R u84 Z1450 84),Z5661,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u45 Z2312 45) u46 46),Z7395,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u80 Z806 80),(R Z4624 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6134 u99 99),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2516 113),Z7744,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R (R Z4832 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1937,(R Z6670 u64 64),Z1937,Z1937⟩,(R u127 Z2828 127)⟩,⟨⟨(R Z295 u72 72),Z4124,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2145,Z7084,Z2145,Z2145⟩,(R u127 Z3032 127)⟩,⟨⟨(R u76 Z544 76),Z4411,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1484 93),Z5768,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z7535 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z904 u20 20),Z4683,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6214,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7783 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,(R (R Z4852 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1968,(R Z6778 u64 64),Z1968,Z1968⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4167,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1394,(R Z5423 u103 103),Z1394,Z1394⟩,⟨Z2189,(R Z7206 u99 99),Z2189,Z2189⟩,(R u44 Z3066 44)⟩,⟨⟨(R u76 Z599 76),Z4507,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1505 29),Z5998,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z7596 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3333⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1760,Z6369,Z1760,Z1760⟩,⟨(R u49 Z2589 49),Z7810,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),(R (R Z4800 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1831,Z6502,Z1831,Z1831⟩,Z2681⟩,⟨⟨(R u84 Z183 84),(R (R Z4007 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1267 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2031,(R Z6862 u64 64),Z2031,Z2031⟩,Z2979⟩,⟨⟨(R u76 Z488 76),Z4231,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5479,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u44 Z2250 44),(R Z7362 u99 99),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u80 Z708 80),Z4583,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1556 29),Z6086,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2499 49),(R Z7711 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6586 u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2777⟩,⟨⟨Z267,(R (R Z4028 u8 8) u72 72),Z267,Z267⟩,⟨Z1330,Z5093,Z1330,Z1330⟩,⟨Z2083,Z7010,Z2083,Z2083⟩,Z2997⟩,⟨⟨Z528,Z4350,Z528,Z528⟩,⟨(R u84 Z1454 84),Z5708,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2317 109),Z7493,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4639 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6154,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7758 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R (R Z4838 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1946 u46 46),Z6682,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z299 u72 72),Z4135,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨Z2156,Z7089,Z2156,Z2156⟩,(R u127 Z3037 127)⟩,⟨⟨(R u76 Z548 76),Z4432,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1489 93),Z5899,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z7540,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3303⟩,⟨⟨(R u84 Z920 84),Z4700,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1735,Z6242,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z7789 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3978 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R (R Z4857 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1973,Z6810,Z1973,Z1973⟩,(R Z2942 u125 125)⟩,⟨⟨Z429,Z4180,Z429,Z429⟩,⟨Z1402,Z5436,Z1402,Z1402⟩,⟨(R u44 Z2199 44),(R Z7256 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3079⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4523 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1509 29),Z6018,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7607,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3341⟩,⟨⟨(R u84 Z967 84),(R (R Z4765 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1770,Z6386,Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z7835,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4804 u8 8) u72 72),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u44 Z1835 44),(R Z6530 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u1 Z201 1),(R (R Z4011 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1292 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2036 56),(R Z6880 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2985⟩,⟨⟨(R u76 Z497 76),Z4247,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1442 76),Z5514,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2259 44),Z7371,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4596,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z6102,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R Z7731 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,(R (R Z4823 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u45 Z1886 45),(R (R Z6599 u64 64) u99 99),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R Z2781 u120 120)⟩,⟨⟨Z281,(R (R Z4032 u8 8) u72 72),Z281,Z281⟩,⟨Z1342,Z5141,Z1342,Z1342⟩,⟨(R u109 Z2116 109),(R Z7030 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3015⟩,⟨⟨(R Z534 u12 12),Z4362,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1458 76),(R Z5725 u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2322 109),Z7520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1651 80),Z6170,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2526 49),(R Z7767 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z4842 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1956,Z6694,Z1956,Z1956⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z320,Z4147,Z320,Z320⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨Z2180,(R Z7127 u64 64),Z2180,Z2180⟩,(R u127 Z3043 127)⟩,⟨⟨Z555,Z4447,Z555,Z555⟩,⟨(R u93 Z1494 93),Z5958,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z7544,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3317⟩,⟨⟨(R u84 Z924 84),(R (R Z4751 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1750,Z6278,Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R (R Z7795 u64 64) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z3983 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1197 u88 88),(R (R Z4862 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,Z6840,Z1983,Z1983⟩,Z2958⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5444,Z1408,Z1408⟩,⟨Z2231,(R Z7291 u64 64),Z2231,Z2231⟩,Z3085⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4548,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R Z6027 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,(R Z7626 u64 64),Z2475,Z2475⟩,Z3355⟩,⟨⟨(R u84 Z971 84),(R (R Z4771 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z7846,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4808 u8 8) u72 72),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1856,Z6550,Z1856,Z1856⟩,Z2734⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z4891 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u56 Z2044 56),(R Z6950 u99 99),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2989⟩,⟨⟨(R u76 Z501 76),Z4318,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1446,Z5545,Z1446,Z1446⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7387 u64 64),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3202⟩,⟨⟨(R u80 Z755 80),Z4604,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z6115,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R Z7739 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),(R (R Z4828 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1920 u103 103),Z6654,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2786 u120 120)⟩,⟨⟨Z291,(R (R Z4042 u8 8) u72 72),Z291,Z291⟩,⟨Z1353,Z5155,Z1353,Z1353⟩,⟨Z2133,Z7055,Z2133,Z2133⟩,Z3028⟩,⟨⟨(R u76 Z539 76),Z4388,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),Z5741,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z7530 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4664,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7772 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1151 24),(R (R Z4847 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1963,(R Z6710 u64 64),Z1963,Z1963⟩,Z2893⟩,⟨⟨Z343,(R Z4159 u103 103),Z343,Z343⟩,⟨Z1383,(R Z5269 u103 103),Z1383,Z1383⟩,⟨(R Z2185 u108 108),Z7147,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3056⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4471,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1501 29),Z5978,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z7565 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3323⟩,⟨⟨Z934,(R (R Z4756 u8 8) u72 72),Z934,Z934⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7805,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z3992 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1203 24),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1990,(R Z6848 u99 99),Z1990,Z1990⟩,Z2965⟩,⟨⟨Z459,Z4215,Z459,Z459⟩,⟨Z1412,Z5455,Z1412,Z1412⟩,⟨(R (R Z2239 u99 99) u108 108),Z7312,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3096⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4559 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z6046,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u108 108),Z7692,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3373⟩,⟨⟨Z988,(R (R Z4775 u8 8) u72 72),Z988,Z988⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,Z2662,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31009 ok31009)
