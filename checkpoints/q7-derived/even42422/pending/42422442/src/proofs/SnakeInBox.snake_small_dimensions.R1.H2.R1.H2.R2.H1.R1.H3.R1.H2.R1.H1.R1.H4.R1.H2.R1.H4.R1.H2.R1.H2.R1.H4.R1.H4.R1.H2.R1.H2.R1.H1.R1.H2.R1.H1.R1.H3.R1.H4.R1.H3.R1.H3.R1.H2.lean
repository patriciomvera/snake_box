import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s17167 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855355988668131672116) (lf 57349) (lf 57349)) (node (lf 1548467) (lf 140748495372324) (lf 1548467) (lf 1548467)) (lf 68726792478797) (lf 109964250579016)) (node (node (lf 918828891447050372) (lf 8855392028460266979400) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 48933166964805) (lf 1044926379995103270) (lf 48933166964805) (lf 48933166964805)) (lf 2023543) (lf 1080963976328511542)) (node (node (lf 1026919682161262724) (lf 140754333892628) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1761367) (lf 1153056760912593012) (lf 1761367) (lf 1761367)) (lf 3490079) (lf 112163071557672)) (node (node (lf 3691421747) (lf 1130537662458789992) (lf 3691421747) (lf 3691421747)) (lf 1892547) (lf 3424633) (lf 8855392013067104190508))) (node (node (node (lf 7158066364012550996100) (lf 963875885588070454) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16980123837) (lf 129756331884652) (lf 16980123837) (lf 16980123837)) (lf 8855504637150434525356) (lf 1135019267223158860)) (node (node (lf 99516071190675) (lf 1008923978502946900) (lf 99516071190675) (lf 99516071190675)) (node (lf 1044949476249747592) (lf 1107986671322464312) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7986815033) (lf 963882480644571212)) (node (node (lf 2751782949) (lf 1130512369261789222) (lf 2751782949) (lf 2751782949)) (lf 1108007568553853078) (lf 3359031) (lf 1135019264605519912)) (node (node (lf 99517816152213) (lf 9530572888) (lf 99517816152213) (lf 99517816152213)) (lf 6778560549) (lf 3506559) (lf 7822239238048180518958))) (node (node (node (lf 2617434119) (lf 1080987068085960758) (lf 2617434119) (lf 2617434119)) (node (lf 140750441922744) (lf 140753864081524) (lf 140750441922744) (lf 140750441922744)) (lf 7584211053) (lf 131951596797992)) (node (node (lf 118209782161559) (lf 16846028936) (lf 118209782161559) (lf 118209782161559)) (node (lf 123709085556937) (lf 1044943972181147718) (lf 123709085556937) (lf 123709085556937)) (lf 1711436585663037500) (lf 138553498730620)) (node (node (lf 15772016811) (lf 140754334187576) (lf 15772016811) (lf 15772016811)) (lf 2056403) (lf 3211591) (lf 9297942734051098345516)) (node (node (lf 11437512781245968695334) (lf 1044942874817134660) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7047274535) (lf 116561319460904) (lf 9298059828740921819182))) (node (node (node (lf 900803497552822404) (lf 15033958478) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7822338331541218279556) (lf 8560036937906308562980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577880275) (lf 95667712802862)) (node (node (lf 14765490316) (lf 137998776778774) (lf 14765490316) (lf 14765490316)) (node (lf 1744981) (lf 1099005860212703320) (lf 1744981) (lf 1744981)) (lf 141303419248833) (lf 963865983540641832)) (node (node (lf 131403384971407) (lf 140754334302278) (lf 131403384971407) (lf 131403384971407)) (lf 15101321431) (lf 3490135) (lf 918839888643194924)) (node (node (lf 9076653868811560468630) (lf 140753058725992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7584161865) (lf 954858789453594670) (lf 7379517383576880857140)))) (node (node (node (node (lf 1204357) (lf 1008922876843819060) (lf 1204357) (lf 1204357)) (node (lf 1564843) (lf 891813890819145784) (lf 1564843) (lf 1564843)) (lf 68726792233005) (lf 116561118781524)) (node (node (lf 11678113930) (lf 1135030264822464584) (lf 11678113930) (lf 11678113930)) (node (lf 114912455614661) (lf 7305793459875714990136) (lf 114912455614661) (lf 114912455614661)) (lf 7986667575) (lf 12886147150)) (node (node (lf 88858040197222780681601030) (lf 1130537656955863062) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 65426781003799) (lf 3309861) (lf 15033958440)) (node (node (lf 16308953267) (lf 1130537662727225452) (lf 16308953267) (lf 16308953267)) (lf 1925283) (lf 3219847) (lf 1080987067414872108))) (node (node (node (lf 4630814725) (lf 7896107283534492270646) (lf 4630814725) (lf 4630814725)) (node (lf 1548461) (lf 127552879132760) (lf 1548461) (lf 1548461)) (lf 1957999) (lf 123159665205334)) (node (node (lf 14295441557) (lf 9298239993616737894484) (lf 14295441557) (lf 14295441557)) (node (lf 1679437) (lf 9076861034940148318264) (lf 1679437) (lf 1679437)) (lf 7852466233) (lf 116558433779790)) (node (node (lf 7046766631) (lf 1130533259983028262) (lf 7046766631) (lf 7046766631)) (lf 5973385289) (lf 3277113) (lf 123159664312360)) (node (node (lf 134702591025317) (lf 17181032584) (lf 134702591025317) (lf 134702591025317)) (lf 15638241445) (lf 95668451606574) (lf 900825490267897902))) (node (node (node (lf 10134560903) (lf 109964048318536) (lf 10134560903) (lf 10134560903)) (node (lf 1614019) (lf 8560181044298291658772) (lf 1614019) (lf 1614019)) (lf 132507192107217) (lf 105564660236332)) (node (node (lf 84122774184073) (lf 138004682309742) (lf 84122774184073) (lf 84122774184073)) (node (lf 123159329734856) (lf 1107994367903858758) (lf 123159329734856) (lf 123159329734856)) (lf 141304224719085) (lf 105564659351592)) (node (node (lf 3020251173) (lf 1130531062973005892) (lf 3020251173) (lf 3020251173)) (lf 6241820749) (lf 3375437) (lf 7822230229749414133804)) (node (node (lf 105015777091751) (lf 108860778676294) (lf 105015777091751) (lf 105015777091751)) (lf 6912794663) (lf 138549404860456) (lf 954858784151945262))) (node (node (node (lf 109961364447364) (lf 1135023667215827028) (lf 109961364447364) (lf 109961364447364)) (node (lf 1630279) (lf 891802892078989348) (lf 1630279) (lf 1630279)) (lf 68727329415253) (lf 1080959578282000430)) (node (node (lf 319523) (lf 138001998004294) (lf 319523) (lf 319523)) (node (lf 64327403610133) (lf 1108019656671527000) (lf 64327403610133) (lf 64327403610133)) (lf 1157563658807279808) (lf 105565196288040)) (node (node (lf 1071952929991475342) (lf 138004682899566) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 123709958095056) (lf 3473755) (lf 123158188621868)) (node (node (lf 3825639465) (lf 140753864032372) (lf 3825639465) (lf 3825639465)) (lf 108807456308923179341512744) (lf 1135002774548742190) (lf 9297978767246163886132)))) (node (node (node (node (lf 1204359) (lf 8855401024664405458996) (lf 1204359) (lf 1204359)) (node (lf 2056363) (lf 1107986672933322808) (lf 2056363) (lf 2056363)) (lf 139104396091621) (lf 15033983168)) (node (node (lf 12013707411) (lf 9298113888429124780108) (lf 12013707411) (lf 12013707411)) (node (lf 128106595147913) (lf 8781541992974418231352) (lf 128106595147913) (lf 128106595147913)) (lf 135805928259766) (lf 131954281480304)) (node (node (lf 100617059360903) (lf 1130512369127571492) (lf 100617059360903) (lf 100617059360903)) (lf 135804116164807) (lf 3260711) (lf 109956397858856)) (node (node (lf 64325255864357) (lf 1130538762373087342) (lf 64325255864357) (lf 64325255864357)) (lf 1876069) (lf 3441021) (lf 864790096179003438))) (node (node (node (lf 13221568645) (lf 9298077847537477845046) (lf 13221568645) (lf 13221568645)) (node (lf 12953575599) (lf 1071984264193359976) (lf 12953575599) (lf 12953575599)) (lf 132507192058031) (lf 138553499082876)) (node (node (lf 7822230218758660702340) (lf 1135039062526099568) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 130306155323589) (lf 891820484265033796) (lf 130306155323589) (lf 130306155323589)) (lf 1693418338862694456) (lf 138548666662990)) (node (node (lf 57728185999397) (lf 1130511270958104632) (lf 57728185999397) (lf 57728185999397)) (lf 190221686292554) (lf 3350935) (lf 138553498501160)) (node (node (lf 6936804533563976614036) (lf 114360216256548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16443547845) (lf 95668450738216) (lf 963875885051199534))) (node (node (node (lf 13355835527) (lf 1080973874617516104) (lf 13355835527) (lf 13355835527)) (node (lf 1613893) (lf 738672808166719510) (lf 1613893) (lf 1613893)) (lf 141303419347177) (lf 963864888458526764)) (node (node (lf 84122707067016) (lf 137999716286500) (lf 84122707067016) (lf 84122707067016)) (node (lf 5839167571) (lf 9076861042636729712710) (lf 5839167571) (lf 5839167571)) (lf 9445872513899808129212) (lf 963864884028997672)) (node (node (lf 130303739125901) (lf 140754334285892) (lf 130303739125901) (lf 130303739125901)) (lf 15101305037) (lf 3408207) (lf 7379517379178834346028)) (node (node (lf 135802102669463) (lf 13959757912) (lf 135802102669463) (lf 135802102669463)) (lf 15638257831) (lf 819749701120606252) (lf 9298113871936450363438))) (node (node (node (lf 11476787339) (lf 131956429291632) (lf 11476787339) (lf 11476787339)) (node (lf 127008023060679) (lf 1107975676206186532) (lf 127008023060679) (lf 127008023060679)) (lf 68727329169461) (lf 98966247686196)) (node (node (lf 1466531) (lf 1130493676355878932) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 1153052362060709992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3482023) (lf 1135006070465789992)) (node (node (lf 3154485289) (lf 138004279394392) (lf 3154485289) (lf 3154485289)) (lf 106994141370981130044981282) (lf 3162467) (lf 7822320301741961707564)) (node (node (lf 106115288719513) (lf 1098987170125742150) (lf 106115288719513) (lf 106115288719513)) (lf 128108541542600) (lf 1080962877555081268) (lf 954868686199095348)))) (node (node (node (node (lf 1335435) (lf 900825490804768822) (lf 1335435) (lf 1335435)) (node (lf 8389107757) (lf 1098986070748332100) (lf 8389107757) (lf 8389107757)) (lf 139104396091565) (lf 138551552901244)) (node (node (lf 1243039680132456466) (lf 9298239989218691383372) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 128107132035209) (lf 1107999869891428408) (lf 128107132035209) (lf 128107132035209)) (lf 7986913385) (lf 123158725328968)) (node (node (lf 1035927981531652258) (lf 1130537657895387172) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1108007568553951430) (lf 3244337) (lf 1080973869248479272)) (node (node (lf 93091568025198314593337364) (lf 134149814943860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7047258149) (lf 3383707) (lf 9297969756748374245422))) (node (node (node (lf 11074183301) (lf 8855392018564662329398) (lf 11074183301) (lf 11074183301)) (node (lf 106115624304824) (lf 1099009160492515438) (lf 106115624304824) (lf 106115624304824)) (lf 131957436235950) (lf 109961363914792)) (node (node (lf 100615582834835) (lf 137999850471462) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707854109071898132676) (lf 1107993268392230980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056435) (lf 123159664853078)) (node (node (lf 11745468587) (lf 1130531062167699512) (lf 11745468587) (lf 11745468587)) (lf 2056413) (lf 3260741) (lf 7822203208151649861676)) (node (node (lf 9002857885867424645268) (lf 140748629540902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892455) (lf 107214597963816) (lf 7822320302841473335342))) (node (node (node (lf 7305658333200028598407) (lf 123158994092108) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97926681115941660810297348) (lf 891795195497594902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1085498367919587536) (lf 819750799894036526)) (node (node (lf 14832279693) (lf 138004548124780) (lf 14832279693) (lf 14832279693)) (node (lf 16309215443) (lf 1108013065641574504) (lf 16309215443) (lf 16309215443)) (lf 25636552814) (lf 105564793585704)) (node (node (lf 1062952877763674252) (lf 1130533262130511942) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1810645) (lf 3391829) (lf 1008906383632285740)) (node (node (lf 7010591510958326464662) (lf 134149546344536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781959) (lf 1135001675037114412) (lf 1080987067549089838))) (node (node (node (lf 13758472331) (lf 1008918480139419720) (lf 13758472331) (lf 13758472331)) (node (lf 1035937878814244998) (lf 7305739406784581795878) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1135041812513980596) (lf 900819991233364022)) (node (node (lf 125906229502117) (lf 137998642118676) (lf 125906229502117) (lf 125906229502117)) (node (lf 1098999269653364884) (lf 9076897092324469669996) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277077) (lf 123157516566568)) (node (node (lf 368681) (lf 138005219033176) (lf 368681) (lf 368681)) (lf 1876163) (lf 3309929) (lf 9298059827641410191404)) (node (node (lf 499763) (lf 828752500919566372) (lf 499763) (lf 499763)) (lf 15906726059) (lf 900827140072210486) (lf 1135012671294242868))))) (node (node (node (node (node (lf 155653) (lf 9298077846437966217268) (lf 155653) (lf 155653)) (node (lf 1548459) (lf 91268995285030) (lf 1548459) (lf 1548459)) (lf 68727060930637) (lf 112163072270412)) (node (node (lf 95667109314694) (lf 9298113886230101524552) (lf 95667109314694) (lf 95667109314694)) (node (lf 57729259987013) (lf 9076861025044543668262) (lf 57729259987013) (lf 57729259987013)) (lf 974935) (lf 1135007171857055798)) (node (node (lf 8412526040113556504708) (lf 138002669158422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 65426915254343) (lf 3522847) (lf 12885540904)) (node (node (lf 12282405043) (lf 1130538761970434152) (lf 12282405043) (lf 12282405043)) (lf 1892515) (lf 3449251) (lf 1008923975818592300))) (node (node (node (lf 1089541) (lf 123158188703798) (lf 1089541) (lf 1089541)) (node (lf 12685058221) (lf 130855843512430) (lf 12685058221) (lf 12685058221)) (lf 9298240007368015970476) (lf 123159530987604)) (node (node (lf 117108257235091) (lf 9298122900026426048596) (lf 117108257235091) (lf 117108257235091)) (node (lf 1044949476249731208) (lf 9003056044246666379320) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986683961) (lf 123158993764428)) (node (node (lf 31338833174565) (lf 138002669289510) (lf 31338833174565) (lf 31338833174565)) (lf 9076798001593970114710) (lf 3424567) (lf 123159530078248)) (node (node (lf 134702322573461) (lf 127552879394920) (lf 134702322573461) (lf 134702322573461)) (lf 15906709733) (lf 3539327) (lf 1008906383766503470))) (node (node (node (lf 4764917767) (lf 1135030263614505014) (lf 4764917767) (lf 4764917767)) (node (lf 140750441906360) (lf 140753998299254) (lf 140750441906360) (lf 140750441906360)) (lf 7584211049) (lf 138548666662952)) (node (node (lf 118209782145171) (lf 16845439064) (lf 118209782145171) (lf 118209782145171)) (node (lf 132505178579145) (lf 1062958370959065158) (lf 132505178579145) (lf 132505178579145)) (lf 1711436585662906428) (lf 1135039057694261360)) (node (node (lf 15771984011) (lf 1130512371275055172) (lf 15771984011) (lf 15771984011)) (lf 2056395) (lf 3260743) (lf 864790096044785708)) (node (node (lf 11437512781245968695318) (lf 1098986070345678916) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7449927751) (lf 117660831105064) (lf 7822338317239982850094))) (node (node (node (lf 109960357789828) (lf 138551351017550) (lf 109960357789828) (lf 109960357789828)) (node (lf 8412634141899923931268) (lf 7305739405685070168100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577880243) (lf 954858788715397166)) (node (node (lf 120958896734348) (lf 137999850520614) (lf 120958896734348) (lf 120958896734348)) (node (lf 46734814781461) (lf 1108013059601662040) (lf 46734814781461) (lf 46734814781461)) (lf 141304157569248) (lf 123156979630120)) (node (node (lf 131403384938639) (lf 16846028888) (lf 131403384938639) (lf 131403384938639)) (lf 141302345490641) (lf 3211609) (lf 105564659630124)) (node (node (lf 1515577) (lf 1108015259832991852) (lf 1515577) (lf 1515577)) (lf 7584161833) (lf 123156980588590) (lf 7822239241346715402292)))) (node (node (node (node (lf 1335429) (lf 8855392017465150701620) (lf 1335429) (lf 1335429)) (node (lf 2056383) (lf 101164599935032) (lf 2056383) (lf 2056383)) (lf 132507057873101) (lf 117660630409302)) (node (node (lf 11678113926) (lf 9298239987019668127816) (lf 11678113926) (lf 11678113926)) (node (lf 110514274869385) (lf 891813887195267128) (lf 110514274869385) (lf 110514274869385)) (lf 135805995245751) (lf 116561118691412)) (node (node (lf 88859811084653856798556166) (lf 140754333909014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 65426780905495) (lf 3326245) (lf 131954281152552)) (node (node (lf 8929043885775664726162) (lf 1130538762238869612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990851) (lf 3375485) (lf 1135030262943416364))) (node (node (node (lf 9463472261) (lf 1008916279908171830) (lf 9463472261) (lf 9463472261)) (node (lf 16980091053) (lf 130851414065240) (lf 16980091053) (lf 16980091053)) (lf 7584211023) (lf 1080981571400237142)) (node (node (lf 117110136316053) (lf 1080987070233444438) (lf 117110136316053) (lf 117110136316053)) (node (lf 1495245658989871172) (lf 9003083065844430651448) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 7047159865) (lf 117657945423950)) (node (node (lf 57728185999399) (lf 1130537658029604902) (lf 57728185999399) (lf 57728185999399)) (lf 1549287205854937160) (lf 3391803) (lf 1080981565829988392)) (node (node (lf 134702591025301) (lf 747687707224096804) (lf 134702591025301) (lf 134702591025301)) (lf 16443613413) (lf 12886237336) (lf 918839888777412654))) (node (node (node (lf 11208302727) (lf 954873085050912840) (lf 11208302727) (lf 11208302727)) (node (lf 1630403) (lf 1107966880113164308) (lf 1630403) (lf 1630403)) (lf 141303419363561) (lf 900814493675225132)) (node (node (lf 101715094462613) (lf 138005084962932) (lf 101715094462613) (lf 101715094462613)) (node (lf 131955422757064) (lf 140750776631366) (lf 131955422757064) (lf 131955422757064)) (lf 141304224719037) (lf 900814488306286632)) (node (node (lf 7315234853) (lf 1130533261996294212) (lf 7315234853) (lf 7315234853)) (lf 8389369941) (lf 3391821) (lf 1008905284120641580)) (node (node (lf 135802505339063) (lf 1044943974328762438) (lf 135802505339063) (lf 135802505339063)) (lf 16040927463) (lf 138551552344104) (lf 123156979892270))) (node (node (node (lf 9597722763) (lf 123159665180758) (lf 9597722763) (lf 9597722763)) (node (lf 47834058006599) (lf 8560181053094384680996) (lf 47834058006599) (lf 47834058006599)) (lf 8389566549) (lf 1135002773810544686)) (node (node (lf 1351843) (lf 16846028942) (lf 1351843) (lf 1351843)) (node (lf 64327135043605) (lf 140753863868504) (lf 64327135043605) (lf 64327135043605)) (lf 141303352131776) (lf 900818886352863272)) (node (node (lf 1071961176664260750) (lf 138005085552756) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 140752589668572) (lf 3490139) (lf 1080969475228827692)) (node (node (lf 1405154423445291048) (lf 140753998250102) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 132506789404873) (lf 105565197197364) (lf 900825490670551092)))) (node (node (node (node (lf 1335431) (lf 1080987067951743028) (lf 1335431) (lf 1335431)) (node (lf 1126004373065187498) (lf 891820487888912452) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 132507057823949) (lf 131954281570416)) (node (node (lf 14161207443) (lf 1008923977966075980) (lf 14161207443) (lf 14161207443)) (node (lf 128107132035269) (lf 9002902921859335503928) (lf 128107132035269) (lf 128107132035269)) (lf 135805928128694) (lf 138551351246972)) (node (node (lf 127005875364007) (lf 137999715860516) (lf 127005875364007) (lf 127005875364007)) (lf 135804116164759) (lf 3309863) (lf 954873077803057192)) (node (node (lf 64325255864341) (lf 140754334629998) (lf 64325255864341) (lf 64325255864341)) (lf 7315726437) (lf 3473789) (lf 7379508373079091216430))) (node (node (node (lf 10000375941) (lf 1080963973643878454) (lf 10000375941) (lf 10000375941)) (node (lf 12819292335) (lf 1099005861957632104) (lf 12819292335) (lf 12819292335)) (lf 131957436268774) (lf 1135039058432458864)) (node (node (lf 1237015) (lf 16845471880) (lf 1237015) (lf 1237015)) (node (lf 114912724033677) (lf 8560181070686570725444) (lf 114912724033677) (lf 114912724033677)) (lf 1693418338057388088) (lf 123159530635348)) (node (node (lf 7046897705) (lf 1130512370469748792) (lf 7046897705) (lf 7046897705)) (lf 1827037) (lf 3547567) (lf 1135039055815114792)) (node (node (lf 9002857885867424759972) (lf 1098968478159634468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16443547813) (lf 98966985670696) (lf 123158188638254))) (node (node (node (lf 11208417415) (lf 1135017070146060360) (lf 11208417415) (lf 11208417415)) (node (lf 46734412161093) (lf 9076536757075279380502) (lf 46734412161093) (lf 46734412161093)) (lf 132507057856721) (lf 123156846280748)) (node (node (lf 101165338640532) (lf 138001997987910) (lf 101165338640532) (lf 101165338640532)) (node (lf 14430150867) (lf 127557308317784) (lf 14430150867) (lf 14430150867)) (lf 9335178535360133824700) (lf 123156845396008)) (node (node (lf 130303739076749) (lf 138002669551686) (lf 130303739076749) (lf 130303739076749)) (lf 16980386013) (lf 3457359) (lf 7527091331768779194412)) (node (node (lf 135801968418983) (lf 127557308579944) (lf 135801968418983) (lf 135801968418983)) (lf 16577847527) (lf 105564660326444) (lf 1008923975952810030))) (node (node (node (lf 13624500363) (lf 138553499058300) (lf 13624500363) (lf 13624500363)) (node (lf 118210990497927) (lf 9076861023945032040484) (lf 118210990497927) (lf 118210990497927)) (lf 139104664576181) (lf 123157383151668)) (node (node (lf 29140078370853) (lf 1130504671472320532) (lf 29140078370853) (lf 29140078370853)) (node (lf 134704470204565) (lf 9076897090125446414440) (lf 134704470204565) (lf 134704470204565)) (lf 3547567) (lf 105565330522152)) (node (node (lf 385069) (lf 138004547862616) (lf 385069) (lf 385069)) (lf 1892581) (lf 3178857) (lf 7896107278036934131756)) (node (node (lf 106115288703129) (lf 1108015260101427308) (lf 106115288703129) (lf 106115288703129)) (lf 131957033582792) (lf 1135006073083625524) (lf 963875885453852724)))) (node (node (node (node (lf 1597579) (lf 918839889314283574) (lf 1597579) (lf 1597579)) (node (lf 12953559221) (lf 108861181329478) (lf 12953559221) (lf 12953559221)) (lf 132507057627309) (lf 963880282359513160)) (node (node (lf 10182981059645083369476) (lf 1135023662652096590) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1044949476249747652) (lf 1044936275599753272) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986913369) (lf 1080973871933161544)) (node (node (lf 1035923583015338118) (lf 1130538757407031332) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 999917328870719638) (lf 3375413) (lf 1135017065582231592)) (node (node (lf 93091568025198314593222676) (lf 90169484050468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315693637) (lf 3408255) (lf 7379517380278345973806))) (node (node (node (lf 13221666949) (lf 9298113876334496874550) (lf 13221666949) (lf 13221666949)) (node (lf 1153027620231151800) (lf 1108016359747272814) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131407344877742) (lf 112160387203112)) (node (node (lf 118207768879251) (lf 138001058431032) (lf 118207768879251) (lf 118207768879251)) (node (lf 8117504253868195217548) (lf 9003056050843736145988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056427) (lf 1080981568514555990)) (node (node (lf 11611234443) (lf 1130534360702631992) (lf 11611234443) (lf 11611234443)) (lf 1827027) (lf 3293509) (lf 7895990184446622285868)) (node (node (lf 1499191) (lf 891820487486259268) (lf 1499191) (lf 1499191)) (lf 7449944167) (lf 12886237224) (lf 7896107279136445759534))) (node (node (node (lf 110511187370119) (lf 1080976073640771660) (lf 110511187370119) (lf 110511187370119)) (node (lf 117111747322053) (lf 8560181045397803286550) (lf 117111747322053) (lf 117111747322053)) (lf 1153054011731804368) (lf 105564794454062)) (node (node (lf 12617678988) (lf 138004682342510) (lf 12617678988) (lf 12617678988)) (node (lf 14430134419) (lf 1099008065410072684) (lf 14430134419) (lf 14430134419)) (lf 141304224686305) (lf 900815587817930792)) (node (node (lf 1433647) (lf 1130534361642156102) (lf 1433647) (lf 1433647)) (lf 16980353229) (lf 3424597) (lf 8855256905078282829868)) (node (node (lf 9076653869361651925158) (lf 17180983384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577781927) (lf 810743601377476654) (lf 1135030263077634094))) (node (node (node (lf 11610988677) (lf 8855355999663247949896) (lf 11610988677) (lf 11610988677)) (node (lf 8486466154191170060422) (lf 8560118003799113007142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1135041812513849524) (lf 918834389742878774)) (node (node (lf 125905692565637) (lf 1130531059751780372) (lf 125905692565637) (lf 125905692565637)) (node (lf 1098995421161226388) (lf 1153056760375722092) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277079) (lf 1080963973643681832)) (node (node (lf 925741) (lf 17181925464) (lf 925741) (lf 925741)) (lf 1876131) (lf 3285391) (lf 123156845674540)) (node (node (lf 417835) (lf 891802895702868004) (lf 417835) (lf 417835)) (lf 15772246187) (lf 123158390030390) (lf 7822320306140008218676))))) (node (node (node (node (node (lf 1106053) (lf 954862082686828596) (lf 1106053) (lf 1106053)) (node (lf 2056381) (lf 1107976777328672806) (lf 2056381) (lf 2056381)) (lf 68727060930605) (lf 112163273834572)) (node (node (lf 9597698182) (lf 8855401035659521736776) (lf 9597698182) (lf 9597698182)) (node (lf 57730333745223) (lf 9076897053841562697766) (lf 57730333745223) (lf 57730333745223)) (lf 974903) (lf 109964048924744)) (node (node (lf 1368103) (lf 137998776336406) (lf 1368103) (lf 1368103)) (lf 48934106488855) (lf 3178789) (lf 116561118134312)) (node (node (lf 12148170899) (lf 140754334580840) (lf 12148170899) (lf 12148170899)) (lf 1990891) (lf 3539321) (lf 8855401020266358947884))) (node (node (node (lf 2483200005) (lf 1080969475899916342) (lf 2483200005) (lf 2483200005)) (node (lf 1548469) (lf 135253890023542) (lf 1548469) (lf 1548469)) (lf 9298226494919463764140) (lf 1080980471888609364)) (node (node (lf 10268876933) (lf 1080987070099226708) (lf 10268876933) (lf 10268876933)) (node (lf 5302231115) (lf 9076843020541638803512) (lf 5302231115) (lf 5302231115)) (lf 7852597337) (lf 1080976070956417100)) (node (node (lf 57727112241189) (lf 137999850078246) (lf 57727112241189) (lf 57727112241189)) (lf 5973401685) (lf 3506487) (lf 1080980466318344232)) (node (node (lf 103916265447589) (lf 129751902650476) (lf 103916265447589) (lf 103916265447589)) (lf 16443580645) (lf 10939990056) (lf 8855256906177794457646))) (node (node (node (lf 4765048839) (lf 9298239977124063477814) (lf 4765048839) (lf 4765048839)) (node (lf 565315) (lf 7305739396888977145876) (lf 565315) (lf 565315)) (lf 7584194665) (lf 810742501127651372)) (node (node (lf 963853893275631750) (lf 138004279656552) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132506252353741) (lf 1071965570348023878) (lf 132506252353741) (lf 132506252353741)) (lf 1711436585126035516) (lf 783720896249823272)) (node (node (lf 8633859947400709554314) (lf 138002669535300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1126021967398977738) (lf 3293511) (lf 7379508371979579588652)) (node (node (lf 101717107957927) (lf 140750642806852) (lf 101717107957927) (lf 101717107957927)) (lf 7449927719) (lf 15033720872) (lf 1008918478394589230))) (node (node (node (lf 900803497552822404) (lf 123159530963028) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8412670170696942895236) (lf 8560118002699601379364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16309182643) (lf 963865987970154542)) (node (node (lf 2342934) (lf 138001058480184) (lf 2342934) (lf 2342934)) (node (lf 64327403610181) (lf 1099008059235991640) (lf 64327403610181) (lf 64327403610181)) (lf 141304157569216) (lf 1080959575597105192)) (node (node (lf 855780147877691534) (lf 138004280246376) (lf 855780147877691534) (lf 855780147877691534)) (lf 141302345474257) (lf 3359067) (lf 954868685662224428)) (node (node (lf 3825655861) (lf 1099009160089862254) (lf 3825655861) (lf 3825655861)) (lf 62129453998121) (lf 123158389964846) (lf 1008906384169156660)))) (node (node (node (node (lf 1597573) (lf 9298113875234985246772) (lf 1597573) (lf 1597573)) (node (lf 1466539) (lf 1044936278150021176) (lf 1466539) (lf 1466539)) (lf 132507057873069) (lf 117660831973462)) (node (node (lf 1543675923) (lf 7896161338824648720460) (lf 1543675923) (lf 1543675923)) (node (lf 128107132035271) (lf 8560181064089500958776) (lf 128107132035271) (lf 128107132035271)) (lf 135805189939383) (lf 117660630319190)) (node (node (lf 88859811120682653817520134) (lf 1130494776941264932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12618104419557713788998) (lf 3162407) (lf 138551351017512)) (node (node (lf 1482805) (lf 140754334613612) (lf 1482805) (lf 1482805)) (lf 1990819) (lf 3391869) (lf 9298239971626505338924))) (node (node (node (lf 10000343173) (lf 8855337975369133785142) (lf 10000343173) (lf 10000343173)) (node (lf 2072765) (lf 134149948997720) (lf 2072765) (lf 2072765)) (lf 7584210991) (lf 131956429054064)) (node (node (lf 14295408773) (lf 1135030265761988694) (lf 14295408773) (lf 14295408773)) (node (lf 1495254456089550922) (lf 9076897063737167347768) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 1693418338862825560) (lf 15033630798)) (node (node (lf 3825541157) (lf 1130538757541249062) (lf 3825541157) (lf 3825541157)) (lf 761939) (lf 3440955) (lf 1135024762163740712)) (node (node (lf 134702859460757) (lf 828752500516913188) (lf 134702859460757) (lf 134702859460757)) (lf 15906676933) (lf 15033983128) (lf 105564793847854))) (node (node (node (lf 13355786375) (lf 963880284305670216) (lf 13355786375) (lf 13355786375)) (node (lf 1663171) (lf 9076861015148939018260) (lf 1663171) (lf 1663171)) (lf 132507192074449) (lf 918828892184739884)) (node (node (lf 101715094462601) (lf 138005219180662) (lf 101715094462601) (lf 101715094462601)) (node (lf 131956429430988) (lf 8781695123058330501190) (lf 131956429430988) (lf 131956429430988)) (lf 141304224653501) (lf 918828887084204072)) (node (node (lf 11068532865973856059428) (lf 1130537660042870852) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 8389369933) (lf 3457357) (lf 8855247897879028072492)) (node (node (lf 101717107859607) (lf 1098987169857306694) (lf 101717107859607) (lf 101717107859607)) (lf 16577798375) (lf 783720904101576748) (lf 1008922876441165870))) (node (node (node (lf 11476770955) (lf 1080981571198910550) (lf 11476770955) (lf 11476770955)) (node (lf 98531217785703672605851654) (lf 9002902910864219226148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566517) (lf 105565197107252)) (node (node (lf 1368227) (lf 138004279705704) (lf 1368227) (lf 1368227)) (node (lf 102762974726248130400632852) (lf 140753998102616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935) (lf 954862082686615592)) (node (node (lf 1071961176664227982) (lf 138005219770486) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140752589668560) (lf 3318163) (lf 1135012670757371948)) (node (node (lf 106115288719541) (lf 13959807116) (lf 106115288719541) (lf 106115288719541)) (lf 1080992019110461640) (lf 954862087988478004) (lf 918839889180065844)))) (node (node (node (node (lf 1597575) (lf 1135030263480287284) (lf 1597575) (lf 1597575)) (node (lf 4094074925) (lf 107761669701700) (lf 4094074925) (lf 4094074925)) (lf 132507057823917) (lf 131954483134576)) (node (node (lf 945853788350218387) (lf 8855401037858544992332) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 114912455598217) (lf 114361558040632) (lf 114912455598217) (lf 114912455598217)) (lf 1112522164304265398) (lf 918844285347528776)) (node (node (lf 127005338427527) (lf 1130531060825522212) (lf 127005338427527) (lf 127005338427527)) (lf 135804653068487) (lf 3326247) (lf 963880277192015912)) (node (node (lf 64324987297813) (lf 140754334679156) (lf 64324987297813) (lf 64324987297813)) (lf 7852597349) (lf 3506557) (lf 7822230230848925761582))) (node (node (node (lf 11074117765) (lf 1135007169977630774) (lf 11074117765) (lf 11074117765)) (node (lf 105565935550638) (lf 1108013061212389480) (lf 105565935550638) (lf 105565935550638)) (lf 1080995317913796782) (lf 94568200896552)) (node (node (lf 5838921751) (lf 137998642511892) (lf 5838921751) (lf 5838921751)) (node (lf 130306155323533) (lf 9002902928456405270596) (lf 130306155323533) (lf 130306155323533)) (lf 1693417238545760312) (lf 1080980469002928212)) (node (node (lf 1400875) (lf 138002669436984) (lf 1400875) (lf 1400875)) (lf 1810643) (lf 3178821) (lf 864786797509853228)) (node (node (lf 9002857885867424759956) (lf 828753600028540966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15369543845) (lf 107214463729704) (lf 1080969475363045422))) (node (node (node (lf 13355901063) (lf 954875284074168396) (lf 13355901063) (lf 13355901063)) (node (lf 97926681115943860034904130) (lf 9076545764274534137878) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 141303419347153) (lf 1080958478770372652)) (node (node (lf 101165338640520) (lf 16846028940) (lf 101165338640520) (lf 101165338640520)) (node (lf 16309199059) (lf 135253889826904) (lf 16309199059) (lf 16309199059)) (lf 3129462) (lf 1080958476085461032)) (node (node (lf 846771849111306380) (lf 138001997561926) (lf 846771849111306380) (lf 846771849111306380)) (lf 1843421) (lf 3539279) (lf 819749695416352812)) (node (node (lf 135802505322663) (lf 134154378346612) (lf 135802505322663) (lf 135802505322663)) (lf 16040911047) (lf 123158389948460) (lf 8855401021365870575662))) (node (node (node (lf 909820592747806859) (lf 1135039060378615920) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 127008023044231) (lf 9076897052742051069988) (lf 127008023044231) (lf 127008023044231)) (lf 139104664461493) (lf 1080962876816883764)) (node (node (lf 88255274378863047984037892) (lf 1130512368053829652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1098999269653364932) (lf 9076870070726705397868) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3383707) (lf 954863182198259752)) (node (node (lf 385065) (lf 138004682096728) (lf 385065) (lf 385065)) (lf 1925349) (lf 3211625) (lf 1008916279237083180)) (node (node (lf 105565532897460) (lf 1108019658147938420) (lf 105565532897460) (lf 105565532897460)) (lf 131957033566408) (lf 105565331415094) (lf 123158188687412)))) (node (node (node (node (lf 1335443) (lf 105565330718774) (lf 1335443) (lf 1335443)) (node (lf 12953559213) (lf 1044943974731415622) (lf 12953559213) (lf 12953559213)) (lf 9298240007368016167116) (lf 123158994116684)) (node (node (lf 1243039680132456452) (lf 123159664312398) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 8560226109437932765320) (lf 1062950674377670712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986913337) (lf 112160387219532)) (node (node (lf 1035927981061849222) (lf 140754334023716) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1108007568553951382) (lf 3424565) (lf 954875276826345512)) (node (node (lf 101716973740197) (lf 107761670094916) (lf 101716973740197) (lf 101716973740197)) (lf 7852564549) (lf 3441023) (lf 7527091332868290822190))) (node (node (node (lf 13221798021) (lf 1008923976489680950) (lf 13221798021) (lf 13221798021)) (node (lf 1153027620231151800) (lf 140753461428334) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1974385) (lf 10201186344)) (node (node (lf 100615582834823) (lf 138001863737412) (lf 100615582834823) (lf 100615582834823)) (node (lf 183623744045126) (lf 9076861041537218084932) (lf 183623744045126) (lf 183623744045126)) (lf 2072701) (lf 1135024764043100246)) (node (node (lf 15772000427) (lf 1130537659237564472) (lf 15772000427) (lf 15772000427)) (lf 2056415) (lf 3342661) (lf 1008901985585709100)) (node (node (lf 31339772698647) (lf 114362363740228) (lf 31339772698647) (lf 31339772698647)) (lf 7986815079) (lf 109955994943523) (lf 1008916279371300910))) (node (node (node (lf 110511187370117) (lf 1135019269169315916) (lf 110511187370117) (lf 110511187370117)) (node (lf 125908377215173) (lf 9076861016248450646038) (lf 125908377215173) (lf 125908377215173)) (lf 16577896691) (lf 900815593186852910)) (node (node (lf 14765162636) (lf 138005084995700) (lf 14765162636) (lf 14765162636)) (node (lf 16309182611) (lf 1108015264664830060) (lf 16309182611) (lf 16309182611)) (lf 141304224686273) (lf 95662746484776)) (node (node (lf 7449468967) (lf 1130537660177088582) (lf 7449468967) (lf 7449468967)) (lf 1810637) (lf 3359063) (lf 9297978762848117375020)) (node (node (lf 9076626847213796245654) (lf 1071984263790706792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15503777959) (lf 819750800632234030) (lf 9298239972726016966702))) (node (node (node (lf 13758472325) (lf 1080973869248528456) (lf 13758472325) (lf 13758472325)) (node (lf 1035945575395639430) (lf 891803991590617126) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1103514964915290292) (lf 963870386016665654)) (node (node (lf 810742502000967812) (lf 1130533258775068692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9003002017000365523092) (lf 9076897093423981297774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408159) (lf 1135007169977434152)) (node (node (lf 925737) (lf 1130533264412213352) (lf 925737) (lf 925737)) (lf 1925351) (lf 3482023) (lf 1135001672419491884)) (node (node (lf 172627352502314) (lf 114360216305700) (lf 172627352502314) (lf 172627352502314)) (lf 9224444023324234301610) (lf 1080963977066709046) (lf 1008916279773954100))))) (node (node (node (node (node (lf 1138821) (lf 7896161325630509187124) (lf 1138821) (lf 1138821)) (node (lf 1564851) (lf 140748629590054) (lf 1564851) (lf 1564851)) (lf 62129722466349) (lf 13087801422)) (node (node (lf 95667109314694) (lf 1080987069293920328) (lf 95667109314694) (lf 95667109314694)) (node (lf 57730333745221) (lf 1153055656166457382) (lf 57730333745221) (lf 57730333745221)) (lf 7986667575) (lf 112163072180300)) (node (node (lf 30239724216359) (lf 1130531059885998102) (lf 30239724216359) (lf 30239724216359)) (lf 65426915254295) (lf 3195173) (lf 117660629778472)) (node (node (lf 12282388627) (lf 1130534364192292972) (lf 12282388627) (lf 12282388627)) (lf 1925315) (lf 3187075) (lf 9298122878036193493036))) (node (node (node (lf 4630683653) (lf 1135012671428460598) (lf 4630683653) (lf 4630683653)) (node (lf 16980091061) (lf 17181573262) (lf 16980091061) (lf 16980091061)) (lf 9298240007367613317292) (lf 1135023665269669972)) (node (node (lf 12147957909) (lf 1135030265627770964) (lf 12147957909) (lf 12147957909)) (node (lf 1053954476615417994) (lf 9003074058645175894072) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852597305) (lf 1135019266484961356)) (node (node (lf 3825541159) (lf 1130531060959739942) (lf 3825541159) (lf 3825541159)) (lf 5973401673) (lf 3522871) (lf 1135023662652096552)) (node (node (lf 101716973625493) (lf 134149949161588) (lf 101716973625493) (lf 101716973625493)) (lf 15638241477) (lf 94568939978796) (lf 9297978763947629002798))) (node (node (node (lf 9597689991) (lf 918844288031883336) (lf 9597689991) (lf 9597689991)) (node (lf 581699) (lf 891794095985967124) (lf 581699) (lf 581699)) (lf 141303419363565) (lf 819749700382408748)) (node (node (lf 963870385950048390) (lf 138004548092012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 132506252353737) (lf 1098987168514900038) (lf 132506252353737) (lf 132506252353737)) (lf 14020088509751603462204) (lf 810742494416699432)) (node (node (lf 1417261) (lf 138001863344196) (lf 1417261) (lf 1417261)) (lf 1810525) (lf 3342663) (lf 7527082324569524437036)) (node (node (lf 135802102669491) (lf 114362497957958) (lf 135802102669491) (lf 135802102669491)) (lf 7986798663) (lf 15033983016) (lf 9298077843139431333934))) (node (node (node (lf 109961364447366) (lf 1080980471687282772) (lf 109961364447366) (lf 109961364447366)) (node (lf 8412670172895966150788) (lf 9002839860469435924516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007157) (lf 123156980498478)) (node (node (lf 303139) (lf 138001863786564) (lf 303139) (lf 303139)) (node (lf 48933972254741) (lf 1108015258624950360) (lf 48933972254741) (lf 48933972254741)) (lf 141304157438144) (lf 1135002771930857512)) (node (node (lf 1071961176664260774) (lf 138004548681836) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1153045214564942032) (lf 3391835) (lf 963875884916981804)) (node (node (lf 3825655849) (lf 1108019657879502964) (lf 3825655849) (lf 3825655849)) (lf 7047028777) (lf 1080959579020197934) (lf 8855256909476329340980)))) (node (node (node (node (lf 1138823) (lf 1008923976355463220) (lf 1138823) (lf 1138823)) (node (lf 2056371) (lf 1098979473678565432) (lf 2056371) (lf 2056371)) (lf 139104127639725) (lf 15033958563)) (node (node (lf 10134659219) (lf 8855392030659290234956) (lf 10134659219) (lf 10134659219)) (node (lf 114912455614601) (lf 8707755016679445807160) (lf 114912455614601) (lf 114912455614601)) (lf 135805928259798) (lf 15033958552)) (node (node (lf 88859811120685952352403462) (lf 1130504672546062372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12618104419557713788950) (lf 3211559) (lf 918844280247222312)) (node (node (lf 31339638464533) (lf 1130537662861443182) (lf 31339638464533) (lf 31339638464533)) (lf 8929278100447367282850) (lf 3416479) (lf 6715425586424339398702))) (node (node (node (lf 11074084997) (lf 8855355989767643299894) (lf 11074084997) (lf 11074084997)) (node (lf 12953575607) (lf 135249460641880) (lf 12953575607) (lf 12953575607)) (lf 7449731119) (lf 131956429316208)) (node (node (lf 14295670933) (lf 9298239994716249522262) (lf 14295670933) (lf 14295670933)) (node (lf 114912724082829) (lf 1153055657374416952) (lf 114912724082829) (lf 114912724082829)) (lf 1693418338862825528) (lf 131951596798030)) (node (node (lf 7046766629) (lf 140754334040102) (lf 7046766629) (lf 7046766629)) (lf 761931) (lf 3522875) (lf 131956428636200)) (node (node (lf 134702322458773) (lf 891802895300214820) (lf 134702322458773) (lf 134702322458773)) (lf 15906676901) (lf 94568939094056) (lf 954868685796442158))) (node (node (node (lf 11208351879) (lf 123158725656648) (lf 11208351879) (lf 11208351879)) (node (lf 1728707) (lf 9076897043945958047764) (lf 1728707) (lf 1728707)) (lf 141303419363537) (lf 954857689203769388)) (node (node (lf 101715094446217) (lf 17181925512) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080987069898653896) (lf 9003056051943247773766) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9445872513900345000124) (lf 94563234840616)) (node (node (lf 95119232770189) (lf 1130538759554515012) (lf 95119232770189) (lf 95119232770189)) (lf 15101305045) (lf 3490125) (lf 9297969755648862617644)) (node (node (lf 135802102669479) (lf 140750777024582) (lf 135802102669479) (lf 135802102669479)) (lf 15638257863) (lf 810742501865848876) (lf 8855392014166615818286))) (node (node (node (lf 13624254603) (lf 1135024766727454806) (lf 13624254603) (lf 13624254603)) (node (lf 98531217821732469624815622) (lf 1098968476817227812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852433461) (lf 918833290231250996)) (node (node (lf 1400995) (lf 138005219229814) (lf 1400995) (lf 1400995)) (node (lf 102762974708232082422267924) (lf 9076861061328427384936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3449251) (lf 123157382332456)) (node (node (lf 8781505959233624260750) (lf 17181925584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 140752589652176) (lf 3514795) (lf 900814488709169196)) (node (node (lf 101717107974297) (lf 114360216289316) (lf 101717107974297) (lf 101717107974297)) (lf 131957033582820) (lf 123158390014004) (lf 105565196501044)))) (node (node (node (node (lf 1204363) (lf 9298239976024551850036) (lf 1204363) (lf 1204363)) (node (lf 8389107765) (lf 1044942875219787844) (lf 8389107765) (lf 8389107765)) (lf 139104396091597) (lf 138551351337084)) (node (node (lf 1220629) (lf 1080987069562355788) (lf 1220629) (lf 1220629)) (node (lf 128106595131529) (lf 1044949475108126776) (lf 128106595131529) (lf 128106595131529)) (lf 135805122822326) (lf 109961363963976)) (node (node (lf 819750800901554310) (lf 1130534359360454692) (lf 819750800901554310) (lf 819750800901554310)) (lf 135804116066455) (lf 3457325) (lf 123158724673576)) (node (node (lf 93091568025198314593337380) (lf 140754334695542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7047258181) (lf 3359103) (lf 1008905284254859310))) (node (node (node (lf 13221601413) (lf 1008922876978036790) (lf 13221601413) (lf 13221601413)) (node (lf 141300197744825) (lf 1108015260235645036) (lf 141300197744825) (lf 141300197744825)) (lf 131957436268718) (lf 12886147112)) (node (node (lf 10256777044238822162438) (lf 137999716253732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 130305886822541) (lf 1098986069003272260) (lf 130305886822541) (lf 130305886822541)) (lf 2072827) (lf 1135023664531472468)) (node (node (lf 3154485291) (lf 138001058037816) (lf 3154485291) (lf 3154485291)) (lf 1810635) (lf 3195205) (lf 7379481350381815316524)) (node (node (lf 9002839869819446395028) (lf 1098969577671262246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003074085041038983332) (lf 100066497314856) (lf 1135012670891589678))) (node (node (node (lf 13356032135) (lf 963882483328925772) (lf 13356032135) (lf 13356032135)) (node (lf 97926681079912863791333380) (lf 7305739397988488773654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141303419314385) (lf 1135001674298916908)) (node (node (lf 101165338624136) (lf 138004279689320) (lf 101165338624136) (lf 101165338624136)) (node (lf 14295916691) (lf 1099005866386817128) (lf 14295916691) (lf 14295916691)) (lf 3129454) (lf 1135001672419213352)) (node (node (lf 1062952877763674276) (lf 1130531063107223622) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14832804045) (lf 3375445) (lf 7822239236948668891180)) (node (node (lf 135801968320663) (lf 127552476479576) (lf 135801968320663) (lf 135801968320663)) (lf 16040911015) (lf 1080958479508570156) (lf 9298122879135705120814))) (node (node (node (lf 11610988683) (lf 7822338331533634011208) (lf 11610988683) (lf 11610988683)) (node (lf 963880284776317062) (lf 1153055656032239652) (lf 963880284776317062) (lf 963880284776317062)) (lf 1135041812513980628) (lf 105565331324982)) (node (node (lf 88255274414891845003001860) (lf 138002669142036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 990909030104334484) (lf 1153052362329145452) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195157) (lf 963870381587218472)) (node (node (lf 925743) (lf 138005084799064) (lf 925743) (lf 925743)) (lf 1990885) (lf 3228009) (lf 8855337969871575646252)) (node (node (lf 101717040857240) (lf 1107967981235650582) (lf 101717040857240) (lf 101717040857240)) (lf 16040960235) (lf 900819991971561526) (lf 1080969475765698612)))) (node (node (node (node (lf 1597587) (lf 954868686333313078) (lf 1597587) (lf 1597587)) (node (lf 1581245) (lf 1098987170259959878) (lf 1581245) (lf 1581245)) (lf 9298240007368016167084) (lf 1080976071694614604)) (node (node (lf 10268876947) (lf 131956428636238) (lf 10268876947) (lf 10268876947)) (node (lf 1044945627757707400) (lf 1098979471933505592) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986815065) (lf 954875281389813836)) (node (node (lf 8486322024707295297670) (lf 1130504672680280102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1108003719927611542) (lf 3522869) (lf 123158993141800)) (node (node (lf 101716973740181) (lf 108861181722694) (lf 101716973740181) (lf 101716973740181)) (lf 7852564517) (lf 3473791) (lf 819750794927980590))) (node (node (node (lf 1105927) (lf 8855401025763917086774) (lf 1105927) (lf 1105927)) (node (lf 140750441922748) (lf 1108019658282156148) (lf 140750441922748) (lf 140750441922748)) (lf 62129856946281) (lf 15033630760)) (node (node (lf 118207768879239) (lf 138001997955142) (lf 118207768879239) (lf 118207768879239)) (node (lf 183625824460874) (lf 1098992671576195142) (lf 183625824460874) (lf 183625824460874)) (lf 1711436585663037532) (lf 131956428963952)) (node (node (lf 11745452171) (lf 1130538758749208632) (lf 11745452171) (lf 11745452171)) (lf 1728715) (lf 3162439) (lf 8855220876281263800364)) (node (node (lf 65424633159703) (lf 107761267048516) (lf 65424633159703) (lf 65424633159703)) (lf 7047274567) (lf 109962102112296) (lf 8855337970971087274030))) (node (node (node (lf 83572078723204) (lf 117660629778510) (lf 83572078723204) (lf 83572078723204)) (node (lf 8412670172896167502018) (lf 6789149506826970382372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443662515) (lf 918829991696367662)) (node (node (lf 14765490324) (lf 17181925516) (lf 14765490324) (lf 14765490324)) (node (lf 8929188018558074372242) (lf 1108019662711341172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224555201) (lf 954858784151683112)) (node (node (lf 96218744414351) (lf 1130538759688732742) (lf 96218744414351) (lf 96218744414351)) (lf 2072797) (lf 3424599) (lf 900825490133680172)) (node (node (lf 9076653869361651826838) (lf 1099005861554978920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1908841) (lf 105564794544174) (lf 864791196093300788))) (node (node (node (lf 13758734477) (lf 1008922878185996360) (lf 13758734477) (lf 13758734477)) (node (lf 1646665) (lf 8560181054193896308774) (lf 1646665) (lf 1646665)) (lf 1135041811574325428) (lf 123157517369398)) (node (node (lf 1026915284114751620) (lf 1130537656821645332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1098999269653250196) (lf 1153056760509939822) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3440927) (lf 109964048269352)) (node (node (lf 1369155862459154472) (lf 1130534363923857512) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 1990887) (lf 3252619) (lf 1008922876306948140)) (node (node (lf 1564861) (lf 1107975677817045028) (lf 1564861) (lf 1564861)) (lf 1941613) (lf 109964049014856) (lf 8855337974269622157364))))))
set_option maxRecDepth 524288 in
private def p17167 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1145d641b9849606e2136c04504d90d6e25b835a95a709245694b2984622ca2038c04f00e105160778144823703b408d411981da0462153c24d054d040e0758102820303ac08040ff81d603fa08bc0ed022d0986124826084cf092413343fd89760ff2267c4b7099d09ee125827a831703c40c542df849e0b7a07ec0eb01f9134e25b84d284c70924131425f8492097a0ebc05303ad0c5e1ec8316839b014c0e64b5780ae2d5a5b6c24916d92f5e159826297ab0b4c18c41a38346084a21cc02708712d8e0948b6297730f545b54bb1875a2ee258ec233163914c60258bb08a2b14c428a40b7826602da5e9c1c504252f461e98ba9165d2dd61e9848e96c703a40ae844316e9021e003808683af03b40eb8b62979f03b40e783db02312ec60768bb08ab3163c2ac4439848a0e5c21c4bcd848e2f3212cc24504b10436074810c844f089c1094baf87562eba5e6c30504dd2e9e0748ba6969f03b40e78b4e9797014413e4bc9872e0eec22183e897630f6c5d84bc587b6123a05bc44507d1023604680b6862b033c5e24311862a0c4218bc24b00aa0c5c13d49fd879e09e6125804d04f127be13f8062936327bc4d8804713f9026e04682e7004e026a5e3c1bd17592f1601680609787117424849ef93fa2e0c4f74bc181da2d3a17fc0c900c90bee17d833505fd09961248264977f0d6406e4bbd843e036a5ddc22f03b2080411c4bb587a20a5c5da4bb9849200dc5dc45138a2615125dcc2b704c50c461888344976f117c10941d383a60754109411d81da04725dac3a707e12ece1fb84209763073c08e4baf88ba132423b41418282084a5d6c0e9079204320e6c3d103992eae12383c7060609ba289c56d0a252ea61c2843a974f05740854321848a0e741728258863f0c7c19d832096cb015c5b24ba585a60c7221cc2e704b1077e124843883bb077410381de974700ac5c44ba1874a0fc22bdc0e90782010408644fb8af613ea0dcc05104f106de0dc8201036d2e7e1a78b9d86c20da25a7c057169d2e6e054835905f12e6614983a707d911fe3fc82190e8511ee075803501f9109e23f837708f5108e21383750845145e2be8516972f11b42378868972b13941b64b93812a00825c8c45d08f12e3e22e83b108f1072e0e581c704252e3611981d89417288c5054a2d86e60dd421a4a0b941628342528a0e9447288c25584a71459288e51484a91465288622e8b2e8883288c2208a20971701ac0414b8980d6020224bc4b709cd124e249837f092d2d6e1188b5a8b4708a40ab436f84920d3c1a8826686db0dbc199836c8a5f168c0fe85330a5d148e2c18522970f09241d8826706b20bcc06f4b858922123c0eb831a83a3074418d4b8380d602125c0c0ef027600825bfc23104712df6009838e84db0f24123826c95432df425384a515412df655684ab15d12dee1ea843296f3091c022826e96ef060c1094a9b893a126c54d457f81da0f5c1c745198afe14625bac3e9021610dc2b945978b2e16642ab4b73893225b25b8c13902c92b6649e818f11fd156e2c1855a8b0f0e3c25c8461068916061e583ee89df13bc2c04257848a095a29fc5870a7d03d607380f495ab086420484c489a3157c27f435b86b61342121c4b7099e134422e83ab071d0906075802f076606a40804069848607fc120406780d200140334ad38076098254cc01700220212037c06f055e02020e6c0ed039a047251dc3bb077a28ea54bc39901e901c6038815f01052a561d283ee946b06241094a2f945e2a5454b849f153128be5178ad309462b62517c4ab09422b52508cb71146a28bc2558a1096e32dc451484a114152dc6251849f141914a62bd852896df0b4c1a245898272055227bc58909ed2db61da803d04c514ee2b6853a8a0f1624283450b879e2daa276c4ed0a1509de125827696d7092c13c4b6987aa0f740b34b1581da2c525b2c24b16c92c5608e83d107ba0a7a2a9cb150aa52d9e1fb843296cb0f7413c4b6387b6047208fc0ed023d2d86160836896bf0d545834b5d84522c0a5adc13902d52c0e1ac8b0296b30d5c17b427d849609f25abc0ed07ba047a5aac21f047d2d4e110823e89f315ec27c451f88ba11da279c4f30a3d2d4625b84d08a6f162429b4b4f87ba0472278c4f10aa515762ae85990b1515862b785608abf13bc2af4b4d86ba2d2e10f80e0969314ec2b68508968f08745914b458a6e16242b14b0986ba2c225a0c35f16812d0e29b85890ae92d0611680e0967f11b410b84c296730b14160835116712cf610f823896770fdc20f4b3996722c243bb81790e312ce60be817b16121b2a59bc13902cd2cd61e683ec87eb0dcc24843f387e60dcc1fa4b3386fe0e142194b3186e60dd42194b2f87a61242596c4d516572c2c2c54b29843a08e2593c1f30ae12c9607780f104252c8e09c8158964309341278344963f0c9416882ec963b060c58dc1390446084a58cc225014e037a58bc1810385143605580d688730ec413244378b0e1432045c43706fa10e2044c089001e022a58ac57d0b3d2c4e21584d696230b4c17c458d8b1e1632587c04701092c362d085018ade1402585c5990b2d13d62cb859f09ea13c42c58553098a0cbc15f4571843608e21b8c3710ae6161c2b84b0980fe2c1e11480e0960b0e141ba822d06be037c58184d3014e11f2581c0a901bd) (q (ReplayFast.packedGroup 6 0x20b45fc84408d2f1f043c987b90f36140e5fc852c8883220443d87ff11160d2459f4385843a1a5426f84e11612140c11c822f088221dc20e838506fa12441f6869690ef0ddc1b983a310ed110634a8b09043a15542818b0306aa037c05384e109be109c0458089047208bc43e84e10596110243ec08b11021ffc416888b10fa11c40f28aaa90ef124434bc2cb145d140e57d80890d2a13840458b090596137c2aa8355043a037c053809f014a07c411b8369067a0d8434b887714be084c09a84410ffe2214416887d042e140a52fc20d0316297c0ab487782a2084c0c58377174d1a562aa8355043a037c11f80690462033c34a46978f8205d438d4695811226a233cc46b08da1fea31cc4c10986100c1a588768aab155434d817d0c71155610e86991612138434a823f0d2e08c411782a50cba303433c455188322d42297cc0717b514b61a58b3e8a0712240c0852e861310bc15f85510aaa13c429685030b3e039418484d8981b12142178c0c98270a942a94c11885e135a2a9c4d70aa60afa607c34b08d6130a606c2bf0aa61362605c0af01bd302659584c2980f12c4602c4ef0b392fe65958bda8acf159c2d0452f8a5e136243ec87d085e1efa5fbc231047d2f8e5f1851a97eb0d545ee4beb891213525f1cb0b17b7121426a4bc786c20daa5dcc485165a2cfa2cac3d904f1153e2a78594976b08bc5aa4ba7870a10722b8c22f03da15c25ccc71903d21ffa5a1c03901f92bee1aa8b4a95f30d540704af5845e07c411e4aef875200bc07f457d852215f206cc0d90689089e23e84770306089a048c09103152b9e0288bb895bb0bac5f14ad1831a03da55ec38508f92aa601a80fe93c70ed44f1444d889a2e624c5c03913150bce019824905e6008403c8266835f00e41d981af02012a0e01b826094e70ed401e826694bf0ddc0804375870a0dd423e49e3807a0992012c02513c529361d382930a6528de01d8bc68a6700dc2994331855a1534198498b8752142e0d38100873f06441cf405580aa142a1cfc39f01ed168e1ee811a810f021c03045838056018a2bcc25716860fa22a2c027031e03da086c041037a043229ec3b302011416199831c89db02ec04a4065809203340324163875203fa0afc5070aea0fa2085c33b06d100960b18ae70216057c568858315de0124012827f0502018456e8abd01920e9c1328533177d0096573810b02be2b442bc858315de29cc01283a1131500962c18aef14e615140248025146e14f455e808f0052293427689f2804b160c5778a730a8a06342d180c9019a29340db8025074a03dc2828509086e14ec57d89f3157a0a5c5da8a5f15062bd452ec04507922e9a4f9c2e704b1168e024805e8a7b15140248a37157a00a44f984ed8a7a13b407b805f019203342d14a37852e0e9c5fc8adc9317262c55e49f38052096417082e7149a0324058498b80922fda2d1caa9031e29322c1c1630b0515e60858ae7005e15e4577858389562ff45544579805e042c024806305322b722a2c04913161514539802f17fa2aa40998127180d15160978121025a2bbc54181cd1551057e0af8163805627ca0afc10b15ce058c0248061019a2aa45fa80490a15042e51b89f300562974573804700c6017c13f815f150601040b18ad1060a0f2413785410a8e14dc28a8beb1552033c5268b8b02b6042c090858314e62bbc120829715f22f6c55e415f808e27cc015806302be2b440b1c28f15b9057e023816315ea27cc015806304fe01ac52e8ae7131609a40218305078609bc18f85410a8a14dc2bc8c0915de0a5c60283d1157a29cc08d83a10052095c0af82a90b460202604caf5008e0f7c22185830e562d8c22c8c011579297e1e58a5e8b0704cc0978582980f2bbc5418c0587a20ea458ec11d0236040458e80fe98070ed40804c0180620a540314bff876a03fa5fec049019a017a5fdc02f01f92fe629989f297ef00c414b806297eb12ac57746f783c607740de86f694e3029c112835d01bd160e5398aa90482129457c416382c6160a528ca51060a29c216ec2dd08c602525e6c04317990fe60f88238828b05441fc814497e7060c0d84bf187b6046a265c4cb084d2fbe179826697db0df420e414580da05125f5c12704a91606598858097d30e8c1f74be7869e0bda5f2c35905ed2f8e1ce825897c307fc0f04bdf879a0fc25eec21f01bd2f6e013832094e30c2c5384a5194a20c0c5294a658f3602d43dd4a5f88960fb22c7c58f14ca04a452f4bd986ba03725ebc2f7067e0aea531ca6b14d212ac5314bc785e6077a5d6c04d04ed15f6026857c970b2d8c1cb80270aea14dc12c4b63872e0fa2582c51317592a6e1188b3c952f2ccc5ba4a6189c201a22ccc35501b9163e099812714c1160e1eb811a84f70f7413d457d879e09ea2b7c3db170915b60238b6a8ad70f045b140b7872602da2b4c4bb160914ce1248bd684ab01145e3424589322a6a073c0e7152d03de07380f6821f091412a40e981d2043a084c0e9021109be123826e821703a40854439850e10e2293c5330a4d140e29985028acf15bc2b3454f8ade153a2a2c56d0a8915362be854c8a3b160c28e452d8b1e14b2295c58f0a55152e2c7854a8acb16642b245218b321482198c569066115962b283308acf15ac198452d8ace0cc20fec52d03f914ae29581fc975b) (ReplayFast.packedGroup 6 0x21925ffc34d0812155c2c9854d055a21825f7c16717de05aa5f1c0df17c603825f7c04f02392f8e0198080977f038406f803317112ece3d981750e112df61118b7c974f00dc1334b9988c20e3a5c6c25b05710bee12d82fa96fb055c0cec19d042501fe114807f02b12a861128aa08fd7100c3f54b53814e08940714b49844a037a179c3b105e5144e1e48512829308540a4425f8762097a578c2d30dfd27ce01389f294bf013452f4add804e2b72263c219098d2a861ac8c0a953f2a8424c84a1093e2a7a56ac21f160529961d78a6494ab0ec452a4abd807a2ffa0e0c2210381159e1af856684f7015c13d477581c21efc04040ad815a038a12fc25f06ba1dd2428c22910a12aae26e8b528f37059c0b5806b0f35299601a81530205297e147858294ab00ec5f74a53852e27f2289cbcd0a260432517c397050e15aa12bc3a10052095a07ac029074203d2502c01516f9095e12b8b4901e915161d0854491170aa41cb825691130a24442c2b116d903fe01a80fe9107030406940ff875e054c07f4881834e0be22d1c0570b451ff61d68031052a1ff2429c15508452136022856a908f0fdc2bf47ff839e12423fec2b104c5104e1e8811a82bf04bc0af80e68817102c209838e8fc303bc07681648f7f2d04019851a8f7b0b4c17b4475827e05aa239c47308ea0e3a3c9c37f06e611f23bbc3eb04e20a6a3bac3b1146e099403e80e28ebf11245d94567845a133a2adc35f0ab5146e1af851a82db0d7c2b3416982da08240b4475181522efa388c22510991bfe05482f68d2f02fc06a464b86aa2c622b3c0a70a35148624182d1054a0d242b384d48a3708b406f41c7845a2d0415a835a826b04d40e3875f02f21bfa26cc4e506d5070e0c081c2826b087c09a444188da11bc441423d8a42146a0e0c353108d04d632581c7047a1dd41aa80df088207c40f180a7012e2c0c09a84e117ee0dac1b68361058a070442986db0e1e1c5438881fd86920c220e0c1c70c9608f43ba8b0306aa037c04b80a70882078c0f8813509c22fdc1b680a515f60b14040800f022e2e241b583610926032c0e081790ea10706242879314ca041c50241358eee1c6444087ff105a0854237819b090a060428d851d03fa2c2c2908135026e13640e087bf08520414118816688830d5406f80a716062984034823907f21c645cc87ff09be08c441684410d2d1dd610f87e10eea1ff411887bc90570f6c08c47fd87f208e459381e30ffa0854444882b0e2e11b40c080f317c6065a3f0c775110e13741108bf70f7b1ef40b887168ef3027c3b9c2db012908f60e3823d02f61dd23b8c22109be2bd211ec1c70c9605ec11e476f84422d423a2c22109be08fa39bc35506d508f610f8b0306aa037c3b880a70e8a1dbc57a823d0ea208c439b842d0d322f1c3b9469989121a623b7c4df0ef214b42c58b0b16261dba11ecaf5047a1d440f186cb08de1f8243fc21f07f121e61f18af090a72c0c38942ed85da1642279c4f30969066e10a80f303d2066a27ac42b09ea2c4a426c0a701b5212e1d780fe909308c4593465d87562af4210464b838e192c32e484789be2d423f5c34d0989192e0bd864a8f77118c048469b8962301426a4699816a136458680e48cbb071c34c821f0c961a6c2708bf702e619723c9c7930e6e1dcc083848914a91e4e3f581070f261eec57d80f3091211ec52947eb94aa05c424487ba8c03137403445ff87660ebc26944c788120d34263455b845a2d422abc34d15a907ee1168b02829307ec0a48196855b0a9415644f389e61612176c55b05d910560888b8c881b1054206838e87f308bc1fc4551845e08fa1c2c18103ca13fa0e3c385038e1a144278b5d10962c2411486010bfe0d5442880df012e029c3f5855110a611c42ab884d017e035402386ff084e07a45074557908e0b442388349064a0bb442485568aa308a41aa80df012e2c244238b5d10960d242a888790f8221342cbc2d1064a120c176859709a921262b282a5109108ae115855090fb2c2c589487b875a099243ccb5d01be212c053846f0fd521461aa88508fc30f8c3f0485196be037c0198077013e00822aac18109fd071e1c281c710a21a1227fc2170aa9070e05a848701ca070c29184fe8aa30d4c2a848778762098a428c2290376213c1aa80df014e07d23f0c48509aa301425741c7870a1bfc0e3817d10a1071e1c2884f16be01ec03b85ff0c021a14114835501be027c010881903de1fac5ae884b08de032c06786ff0aa2109c0ba88cb13b2269c3d4832500a204e4119884d0426071c18f47c186c20b2c1b447b985ae02522a8c4db0aa11bae24184d48d2b05541d781008aab066428e859109850e162aa838502fa1c5a33cc21d17ed17de169831a8aab0e142fb855486130a9418445f9820e07022fbc21d110e2c0c584887f10f20d242fb84dd111217e411c822f10562f6c2cd85a10b1a140429680e50ffa02cc31cc0a701a517e60f881f310562ee43fe45f795ea08fc034882b0462078c0f987bd0ffa1c5c220c181090a041c0e085230b3a2f6a1c2c555043a2c0c5848afb06aa037c052809f00ee029c34a84df09c20e1459481e303e211042fb817d0e3517de33c85f70b3616742c684ef0c72085c3f086eb090a0f8c25745f7846204e426b8bdb085217e42fb8b5b02ce1e6e02780208883))) (q (q (ReplayFast.packedGroup 6 0x95658480f911122af465840f9911200bc07c8c67007a0954653895684ab03e401e802f18ce331402388e7050607ae140897081f303e413f806681f33314023888911d233140c68049009603e41428881124a04ac4828255037a144429481ea9103222413f83390682329c65789e30482220207cccc5008e0cf4024804b11120d0407c88ed06170f341918cc711c2238c47288ef024e0c2c37b4cc78672262c5a440f98416084466280470096059400a84bb097203ac1c780f9164e1b22662c02f13dd330e4a289630502254a444c27f19222222498c4a1093224c440a894c931f12644c74889998622f413f88c1157a0ed41088205111214ca661ccc304fe0a1c64888c2998731bc462827f192131be07583a918dd327e49e84a5126d312625d84b90496327a0a9c4bb096e31240a988b29983128c4b84bc589722f1261fc4b9187d32fe2528954997b257424c895e902b12e425b81a9102932ee25d821104160f54573816508752c1625c848f09220c040dd8b049973120c4cb4b05960a0f2265bc457119d31be25d84b9049631ba4a7c4bb06860cf419c894f1286092c27e4cb5897212dc23b4cb3840a082c25b823909c932c646188bd050222fa60cc4b9183132ae6558962995f24dc1428932995b0c745d64cab850e2512651c96d094224d249fc93f194532a64a982831289328e6518936994f329c1418285128d329e4aa828712852dee25589548a6714cc0ac4b638942127c49b493b897612e40758249076a0e3a05bc4bb016e247c49883c117922d8c49d843d16f502de12584bb068612e419e833901d602dc27e838f07aa329c250894e994f2f242508990994b261c5e4894a816f0ebc1d980b70782129c49540b7816e129c4c4493f8956127c49f4ca3894225e23fec9730ffa258a647c397072a253262ec9e3058229ca615c22118552de60258c8e8343068404849cf83523172289c1230a250bfe024802d05fd27164e289ce85d30ba437649c593b60a044e243c987922de2626c3610bed1b5e20386d69857137c2674a2b844213741ad42ed8a5a11c417646ff86b21bfa3cdcc4d0f351bde05986f6833b069c615819c940706cc51b81b0830b280c0ae8a2a814302840c24ca18762099a11ac2350425327e1ee838e974f0adc5d349c983ae0c6200bc9bf1392275a004c0170012020264cc0eb193132761af84d29937093c1c5838109220c6264cc0ef02ad325e4df89c98506272264ac3af0849061616d818499270d7c5a0806b0ee913b61bd8389084906160c284ec974f0eb45d34b93819e03345c94c91809a323e0178062834b00bc60b419d834a0672646c1730f611b26646817502e61b22646c73502f21b62645c37f06e611da610c0eb01e20e341bd8c20950f02d4072423d87160de423e4199847a0662083c107150d131659584c4991302f408881dc990f11ec5a180da838b084c0e28164990b02a40714c75960611f240ac3b308f1161e2c38c751029161e236858695e30d64578400780f6029406d4005800e00140424b99805e017a590cb2117320d12641c18b0425118e231818a983f307c61a4c8181e61c2206ec35d014a037260fcc1f188d31fe0f8806898fb02fc02380d4983f19e460f41b5840e06d2056c359045201ec056458788d62022295c0110161130620284c081bb01f406e447596821efc3ba8b8908e913f61ec8586826f13f409b82150a55130623684c080ff106c03f42bf885e0afa5d4c37f175131ee28d87bf0161312e00c8013189531e61d8847c98ef006400980828963121c19284b096b32d645c782f898eb11bc4534c7388be11e2232c46505b6062a44fc7f503ca208a0cbc181032d0afe15282be8f97227c3ec842b0f95227e216889e98e3087411f4c6f879e0e3a636c45d0f261242635c15718d300d4633c3a90201319659586ea98070e941f7837f08f100f601e8c0298c70e9423c4c618012004402f4c5f82b2055c62ec0350a79309e147831a983f307c61349e1890a2782555c231155505ae06380d0809f05ac0b3804f1705316e00780050101316611280a7036a1c4210dc21b16fd315e15a842298ab1da40bd8870989f313c3b44c5382ce05a409f8b0e98a3096c5ac458590c2153c42c45278a4e1612627c1790e11313607780ed02cd312e04287e098930ebc20f41418976050261ecc3d02d1311e62386d302f61cba623c17902fa1e22622c16b02ca0f5c08e4b6f86ae2dba0d5c1ab0acd2aa622e83f508ed06d60da8aa9036106d60d883b30369310e3d98c4182e61da261fc3d909210c3e24382d1064a02d41874c3d87b6124261dc34106720bda61cc6e302f21cf20d5c1ab0a3530de023804b02c930d6384817d10e1105605e84149867099c539803702a930c626e8c2f8832156a5f8c3cd17e21242616c1750df130ae19c8b4893c3120c41e49b9937204a44f04c2983060762613c6e302fa1f62257c485095d30962c58b0b17d5308e45d81331189308623b81b2983f05dc60ec1750e5d306e015806098330f342484bf186ee0fba44fc42f113d2d5e0258bf09057012c08e411790562d5c08b8053063d0d6e20b835a813b0cd418d4099817e09cc18f4003813a000c04c4c17808e018a60ac0d701a601240314c0d85a62e6a2a7c5570a9e0d3420482ac98170fdc0ab462d8c5a18bc1c74c059542) (ReplayFast.packedGroup 6 0x2dc49a81a912d6129424d809a816f128c255809b92da0f344b2402f80020ed455e8211040a026c000802f007a06a414a88bb00020a4c14a80b70956231205bc001157a02dc0008b6d052a230a05bc211040a0acc1588158805f00041da8339096e0d04017850b05f2278c62e8a73058602dc271897a816f000401783b50a160ce41a082f918ba278c14a829314e60b0c46284b7094a138c4ca402f800202dc149802f193e24e2017c001016e0a4c01784a701d225da017c02f130102de0008205076a2af4108809b910a14ca017c4a912e1008e0948133123d000604d81a50002008c0a98956804731bc45f82990045000600081a5013600bc05b8b7b126502de25d80b6805f12ec01780b7816e23241ea8433089e233a017c815013632fc4ae4023805e305c4744001834a03fc05b88bd034a03fc011839301f2043c45989cf1196000429b85751792030c24c826d1199000607c88c30642126400088cd0ad62d3c45c410f848203e41ef8c23179215dc28c85750a6e069407f83bb004610fc1c98339096e0d040878b85034e22d40d782f50e4e10240bf424181f20f7c6118bc90aea14dc461843905ca22d40d788ca834f056c0ae85a3117103fe04d80f9128603fc5e485750a6e22fc04d8943034e25541208439035e23d2120c9551286081410583390682257417a823905ca1c120d3c09b128603e419c83410482257456e88f505ea239207fc09b026604a44998921034e22fa011c09b004603fc4ac41a78a62090465e40ff81fe234a011cc6f004625f407f88d682a702dc4624023849612ec25c80eb00460f541c78433075e113c4c640fb96ca32ea011c0eb0046030c62483af16ca0a3c46340c3825222e405bc28f1921008e06180b701f603e45e485750a6e008c4638a5f11b1008e07c884b034e008c44540c3813603ac4a583af1262253a05bc24b01f212ec1a1833d067203ac0618ca517920ebc62484fd016e264440a898e8187030c07dc98701fe236a061c5750a6e03e422180c30e320a3c0a989730872129429440c3849612ec1a184b9067a0ce407580c307b213f420683b3131212944b940c384aa092c10884b9040a0cf4105834101d6168c1ee8bc100ae312420680fb04fa05643cd80c30639095610882050416059c12a845502b2297c463425581f224bc0ae86db051e233a0d2c09b12a631bc4b281a50136254c6378965049612ec1a1833d067203ac1d984fd102a328a0d3c4bb096e32520d2c96b094a258a04dc09b034a069c4b2825512d604cc09488c1126a248c2988b7284ab04cc46082411269069e04d88d518d223040d388ea848f12ec108820b0866022c1eb8164834f011c19c8b191731069604d8945048e0ea40d381a5012e026c15c80f901d6095461d8cb484ab025c25d84b9067212dc1a082fd12d60a7417583050e4e1704201838f07d61c92123c1a7034a025c04d82b901f20ce425b8341048e0ecc17e8965077e25ac17587270e3a100c5c24247813625941df81a7034a026c07c84b9096e111412341a7834a026c15c80f9097612e425b8967075e107421e81a712ca0efc123cb8505c20bac23b896a834b0ce41a081a5035e0bd40d2809b04aa23540d7809b12d60e7415c80f90976084425c820b096e03ac07f8967048e0ea44c5829d06e2172c1c783d10796248c0b3896902ba1b9a1b8c4bb097225bc65983eb071e11ac2e0429d896e1c4c235871a848f09a412384b712ca0a741df84450e2616f438d870f07d211a4200837084ab09540d243058e4211ac38e42558072238c04d81af12d624d42548962834f11444b741a5813623da074c4a50ffd026e0d2830512920ee4134809b053e03e419c84b70682095417a8981088212a4172849b0ff624e44c181a701d10c1604d83b9094a0954465409b84aa0ee40d2833906820bd429589491302026c254893881370b941ce826901f20cf425b834111ca23ec4f9853909f2220418d8907060a026c23688a2910300bc5fe452b87720d0419c82f5005e03e41df8c8f0a5625344408bcd12122ff429587ff0771220607c85410a6e27cc47f88e50fff12ac49e452b894a0ee629588e10772129c49b43b9834a25c2136c4b907b61ffa074c94911f62b7429a84370a7e22041dc83db07a6249c4bf8045079209b418080e90925220625c848f09220c040e783c9124d14ae44081a504d203e425c833d068225c44a38979077e20544bb852b11ce23e42858373091e074424848e784d212e41a0833d0ade24940228add0a6a10dc29f826d07920c0454b849312ea03a60dd842f01d114ae4b888ef1186251c07c8339068200bc120853105ea25dc49288e711f20c540d380cf0a55239e21e88e691df10f44a3897101f20ce41a0829f048214c417a8977124a239447c88e785d604a45c248e5805e238e0d380cf18c202c2440c1a504d2238c472897111020a7a472c0f90269238e0d28b6312e123864bb825587660952444c4b709c5220612088808a1700e42854881893225da315c62b02fa170a294c8fd035e2622185c15d0db5069629483a904d212ec25c833d068200bc14c8c67034a018c0248b7906162812294c3a9196e14a446583ef079a230c24d88cc8a530ea412ac4b9096e06bc61d847681f309fc44480f904aa2db465842b986860ce415d80ff0571144645f82851185)) (q (ReplayFast.packedGroup 6 0xfca02ac9fd11810116021804500aa0d0419e831900020844102820b07e6112c228845702ce055c4918065010a02340ae86db0dba09ac370408d8002245c0a58986810b000409089b080cb000403281211226245c48d830302ba1cea032c6cf0d9609ac3684055924200044888211040a082c1f9844b08a204840b3895b02ae25640ae814b0d89011619e83410615010e000891d00aa25841838985010a043c480804312a20e844bd828113e614d429f83b9125e01141e48bab060207344cb4043801a01544b08307130a021411d83a717be265c1e3810f120212ec25c833d068225ec18c830304de010c30d8543071e13ec1e8892f008a233c0188065121606fc046430b983207440e64085810a09be02a896107ae25ea0e6c4b9079a123a042c1cd060202144978bc5197102161838985039a09bc4c983cb060212e4042426f88520414108820b02ce0c2a0e6c307130a01544b0823b0e2a0ecc4c983c30086151c28a81cd14ba24ba0e6c33d06820c8a021c3c904de24bc02181cd12150ece0068715060e261402a89610476000448e84bb09720cf425b8341079616fc38d8ba1071e26541c883a712a20ecc2a083c9125e0c8e0e6826d06450ece01485370a0e026c23880f6860f25ec209823b04da24bc02a8961060e264c4bd8285000224741cc884c860f01544b0897b09720cf41a08307125e15bc209897a860f104c000891d024a0a141d9405592f60efc4cb833d0416083c1a083d512a20154485831d060e09ec49781e1037e20a414389850afa233a02ac3bf132e127c02a898487ab0efc1ea83cf0801104e24f8996880310044cb43d5877e265c1ea8401893e26121eac4bb09720e9c5028b6a877f0f6413c88ce847708ec49783b996ca25ec4b08135001a03b425d84b9050a0a044c2895107a20e9c1c7423b92f6000448e89410476242c1dc896107ae144a1dcc20b041e04140ec8c3f121604144bd8001123a2504096833d0682265c18e83070ded08ee4bd894104760c5c1df423b928225ec0828205041608ec108896107aa0ee44c9816702ba1ea41ebc285050225bc4c28951149a237a1eac97b12820efe25189968773000448e812d07a62c141e98285050225bc4c2844d12a10ece1e98b04821f000448e810f025a2502087c001123a0484467810f125d0e4e16982f480bf2e9c63c84d2801b017c006438b88d60d2c2cb4387885621e21c0c46b0b2d0df61188b3686f32bf40ae8a8486e3163c096812f024229ea190c0cd063d0bf62178552859b00040a589b0803f084400f424d845e1d12125c1f114c1069e0d3841c84932cac2ab423d83e22ca20a8c397005204bc2bc411f8432041e26284d6803f00040ab401b800208441028156802b105c2ad400d8c22006c60f8015001a2d0200ac0150702184410f85ad00362bd45fb811f0bf62b543118631064211ac08385c6803718442d68ad50c46006c26e863108d60c8410f824907020e2c1fc85fb0922121452780a713ce033c125401b8c2216b456a8623070e0de417e801b0c620c8420e824d0599006e30885ad15aa188c10f8381003e0e2c00d84b706be2d040b687750bde08f423784d307f205442fd8491031612140f28213046e2ab217ec62f16120bf2190c379071611e45508476859b11ac1668ada862b000458e430586be08b42ad835b08321dd217ec17b0ba90b9626e825588321dba006c00d003628ac26e8c2f0101092612485ac849f08b4071410797ee041c2f2424b8c620de41c585ef08f211b40f28aac8493025c308821f01be0ccc28d824f04921bfc1fc862306f2092c1c58477193617ec1c0838b049218a424a8325090e2ba452582eb157105fe0c181ed045e0762042c48f1971017e1aa805f04aa0b1c1b6836906c205fc27080150036021430682b98906289214dcb5d08f9017e02f838106f20fba0d3cb09083d06961b0831880bf09540d2805f070e0de4125824905360b0415c841d0c2a181430c84030c0e0e1c1c0843308562bdc4c381a68573069402f861500be181c21581a5070e0924125829b070210cc25b80150036069c0428a3c834b09541258249058e0a6a02fc05f034a01a214ec2a5035310ac2a941a580be06940d482390416069a0d4c205034d06960d2824b049206a202fc1a50496092402f81a9853604d202fc24b002a00341248255053e0b1c02f81e303e607c406680cf03520ae4249829d0b72170c0e185b4853b00541c0811d06f20034080824b053a18ac19282e514a229a2172c12f02422a0215cc24b049e0ac61b0831a853b05f43124255834a04d20e4c23116e106a6124824f17cd0696006801513de06940d481c908ae095412582490483090413ec281050a27020d2c1a513a109561258249002d09361c3838106f20e2c316861d080618c20d4c249049609fc1c083790352325c1f689d683530de41c0827f0496093414081a8849b0de41c0827f049226fc12589bb050a0fb44e0424193760a1c4e541c9849609244e241a9850e0fb44e541a7849a093c1b18365068906961258249137a0a044e3417f87020e2c247415383922f4a099c37306fa1082087c04b062903fe58a8233082503e610f8bf681d3128456440c380d208e411084e2816f02dc39783e10e2d02de1f183e7110d026e0148258805f0d4c6154001805e258c000893b007a) (ReplayFast.packedGroup 6 0x6c40d9837b071a026c03382310c020c5c0bb817b0b99026e0578476810712141bc4013802605cc0ba85ae8027019c11880130032020c2e685db045e08c42ee8383071a03ac248848513fe03cc2d84085885e1a62040c15d140d019e1bd800b071a006413684b7067208141a1806708f203bc073823f09c6008c21e814b04f6021404d815101010216033826d096e0dec1c6847901de081411f80e709c610f40a58389010a04a4170415185862e320a5c02304fe12dc1c480ed01d62464495814b11ba2624276808505520adc4c0894d07820542073c26d040a08fc077806706f609b425b838909c2008c20f827f037e0aec59c80e6837f0dec1c684b708f226240bd835a81df03ac033837b071a09b425b847905da2464076892b024216ba033c26d040a08e41c781ed037e09b41c6838309220dec1f780ed01d6019c49781211239019e25b838906f603b407780eb0896019c0b3839b122e243448d815d090a17721cdc0ed024224b44948485029617421c7c26d025215c41c1838d092216dc24281bf127e260a0dfc1f30b4904a607680eb025206fc48a42bb857618cc203862085771024202861e84f70aec236827a86630cc44d9436781de03c410e821286b717c42368632866304844db432387120dec5848229083a326218bc5d702e6179a185c00b003208ac1ad8080860f0b041b3430386920a9419842ff85820db2166c4b705990bb62e7846d0bb10b862d9846d0b910b361168b24857717cc237862684f711ac2f6426f845e09b610f8b2482df08cc0b7425784ae2a7424d8aa684af12742518ae4803f0004108801f02aa111c0064247816a07942438b16822b04540b440fd81fa2092121c46f0b2d03f642083550d02087c06f809715aa20e412b84df108a0d2c32587e708e2165c41f836101fa090c12342578d0201a456a883904da033c12b89da84db087c06f83551081095e1928841047620fa123cb09105d03f6340818d10720d541b5875b06d2090c41782c101ba20b441284df108a109c37d80fd08e20ca40798a6e84870d541b58833054a090c3ad854f108a137c41242438bfa073412182fd0f49090e0088b5f00f604e42a98429104a08c4006423b86c21cda02ec05d00b600820f5c3d316a20fdc04341db806e2e9c13383b109a50036006879a83b3003442341cd801a21420dcc00d08190656006840a83270034239415f801a2e02087c00d0afd021e006824280c300341c74021801a0082022c4e3183d010e1a582ec8047008c0308045008612e419e83410ade24fa021cb65004701840228023117612ac4614023808a0184021815f021e0bfc01182050002083c02281b1041608e404386e8821f082c10282390046083c0ec86f30326043c49a4193821e248c0de8902821f000410882050416113c22a816702ae1b22043c10f010d06462ca831a82bf01146598042821f12e419c84b7068211e421383b105ed03ee2138b8f05ed023604680fb0e8e100c3a640fb88121014400408d90061d3c203881680c3018402180450416081411c833d067212dc272849708ae0da2043c001010e243c48c819311e1021e56c8191032a23ca042c3a300cf114420f4061808a019c4a480610269019e0008915127204b4102820f010a280c0334085800224540c8818f130228dc47d406180c207ac4ab40678002245404686c7029603ea030c20b041e019c5b2806103b5019e5e080611306330449c40618972082c107831707b207642484045808a0184033808512ae2314476804712e204d41408c01129102160338045118a23b419e834103720f645d6831d019a021404340fb91ae2ec44be406782be010c030806701f60734108820b02ce04a4000820511722324221815d0dca11540ab810f0d89073619e83410b2a07340668cac839b013410283390399021e026808682bf010c030815f026a019c094824704ae0a1413782110416059c14281291186249411d826d12e909be25c833d068209bc4bc425789720cf41a0895f04ae09be59781d116e9095e12b89210422082c0b3895b04db0574362415f826a057c24f895484af000448884b702962564469845518ad08ee0008913029608ea123c08d194d08ee3fe8ca682bf0a1424c82050672329c4bb8a3701bd04a6000812f02522432033c06100ce2d94288813480cf08ec033815f194e04d2033c0cd00cd08ee0258c00839b306c07041bf825e048449340619182018402388ea80c30184460803100c5057e19e83410a620c7413d410f800222dc0a588c681cf0b344b3409b800223440a588d8811b0004108820502aa2ec400f40858422082c573816707ba15b2030c04512ca02140218001097612dc4d8894500520e84097806112d20eec221808d19562f240a88575055214dc2838425013603dc1d582e1088225aa046c001136204bc4a28029028e039c283857519562f22030c945000226c422388c1011a12ec10584b7011601841bd87e1167610745738147055232a412b408d800208441a18205067212dc15d885280c30234123800d0056083c1a0806b17260182046c047048d02164a28967011a02141de83c112da09b4491408d808a2592042ccab000226c402ac445073600a40a5815e808b003402283d100860fcc22b8b65097212ec076838f074e330c09a40458086011402a806588ae)))) (q (q (q (ReplayFast.packedGroup 6 0x5040874393846204e46228b5b00220e4a1d7c159075e05521e5c023042504ee1a08465042501d609d807487930a1c4de43c788aa1ddc0d843c3879e0c7a071c22900f6057c05280e2877302fc05d83b8877f103c1ba80ec877b09cc14f43bb972e1fe423587f0877301ec5a043ad875a2bc21d9c3350a090bc63de8b8f05e10eb643b8c0c874b0dcc1e68267053d00f6633803d053d0e8e03b8337817e0cda03dc07700f50e3e05f831b009a0342191c56701da106427541e783ce17e20a9c32302a50e0e04f8382866f02ec01042e580ee0552171c0bb013e034a11fc02100161a5a03ac07700ea0cdc58340e785560b7c1af823f05560b942b382df06be1dbc0738ad51632307c1718363838e1972171c2df05ca19e417142e585ca0aac16f84dd06c50b9616f80e710fe0aac16f80e70f7e146c04f835f1696137426f8b19044212dc17282310272084c1c1c00d06af2ccc04842e5915605dc3e9423f85ca2aac1ab41f78aa207da073c2ab05be08841c1823f00d208bc073438385560b7c26f86b886b71aec21586aa85db136c00a42df855621ac1d2822b06b501ee03d80208127118404982de85570aac176878702f21cb2176c2ed05560e0c11883a304da0e3a1d1c2ab11590e3e457817d0e590e0e3eb81750e590bb643782ab85560bb41ad8357062e0bb41b1435b8e0e05e43b342ed85560e0c176835b046209b45948849027208741fc8ad515f62fd41c2838f084e027c067800d11960e8a1c9cb3303150d6e17682e307060aac53081f315aa2fd41c78427019e0d6a176c2ed055604e41c18b0916ba2d7c1c982ab0706192c3f98b3f0b162c2c5ed84d7104210a4119804e874b1c1c0be886c86b702244d342ab85560d6a1b1c3630da205ec395436382fa05e43c242e385c61b840be87d485c705dc0ba872a855722741c1886b1612224c152887f107a2b54450839306c61f4c594884903c6203c1c7852d0302162c2c984ff0aca153417182aa86c72c2415f889285db32343d882ed0ecd0d461a88363058209ea1d1cb3319050e6e214804e87270d2c1a6888c84a7094c155438f88da11ac40340078452001a1c6c07d16990e2609c844f08aa2fbc0ab837302010e16052807b17790e0e1bc86bc86f712e451a43798d721a341bc837b062e1aec58486510432101427a86aa86f70de434686b90d420dec118826d0d56153c328437b8d761a8415686aa86f3199435582bf0d422c240b9865085eb0a4c17a42ad88060d34156887d0a910d9e5418ad30b310bb6584885710be0afe17682be86b71e0c0bc872886af0d5c39d81790dc10d5e0b981750da1066e1f1819b03d213ca0f0c1b103c10cb65fc8c0e8647006c08981b0862f138407c42ef879a0b8618383ee859b0acc166425f845a0bbc12f82e101350c2e05f830a861b016c185cb4100fb01e403e8020860f0e941d180ec85e700dc5c340ab858602aa178c35916210bbe01d8a3710f603b2176c4f10b3e3042170cba701d90b5e2748c1e859b08b41af81db013600ec52a8267075a03b20e3c1c706d90aee1938194856f0f8425642a986a20b141b442a386a6137c1b5429b86a22ce41b4427b80460d12137c35309b60daa136c4e118e1096e1638b9c84ab0b040a5424f80f201f40268020842b0d4418341ed86a22d820f5c1bd14f906560ca855f0b3a1baa0cec2ef065a0bc20a7c14f0339078609c8201030e055c5918035004106561968483061902ae12d835701521bfc0558bd705ae0b540ca807900160fac15141cd845a0d7c23a41c586a6134a0dfc22d1925017602381711835002e005805c8373002c0f541b380162c820d8c00b0371065600581948327002c0c94171801607320aec00b05e5021e005808680c3002c0304021801600820a8cbb7099d02ae055833f18a1049e093812d1355052e1aa8b9c825303cc500412198121baa078cbc1139103be018804d0516018a076c22d193903ae1f3832913ad02ae1ab815080ff0d3c1c9401f874a2e4200ec2330389006610a84c0802704e403f400b803203b400980f10452002c00e8c9901de0484055801f0b5102ae0758ad50bba02ac2f085e90a06176a077c5df0b56326420d8b5d0c1e312c1aa864b0466037c13d80970c2e180c2f585f5069a0e1200fcbf70462007c07740f18646004a076c01301da03c40ad817518ee17142d28bf514c2138406789a8824309bc117823f09c2114409485c481e300641914081810228f2076c1750b7503ae077801b01da0df422380f88027004c0754067935a04844da40198032019c3074019803203c426e8a2b04420d7c12a8be281e3019c166823107120e0c1bd838d0bc605dc31640ef84620d9a075c5bb02f2174a041c46f0105019e166822d07060e3403384db09be052c3258b0301e2146c2f5860908de03ac11980ef0bea12440f28aad019e279a075c389070631dc21a80eb1471052e03384df0b55019e2b3822d096e019c137806901e2039e0d581f680cf08b42b38b4101ce019a078c37b071a192c63a406786f60e3403385ab0c960a6a077c0ed01e2120424284830bea182c060823303c103ae309842d0bbd039e26d830a815707cc07880eb036202ac61040af86c20c7204dc35f049d019e309817b0ba5004e03380130462026c0f985a50b5205c42d3409b81d6019c0ff801301e2) (ReplayFast.packedGroup 6 0xc243db438183ce2c2462142359612040a0f3c23503ce1edc1c08b5d061305cc3b641e783f60e6c11584db0ab60ffc0f387ab0f5e0c0c3d641e783ce0aae0b9876083cf0aac1a4830903cd0e6e28d809710b2054c4324235846a1edc0bb88748703217443483490612218a11ac1fb0a36025c1c04091812208d21c0c37d02ee1eac0a987ae86fb216c0a9886686070b441814379814e07bc5f98001082d078609c823306f62cdc08981e10362055a002c13900090d6e1ac8c8486a705dc0bd817d0d890bee19b877900410bc61ac82f085ab0f641d241518972054212bc2fb18a20b5423c402584ae0092182cb4317f6035a179cb2d181d0b7e0f281c2857b05e438241d982f21c3205cc46f03ca0762051c0b901450ab63d782ab82e61d9213ecc650a5909de0f98b7e84db15741874037806e21da120cbc1048204720d1c1ad0345094e5e0882b04830f6c18f40178482005a126cb6917950456218811484770f7418d422182e61d0a0f3c1730ec507661238527096107260d489d0835708045f041a98792274a0c3c587155d014e02980d48147061c05187b8834f04cc5f4418388de1c8a01cc22d06be17fc01c4149861e134454341298906301c375411f882211f2062c1ef0189041e0f184b2818b060c62c40b386be2c640fd855b0cba159a058c149016602c41b080c509c21cda062c0b1018a1a9411d869d09be2c4c353817b0352166c326832f0b1a2cfc3378aa10d3e11ac25f83ff02ee0df432f40c595f602c411d84df018a0a9415f81070a9e0ab432a8669027208c41cd8c12820f06a436140c58d5e05f431e40b18162138408380c50d3a1a8457d83171542197c044866f010a19ec117826d0c7611ec094864c818b02c42708107062e039c5508089023e0314136822f0926120c521411f81620c5c0d3822b04da08bc08f41a781620c5c0d3845b0cad069e27083170112087c57d822b038200bc62d82f306da0b1c2298c1b026a09dc13e4107820e1a8405883170d3a197c042867b045e09b420941078162041c1bc8bf5062e025c1c584450859041e058831701ce041c35b86b103fa19aa083c0b115f61384115800918f606ac53040b183ce0aac05886a50d4e041c550866f02de0cbc0d4869c820f079c05886a705561a7c5fa80e5812e0e2a058c1e7055602c407286c3069a2a840b7867481cb079c05880e515420ab408382170ce105be236814f842e0482072c17d0c8502c657d8bf50066025c10f81e7055608840b7824d04620394594813903b2013c0e48b31153202c40a7840d0802069a126c2ad02ee1982110c6b50d860d241c041e789be039c1b682210cf21d14045822f03cd0886073802f03820eac26f82210ebe2fdc12681e783ce094a08fc6b10d7a19ac0428682820f100c1a687eb020e162c2158b0b023d094e3578669010a1a020f3c49307ea2bfc241844083732fac5868a86823f1bac35540e582de047c07286ba823f05bc1a6840701ca19441ad811e82df1ac435e85210d6d03961a686eb0492166c327855904a503166328442816705241fc816f018a1a1c1aa825b0d0a2d7c1b08689054a0afc2a9865b085204e402782330cee2f6c2cd859f0b42152c278850103ce0af4072868b04d202cc2fb416f818a19241b0868704de1072062c68705be03141158693069a0d5411480df012e1bac2cd858d167e19b455083810d150316324842506a6136c32481730cb60b7c1168b410ab60c140df800918b601b424180c502de28944fb8449016a106c33b416f896e06e424981d302dd092612486ea888b0afc3544443869a155c59f86448883121433e442d8cc2198c290866487f31a1c348829d0d110ade3758483064e167427782b684a711ac58f41f982f619220f3c349054a094a0a9c349048505362168c1282931a3c23286a3029a1b040a48653069a054c33f848517b6166c2ce858d0a462cfc3398aa10d66303c23581f9097e0ffc31f81e70cce0df61188139081a2ca20a9c21f0292194c1a6822f0ae208e43398b3f0b162c2c26b84290882199c09c837d07f2054a0a6c68f08ca2aac61884448293086420484430ce611b426385910b26147428b863f03d203cc0a4814c88cb1afc0be863e88b705cc335445589c22ed2226c203027e2f8a002cb5b009e001410e44458ca605cc33344438ae219fc1248bda88830afc356442f86360c7c16c8b2f18790fd621683f483b304e40278b31166607642858156884b10743434421903a09ac40c441f8592116a20ec6890a9e1a4a20dc2330399105e1198b7683c300040f0441382e619321fdc3fb054d101e20184070cad0fee1fd821280bb01745d1440f83e618e2185c0bb0615103600d8b7c8207040c3da817b0e69040e0bb81730ed500e60818039006a026a0f0c13903c10fde09c83f717dd102e54f8ae087db0c1c1f643dd87ba0c7a1f3c3e707dd100609e8c0a87f308bc1bd41e18222078410943f78202111c0ab41e18312044c0f043f5885619821f3c271079a0c7a04ac20d012a057a1f0c37707e90f7616c849087af00c401682f687ab012402685f687a709cc02c41dd96ca16540ee42f981f60be21e7c31f05b22cba13ec9a104fa267a0accc6b02b10c76109813b08c60c721c9c0311941087609c821d0d2a2d1a0a0c37317d9043e118821d16b607241c98b331662)) (q (ReplayFast.packedGroup 6 0xcec19382f7026a0acc14a800918b605aa05cc035090602e407dc2df104d03960f2869a81730b7c28d809f012e07ec40f80fd0dd611bc192859b0b3a090c15b81950ab213bc1a4881904d20674256881b04a20f7c186829e806b006404d80b9006a12f427283bb01ca09f443340e5856e05bc09a834b069a0bfc42a40c7842e08a458480df012e010c11a8854817308cc1aa81fb01522c0c3a884e504060dac19d82f717360ec423c8b33009d00d604d8355006a07ec054875109ca21d45ca836b06760bdc43182b3053a217201ac035018e21d44338b4108de0c9405c40c7806a031c0bd8764818f00d42378325018e2d0405cc51b013e1efc00c830101ca01f405c80f384661054644820d03122dd400640e5813608b425b801904660d541808bbf089a07340b2801d06f62dd408982e108160dd421940c789ca109c575403581360d5400c822902e22d7c58480df012e0df411480df006a05f43824035812e2c24237803502a6217201ac111002208cc114813906f6001c5848c37001a2cc401a847d06621c0c14e87008173078c094409b8136031c3f28487017200643fa821f15aa2aac5bf88090b0e078c192869a818f026c43f87f48173026c409817d0ddd026e00c83010136087c56a80fb01722aac5bf8587084e124c4f081e30232031c08d8c8701ca03cc53a411b8136006405c8aab15aa08c42138587060203ec10f849313c203e41c2838915bd046618089e1114e046c42140c7842e1be4063872281cb085c3ac877f018f11c41a580c68173046407d809b15aa02e4072411b864a14ba05cc0b9106e1c8c0f481c2817305e405c86f8823303ec00c809b043e08c409c83850cf2087444482130272138c1c1851a81f721fc04d40e58da61dfc237832503d204a205ac9af182e27ea04dc0b5042e12f400c846d05ae026c3b48bff10b204841a588650156213c193819504d6218204dc013046a216201ac101006a029404d40b590e608b42418b0310ca11bc192869b010307a43844019803202d4325808101ca2b545fa8795012e03ec1c5879881f702d432580190102039456a87950ee205243c740e5803202d43258791010302d400c80e501022fd404b8ad50c9603ec375838b0b421f8c2808a8681f72fd404b8ad5043e192c57a84e1071605dc4054081803202d4072887f15aa192c04087e902922032040c0b501ca192c56a8afb09be00bc1ba8793010203ec17681bf18b610ec08d836d058e04d4193818481f702d401781c115aa192c0e3865c810302d432580e515aa00bc3c9837509be21fc61884330232022404040e5816a006407d83550c9608841148b5d01be03943f840fb816a006432587f90442192c0fd87f116121fb40fe87ee818f309426140b5803202d43cb8aa10f9a1ecc43f81490f4502d600c80fb016a2b5406381b9106d031e07d8149185902d605a80c681f721fc5d940c7980a1fd205ec87302da1fd205ac1491045021642c82bf10c1006605a80bd00322b540c68085097a109c044846d09c2290205ec0b50032021425e818d018e053c04480bd01f604dc3d540fb842e11b4090834d055502f61aa80a9058a0aa419d8b9b01f60ae2051c751160602a4051807d017a034402581aa829f031c156827d0109031e0428b0916ba031c42a8137869a05ba063c08506962d740c684bd0776053a05ac0b5031a021456a84bd0602161c213887f0926278451f89f50336279a05ac7b3010a085c2368121069621945ae8c408033079c05a8085026e2b545fa809705a2031c0428bf5012e2b5402187390dd62cac00c40c7818e0212168c38b0f9d031e5848ad5042e031c16887c2826f079c05a808502062d7409b87ae83cf02d40f38ad5010a0bf40bb80c702e61e0217ecad5042e2c240bb80c7111e0b462368235869a0482063c0c717e9079e05a808502060d541148b5d01be025c0bb838b10cd066e0238b8a826f0d5411480df018f025c02140b5810a12f4022404385a20c94021408583ce087c56a819b018e02143ed87d109c22bd40a487a6810b079c0cd80c7046a022410f84e115ea02d417e808503022a1c09b877c85fb05cc3ae40b5843e138457a8bf515aa0c04584849314c2032c05a8831106a07f441d423595aa229c0a4887f1085031e56a821f06020d7c5158b410a361374618809f0ab62bd45df8c5b07fe031c11a8301092602d43d0879d06061e7a11ac51b043e137457a8b41145630c462d809f0602031c10f84dd15ea0c04249835f145630c45df8ad5016a05cc11a40b5816a12244fb42358ea61d540fe87568337079c56a823506ba2c245ee809705fa071c18487dd0fa21d04192846f03361b9a184c1e7046a0bf40e38b0902ee05cc3c641c789be071a17ec1e7046a0d745ee809716122b5417e87d90f9a1cf4192846f03361b8a17ec35d17ba025c5848ad50612090c19782fd02e61dea11ac1e715aa08d45fa809707020e1c3e881530f8d0e1e0f3823507022fd404b8ad5070e22a4448814d11350e1e192846f0b2e04a41a481e90e410e065fa8ad5031a137c01787710112022c3c9806905c2046406789a10102022c19287c90f9e0e1c36f423583ce08d445881770fb508d656a851b012e08d43e281530f990c26452817b0efd08d611a8177112d08d628d809702a605dc45241e783ce2c2411a838105da) (ReplayFast.packedGroup 6 0x34073851b013e1efc0fd8005168208b425b806b019e0164139807d004206fc03681f5003a310a035cb410a36027c3df800500720034073823f00d6001c03ac00f13f1016615082cd053d00562ad8567045a0d7c002800d01ce2ec4578879306ea0fb40438015063e316c5b5404f85662a0a023c865109e03ac384404587da2cd41e1401b884e061a00cc79308fa117413c831e80270fac1488297063e2bc45e1848b08f9003e3b48c810fe9001e04087f4800b004c1c2800d01ce08a40078139046221fc33c821d00ee0cdc00280450032111c597801b02ae001c0d08212808b08c409d8b33008a2cbc05740459112138c10983570a3500661bb837f07ed003e009838516120034073801906c20d545ce817106d6138400782ca807b00f4393846d0dd900f6235846f0de100465678abb05022b82007c00d01ce02fc008800f013209cc02d823f0112011a00cc013070a2c2402c8019007a011443f83e1020201d40278bdf17a2107a03ac00d01ce018c05e809f01760342027c0190046004c56a800d01ce00f4584804510fe01641f081170b0e08a40088463009e2f7c11b821301122f441648459028a27b2027c38510fe0f840808ad5090208a459e8209015a0dc404d813506521c8a01ec01900b2004c1c28b09001a039c56a8229096e30c428d8b41077e0bbc05b809f00ee008401e8c6d022e0f843dd80ed0ace013c0808145042608dc041403d83e2123463e843500e9006602c8013070a2c2400680e715aa08a443f8c6d022e0f8413381010146161c022801918e2081c104815500ee0cdc17d805b01120f4a00cc0b903c60e145848229046e00f400c80bd013e02ec16e8095078e055a05ec22902be01ec0aa40b9870a08a41718b3d047e082417240a39862146c5a082ef013e01dc03d800b077900f605f803d00b6034419880970e3e1be43778731069a155204dc87f06e21be407286ee81070dc40c186ee80b3004c1c2800d01ce001c04f80590026026c56a84270b0e0e14584800d01ce08a405f809907660c7c13080a301c2015c026827500a20b2443f808313422ea421d8135036204f40ac81a88107020c1988a6518d21162056c45102b1020e37c86e30dde020c39140a39612013a04dc013001a039c61883b90a362d0404f807b01320c7c05b83f3009a1f2c04589dc80eb1f2c51840598042022403a404f859e02dc1f98ad6807b09cc02d803c800f001c11480df01b60e8c1d94047979e016200cc229066a0b6c071813a802708a400680e700260d840b88b031612001c05f804f02720064028804718fa0c7c18d8341039608ec1b983cd05aa30cc046c017026900660278013001a039c1b0835506d605c405f8b9d003213942278115018e05a402b823a810b0dac12d84e4809f0034073801304522c0c1aa80df06c20dac00c804f173a115c0448085019e00d2042c089084e0eec5118a0e809f004c00c8355001a039c1b084d8806b109c1dd89a680330034073801302e208a41aa800716122c0c5af8b9d06c208ac0ed83bf096e003c00680e705960a9c04c827300b60b5414f83070365004e00680e7003200d427382d70026013c44f8085181a161c0fa8aae810b08a421380ad06b62bc41d68077171e0ec404c8c7305f5013e00c803505ae04e411482330026216443082a50aa610a400381e1009e059c0078589075e044c18a405d8fea21cc42c8823069a2ee201ac019027208a461a83230832317a00ccb09010a1eca006c00d044a006413b802f805e0034325818d017a29c40628c0510b21da4411846b04da131a017c02f001a192c1128019060204e41bc871100ee278424984e714862c3c4f5402f82da003600c809b006a01740068b09005e2fd404b8ad5062e028c05c817b0716202a006c019013601740178bf5012e2b5418b8035001a023405180b9043203cc27a8249100103ce1c5880481730e2c3a440a3902e05ec3a7400d8032026c02e821f04622fd404f80a515f62b5418b8301027221fc59480cf001a043c1268b33166216040c58267053e0f2a02ec09b00ba2c2401a8743017211fc3fc86eb0b3616842c68501181e1fc40bd8a870fee028c3ef40b9806a006402e809b01ba0c040fd851b16820bb43f8809f0fee0c94241807d09aa16742af84ef061e1f7c37483e3020e03ca02ec035017203ec01a81fb00b903ee3fc87ed0fde153c3a140b9806a2d7402ec7ed0fde14843f84043884e0eec50f8abf058a27c402e89cc806b00d456a8019013600bc5fa8097062e21fc05c821708da010c07d80fd02fa1bd207dc18103ca066412340b98dd6167429184ef048e03f437e883b07c607a42378325096900be56a831709be0704017867906c500d601a80b901f61bac0b7859d06960d342918247103e206c055881908420aea07dc09b006a02e42418301092603ec1aa822d04560bb426d8bbf1485028e05483550145031e1148b5f00ee078205cc1110032026c01a823301720d540b7834d018e02a45ae80a30ec205e438040c788da05bc1a58355018e0af43b240a38552028c19d8b588223006404d8035046602e40888b5d03b21db2088c48310d20eec192869b03d21c3205cc355045a07ec11582ed09b611340a88567023e156a01ac48301360c0401a8493017212f4272835508da2c0421380a916ba1d445ca836b15da))) (q (q (ReplayFast.packedGroup 6 0x1de035835506d20d8403ac1b901cd01ae03580b1161201d40be863480eb05ec035c06b00e719040588b0902f21952035c0b116120c5c22a864702e61962034c2af16dd00d601a81f3167a089438880a7006a07cc0da4035814e2d2401a802080c30dbc5ce405f82f605f4369402f805e1f6a01ac4bd001210f40b684b70d1e146c02f82310186067c58d803480bf199c25e8177001101765a58006805f1ecc3338ad510fe1f3428187a2801b0e14002800d0e22039c03b8337081d006602e8018801300bc02f8009016228ac3474009805e017c0b6800502da001c26e80f9001201a202fc7310d8221cc02f81f3043605d43ed405f8d82001439881790f1501660398212805f1afc02c805f03e61cbc002802e80bf015c16b4059983a1f6454d8870805f05e43c4402186660cd4347800700b200bc053886b014200841c7807a80430d74010405d88da11bc454404b8096017436b872080bb101420186cc8097012c36a84090e6501663888006806f05cc01b405782da001a00dc2e70035015619a810a80a71c04381870b029a1b62028c3b31739012e05888970096192c00c404b912e216c025804711322b54447834b177221fc417404b912e216c025882f0ee2226444a8bf515aa025c1c5888e8097225412385250ac20c3c56a888e808f0d841514045851e09e2021c82b00a60472004c21f14561374021800915aa07da021c0430dc605cc369404382ea30e2004c21f06be2be40048c7b007300341b5836101cd00de0ba86d2806b05ec329401f84320cb200ec2970062099200dc28708722d14195401990260d5400e874d0cea007c408836106d61fdc26f8019102e202c00d821905e5007e0068674803b001433a401b890a1f9c43f867480332b543fb4017801a039a00ac3551632001a008c4b909760182007c74b0f1614b43bf4007800e0d5400680e706c2005c00a80190552003c16983d70759003e00783bb0036001c00a800d01ce0d8400c82a906ce003c1aa8b9d06d6115c00b81f5084e004c09a85950021006e0038015001a039c1b0801905520d9c007835506d62e7422b8017000a030400d83bb084e04d40ee80118022010c1428283156d006e067859918b6160a00bc00d01ce001c00a803706c20d541b58017173a001400c82a908ae113c5df8367011207fc101816716ca023200cc00d01ce001c007836106aa136200bc00d01ce005401b800f006900560078007001a039c1b083550109004e00c801a801f001c28d800f019e07ec5a08355001a039c1b08b9d000a027c1378015056a01f42b480ed18fa012c3c9843300250056003851b001e03241168b4106aa00340738361096e2e7400287bf00de0d1416c826f037e2f8c03680150122005c165401b88162a7c55184a315e500662338245153e2b8c2548aa4802f0a3c2174015800a0034073800706c209bc28d800f019206fc5a084b7045a0d545ce8be300da005c0e282cb000a04cc00680e706aa2e741478b670029005e002800d01ce001c1b0826f0a36003c06481bf168212dc116835517c601b40fd879306ea1f0400680e706aa2e74002828f0866005618f81d3002705a4081400f801a039c003836106aa12dc5ce800516821efc037834505b209bc0fd822d001e0c1c23e81c5056a069a007c00716820d541168005001a039c5ce800f038a0ad40df89a1134e12944d1400f800e07ec1168b4106aa00340738361096e2e7400287bf00de0d1416c805f0f260dd4007851b06aa00340738b9d1682027c1b0826f08660b2c14d807d002e014402b81690d91003e00381fb001a039c1b08355096e2e740028b410f7e01bc1a282d908fa0dac264822d00be00e4137827f03da016459881bf062226744d2899b134628ec02a4007800a00340738007003a004c00a800f181a2bc400f829714a60c8400d400f95de109c2c3800e802b001c00e84e700270034073851b16820c1c0fd80c90032159c00a801307cd0066183804508a203b40098018808b0c1c1f38044803b0034073801d0152035c06880c103e9007600e8587084e27a4273801d800e0c1c0fd801d008e159c3c983f0808f001c02380ed08a213aa023c007003a07ec3c9830707e1007628d809f03f6001c0028b41045a0d7c00680e7003a159c2ad879306ea021c04c807d170602cc2298a26803b00340738b410a36027c3df8007060e001411684b709d6114422583eb0ad203b4030845d08be02645c182fb02ba01b410980ff02d2310a003c00d01ce0074003805d00d60334067804706b230341698b030ea22bc41eb820107622e3c1318773049e0c7a035c05d001a039c0358037815230343a88af1006e03740688bd900f20cda02ec007003a0034073804701522bc412e82f104ae0174145832080bb0344060805c808f011c00e8005084e161c0358bfb001f003c53b406b803a011c03a40218ed216144394007801a039c0358021000e006e1ac80a905a61d441eb83ad05c6034c05f807c800f011c00e80070035008600680e7000a0c1400e8c55004202a4055888300b901d62c3842713d101ae023801d001a039c06a80d7018202a444f801a808f00742734021800e109c2c3800f14cd007628d8021019e07ec00e8046804300743df8005007200840038c1700e900860fd801d04be003407380d5061604d416481c8803b) (ReplayFast.packedGroup 6 0x254004800b01060d0418f80d3003a00441298b5703aa04fc0e984a9159e012e0d184ca80630a3c0468299025a2a3200ac28f0012002c04182d906820c7c032801d053200440468031002a2acc5608a8d14b60e84014804b14fe094c5ab81d5027e089c038c4a9159d012e0918041037a012c0868109078a056c0458acc8097143c28380f7073e063423e8ace802b0254147831f00ca0074008808d00e2012c0358a8b094a2a4c00a851e80d7020c16c831f165e04c42558ac500d61bec253843f158e2ebc561406b83d62962025c095051e0024005808305b20d0419f8335063e019402b801d002202340dd848d00d6050c03d8061175e089c23e804b0466022a03dc39915122a2c52b8a79005204942bd84a50a1e2a4c2838ad108f901c614780090016020c16c8341063e0074008808d04a62d5c0ea813f044e018404c8a8a80c312ac04d4031851e0a640468a628023015c029805905a60f541eb8be50022018a00ec057003a01641ea8c00803b00c400e83b500e2018200ec0ef006201ec05a805701de007403d8a6b14d201f41c984a514d901ee02b80ef04a202340498a8b00f6025c03e839301331294549409781de02340188c171411024e00e80ef006202740498c171439024e04e8097003a015c077808d00b60a5403e809300aa0e4c06480c101e206dc5678a49013229fa04ec4ab012f007407780311582025c52380c90106015414a81df0135025e02b80ef003a2b04018808d012e305403e83930137129c5634099831e048c1744019863e0f3402b823a801300640044015802a0022002c0050011025604d800881270264004403980720022048cc4d0011020e158800881030954004407f82960022023c04700110186030800880ab0154004407d83da002203cc07f001101de5fa800880e33174004406d8c960022033cb9d0011017e57d800880bb16640044059973e002202bc3610011014e1a7800880a31384004404f86aa002201bc1a50011008e004834106720cf41a1836b06a202c4004833d06720dac1a1834106a20164032805101be0384027820b096e08443258b03006e008a028c00906720cf41a1834106d60d4400480050161013e1058b3d001212dc19e833906d60d0c1a0805900ca1392022cc6305e900f60938066806705045f44009801201c2011c0170066000409d80118192309a000c42700de2f8c21182cb00da04ec1a2820f0002008c18c828d04e20a241db801080470f8416a801109221184011401985b60ac2007c00f003200dc2728007018203540288b57177500de0f884e48033138c007c0070182307c00781f101360352007cc1f06da001c60f80c1001e0a341588335178d003e60f800706c20854060809b013a03540e789b900a5001e004803700ae0114060836106ca017c04681dd0bee0ac432582db002a001c02e824b009e0b2c1f9807d18fa01dc007803d0106006203bca0d012a12a45144037807231fc01b405780ae0db401b8c7f00af030403c805701aa07c403b8b9d006d01ee546801d1511015e02b822f011a2cf202bc07b00ae139a03dc0c1012501e6060805f011a077202fc0c100be0352022c00900421dc402280090c96109a025cc2902fe082427283fd032501165cf8361018207c46268ba501aa0f64022401589be0052002c64b0009008e025802280b30d9413d404b80b20d12012c04b004901de199833503a20c6200fc01f00e301a432981790c7d019616182c7001202c201fcc4f007e05e400a8648807f313c00a8636806f00843474035806a285450d8079145100d601a8a130102287201ac07700f6285a017ca111552282a006c00915aa087c5fa8afb00720d543258017013e00140a584e109be00341b080a1084e08c411c808d0196232c4ec89a7063a2efc0388161071a095415989b713ca00fc03289c3145e277a007ca1f146601e450c400d807a05f400c4009806e10f400484bd006a008400680a7005d0036010823116aa008401b8035012208c4593843d001212f40068ad5167a02942c38427001e27644d3899913aa2e2422b82c3009e277c04089c2806f00840068c46806b008443f843d0012008401b80a302f200345ee8035068e1be45dc86ee8147003439e8231155621fc5ee8b270f161d641a38bb90e9500de010800d006d00be0068037005d024643f8021802a02440038b190a360082050c35301421cfc0bc86e4814305cc0ba86d4805f00bc3cb4091814e001a01cc3550071014618f828f00a1023604880cf17ea023204ec3b3178d026e1b0836d06d60a3c04e409986c2300414580550635025655d8ae100ee2b3a049c36100aa06440284091802a0236007805f83e207bc003400f80be00d400781f480bf003c06781f502da088c01080de801f024404681e3001a07cc0bc805f0e96002410b846d001e164428e84ef032e04bc257400f897a003456a800e81230234411800d02f21d62046c70903e61bbc37c80cf0a362f7439883471771022613f83e8810f09fc195408584fe0962041c3e502690206143813480f70a1409a4079850604d203bc281026901765a9805c80eb0c4c049401d874e0072035c011036501a658480b080470fec1a2401f80d601d405880770582008c162807915f60ad40e086c316121954035836100d2007c35a407981622c240be817b0c69)) (q (ReplayFast.packedGroup 5 0x1a400281f900e50016002801b016100160008b09007d0006000801e80070084000c0170006006c1f98003008e0004029806d00b20b4c1468293008a00dc22e80788003000c00d800b0012001c0f881f30102011c02b804f00be087c00c8039000a08dc0004009814a01da003c0030036002c06b80a5000600241e683d10036011c0408033001600540028163000d0026002800300360fbc1d48377001603540608043008e020401980150922001e01e80248007001c006821f000a013c0088bbf011a011c001802f008e006c00780c10011000e001826900ae014c03682d317aa024406482f8801b004c0f8800c802701b401180d501ae00740238057084e017c00c8005014a01bc06c80750025008e01180d5017e035c047838c80472bc406a80c101ae29540098313173600ec1f08266803b0ce403382050045006e01c8051004100566018a9503e6005200cc07f002d00562868c8a8023015c03e80068013016c004887f0481002643f800304d208c40048c528017000c13480570532015418d831901822fc2003c021000e0032004c3cf0105000e004800300fd002600e808d009231f4026805b000e006401a4003800600b4015805c800700741808063051e0a6400480c900162acc5608a4905ce009c04385630a6e13dc04283a1002a29ac29e818d0005002e180808d003a0324005801109562ac2008c301011a0074064800b0182018c00884ab148e006c53e83c1025600a42a28a69094e2b1c036853c8053009c1cb85090a0e14ec2ba808501120bac2508ac715922b2c5d78a21158610fc562401b81920c04046801d001612ac0eb80e880172a245458a8d00362912004c06305320a3c04680d3001206bc0058a8b01322a3200ac01515660e745674015872e0e5455a400b80c201c4560400980c60a64147808d14c60074031801500120dcc04a828f063e0194008808d005201045458a79024a12945498baf151e2f0c53c83c114ae0e440dd857b166210dc54885730061002614780090016020c1a08095063e0234069806500ae01f414c801104a62d5c09f81d300960edc2668423047a1392025c1ad099501061478041009612ac53e404b812a0a3c004800b01060d0418f808d01a60074008825316ae075409f80610096074a020c13107220254147831f00ca00740088105078201ac25581bb14b215ec5988061086e2b145d78573158600c621f808880530e4402b8063051e0234032807d003a0a640088ab3151a296c018807b14fe01040de8029021a04241e2815b145a2b32014c0290a1e141c07a80f7073e051c0c68acf084e06fc50e407b851e023414c8a8d1582) (ReplayFast.packedGroup 0 0x30002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17167 : (runProg 6 (evenMask 217) (s17167,get4 s17167 0) p17167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u24 (R u16 (R u8 Z361 8) 16) 24)
  have u6 := (R u24 (R u16 (R u8 Z367 8) 16) 24)
  have u4 := (R u24 (R u16 (R u8 Z370 8) 16) 24)
  have u40 := (R u24 (R u16 (R u8 Z373 8) 16) 24)
  have u14 := (R u78 Z671 78)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s17167 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5621,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1485 93),(R (R Z7094 u7 7) u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2742,(R Z4516 u32 32)⟩,⟨⟨(R Z296 u72 72),Z5770,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1820,(R Z7612 u108 108),Z1820,Z1820⟩,Z2999,(R Z4998 u12 12)⟩,⟨⟨(R Z933 u84 84),(R Z6232 u64 64),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2189,(R Z7852 u64 64),Z2189,Z2189⟩,Z3465,(R (R Z5364 u32 32) u84 84)⟩,⟨⟨(R u29 Z1255 29),Z6664,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2513 113),Z3860,Z5490⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5657 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1530 93),(R (R Z7147 u7 7) u40 40),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2783,Z4614⟩,⟨⟨Z488,(R Z5838 u48 48),Z488,Z488⟩,⟨(R Z1869 u108 108),(R Z7716 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u60 Z3061 60),(R Z5023 u12 12)⟩,⟨⟨(R u24 Z990 24),Z6416,(R u24 Z990 24),(R u24 Z990 24)⟩,(R Z2240 u108 108),Z3572,(R Z5388 u84 84)⟩,⟨⟨Z1341,(R (R (R Z6741 u4 4) u7 7) u108 108),Z1341,Z1341⟩,(R u49 Z2532 49),Z3885,Z5525⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5698 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7171 u7 7) u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u24 Z2844 24),(R (R Z4948 u12 12) u84 84)⟩,⟨⟨Z548,(R (R Z6000 u4 4) u40 40),Z548,Z548⟩,⟨Z2067,(R Z7776 u108 108),Z2067,Z2067⟩,(R (R Z3180 u61 61) u64 64),(R (R Z5049 u12 12) u48 48)⟩,⟨⟨(R u93 Z1083 93),(R Z6532 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2323 109),Z3644,Z5429⟩,⟨⟨(R Z1382 u31 31),(R Z6842 u4 4),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u49 Z2579 49),(R Z4288 u84 84),Z5549⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z5727 u32 32) u48 48) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1760,Z7495,Z1760,Z1760⟩,(R u113 Z2933 113),(R (R Z4971 u12 12) u103 103)⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z6108 u7 7),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z2136,(R Z7820 u108 108),Z2136,Z2136⟩,Z3310,(R Z5334 u84 84)⟩,⟨⟨Z1190,(R Z6600 u64 64),Z1190,Z1190⟩,(R u109 Z2409 109),Z3722,(R Z5455 u32 32)⟩,⟨⟨Z1412,(R (R Z6873 u4 4) u64 64),Z1412,Z1412⟩,(R u60 Z2645 60),Z4394,Z5588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5633 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1490 93),(R Z7119 u7 7),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2754,(R Z4526 u32 32)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5781 u48 48),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1845,Z7688,Z1845,Z1845⟩,(R u63 Z3018 63),(R (R (R Z5004 u12 12) u32 32) u103 103)⟩,⟨⟨Z957,Z6284,Z957,Z957⟩,Z2205,Z3495,(R (R (R Z5368 u32 32) u48 48) u84 84)⟩,⟨⟨(R u93 Z1293 93),Z6680,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2517 113),Z3868,(R Z5499 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z7152 u7 7) u108 108),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,Z2787,(R Z4676 u48 48)⟩,⟨⟨(R u78 Z498 78),Z5848,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1924,Z7725,Z1924,Z1924⟩,(R u60 Z3068 60),(R (R Z5029 u12 12) u103 103)⟩,⟨⟨(R u24 Z996 24),Z6432,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u60 Z2256 60),Z3585,(R (R Z5403 u48 48) u84 84)⟩,⟨⟨Z1348,(R (R (R Z6747 u4 4) u7 7) u64 64),Z1348,Z1348⟩,(R u113 Z2552 113),(R Z4066 u12 12),(R Z5532 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5709 u32 32) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7259,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2869,(R (R Z4955 u12 12) u32 32)⟩,⟨⟨Z593,(R Z6016 u4 4),Z593,Z593⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7780 u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3195,(R (R Z5316 u32 32) u84 84)⟩,⟨⟨(R u24 Z1096 24),Z6548,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u45 Z2334 45),Z3671,Z5436⟩,⟨⟨Z1391,(R (R Z6849 u4 4) u108 108),Z1391,Z1391⟩,(R u49 Z2591 49),(R Z4306 u84 84),(R Z5559 u103 103)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z5736 u32 32),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1765,(R Z7532 u108 108),Z1765,Z1765⟩,Z2952,(R Z4975 u12 12)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6136 u7 7),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2152,(R Z7830 u108 108),Z2152,Z2152⟩,(R Z3314 u127 127),(R (R Z5341 u32 32) u84 84)⟩,⟨⟨(R Z1197 u88 88),(R Z6616 u40 40),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R Z2483 u80 80) u108 108),Z3738,(R (R Z5459 u32 32) u48 48)⟩,⟨⟨(R u60 Z1428 60),(R (R Z6882 u4 4) u64 64),(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2651,Z4414,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1497 93),(R Z7126 u7 7),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2771,(R (R Z4536 u32 32) u48 48)⟩,⟨⟨(R u65 Z440 65),Z5800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1854,Z7701,Z1854,Z1854⟩,(R (R Z3047 u124 124) u127 127),(R (R Z5008 u12 12) u32 32)⟩,⟨⟨Z979,Z6368,Z979,Z979⟩,Z2229,Z3503,(R (R Z5374 u84 84) u103 103)⟩,⟨⟨Z1322,Z6696,Z1322,Z1322⟩,Z2522,Z3876,(R Z5510 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5678,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1581 93),(R Z7159 u7 7),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2820,(R Z4704 u48 48)⟩,⟨⟨Z509,(R Z5864 u48 48),Z509,Z509⟩,⟨Z1962,(R Z7734 u108 108),Z1962,Z1962⟩,(R (R u60 Z3075 60) u64 64),(R (R Z5034 u12 12) u103 103)⟩,⟨⟨Z1004,Z6496,Z1004,Z1004⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3613,(R (R Z5410 u48 48) u84 84)⟩,⟨⟨Z1354,(R (R Z6798 u4 4) u40 40),Z1354,Z1354⟩,(R u113 Z2556 113),(R Z4258 u84 84),(R Z5536 u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5713 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1712,(R Z7313 u108 108),Z1712,Z1712⟩,Z2877,(R Z4960 u12 12)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z6048 u6 6),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u45 Z2084 45),Z7789,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3208,(R Z5321 u84 84)⟩,⟨⟨Z1131,(R Z6568 u64 64),Z1131,Z1131⟩,(R u109 Z2357 109),Z3682,Z5444⟩,⟨⟨Z1396,(R (R (R Z6856 u4 4) u40 40) u108 108),Z1396,Z1396⟩,(R u113 Z2605 113),Z4322,Z5570⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5743 u32 32) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1799,(R Z7550 u108 108),Z1799,Z1799⟩,Z2965,(R (R Z4983 u12 12) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6180,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2162,(R Z7839 u64 64),Z2162,Z2162⟩,Z3335,(R Z5350 u84 84)⟩,⟨⟨(R u24 Z1202 24),(R Z6632 u108 108),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u49 Z2505 49),Z3765,Z5466⟩,⟨⟨Z1445,(R Z7006 u6 6),Z1445,Z1445⟩,(R (R Z2678 u84 84) u124 124),Z4454,(R Z5601 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5653 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1509 29),(R Z7134 u7 7),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2775,(R Z4548 u32 32)⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z5812,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1863,(R Z7710 u40 40),Z1863,Z1863⟩,(R u60 Z3054 60),(R (R Z5016 u12 12) u48 48)⟩,⟨⟨(R Z984 u84 84),Z6392,(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z2236 u108 108),Z3547,(R Z5378 u84 84)⟩,⟨⟨Z1330,(R (R Z6728 u4 4) u6 6),Z1330,Z1330⟩,(R u49 Z2526 49),Z3881,Z5519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7167 u7 7),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4942 u12 12) u84 84)⟩,⟨⟨Z541,(R Z5980 u4 4),Z541,Z541⟩,⟨Z1971,(R Z7752 u108 108),Z1971,Z1971⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5042 u12 12) u48 48)⟩,⟨⟨(R u93 Z1070 93),Z6512,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2316 109),Z3637,Z5424⟩,⟨⟨Z1359,(R (R Z6817 u4 4) u64 64),Z1359,Z1359⟩,Z2575,(R Z4268 u84 84),Z5544⟩⟩,⟨⟨⟨Z139,(R (R Z5720 u32 32) u48 48),Z139,Z139⟩,⟨Z1736,(R Z7363 u108 108),Z1736,Z1736⟩,(R Z2889 u88 88),(R Z4967 u12 12)⟩,⟨⟨(R u78 Z715 78),(R Z6084 u6 6),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u109 Z2121 109),(R Z7806 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z5329 u32 32) u84 84)⟩,⟨⟨(R Z1145 u88 88),Z6584,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 (R u78 Z2362 78) 109),Z3708,(R Z5449 u48 48)⟩,⟨⟨Z1407,(R (R Z6866 u4 4) u108 108),Z1407,Z1407⟩,(R u113 Z2615 113),Z4362,(R Z5577 u48 48)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R Z5756 u48 48),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1814 u103 103),Z7579,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2994 u124 124),(R Z4992 u12 12)⟩,⟨⟨Z927,(R Z6208 u108 108),Z927,Z927⟩,⟨(R Z2185 u108 108),Z7846,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3417,(R (R Z5358 u48 48) u84 84)⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),(R Z6648 u108 108),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,(R u113 Z2509 113),Z3799,Z5471⟩,⟨⟨(R u29 Z1469 29),(R Z7084 u7 7),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2714 113),Z4476,(R Z5606 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5623,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1486 93),(R (R Z7100 u7 7) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2748,(R Z4518 u32 32)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5772,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1821,Z7625,Z1821,Z1821⟩,(R u63 (R u60 Z3005 60) 63),(R Z5000 u12 12)⟩,⟨⟨Z934,(R Z6264 u40 40),Z934,Z934⟩,Z2197,Z3467,(R (R (R Z5365 u32 32) u84 84) u103 103)⟩,⟨⟨(R u93 Z1281 93),Z6668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2514 113),Z3861,(R Z5494 u48 48)⟩⟩,⟨⟨⟨Z35,(R (R Z5658 u32 32) u48 48),Z35,Z35⟩,⟨(R u93 Z1531 93),(R (R Z7148 u7 7) u40 40),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2784,(R Z4656 u48 48)⟩,⟨⟨Z489,Z5841,Z489,Z489⟩,⟨(R Z1870 u108 108),Z7720,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u60 Z3062 60),(R (R Z5024 u12 12) u48 48)⟩,⟨⟨Z991,(R Z6420 u40 40),Z991,Z991⟩,Z2241,Z3575,(R (R Z5398 u48 48) u84 84)⟩,⟨⟨Z1343,(R (R Z6742 u4 4) u7 7),Z1343,Z1343⟩,(R u113 Z2549 113),Z3886,(R Z5527 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5700 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7172 u7 7) u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u24 Z2847 24),(R (R Z4950 u12 12) u84 84)⟩,⟨⟨Z554,(R (R Z6004 u4 4) u108 108),Z554,Z554⟩,⟨Z2068,(R Z7777 u108 108),Z2068,Z2068⟩,(R (R Z3181 u61 61) u64 64),(R Z5052 u12 12)⟩,⟨⟨(R u93 Z1088 93),Z6536,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u109 Z2325 109),Z3647,(R Z5432 u32 32)⟩,⟨⟨(R Z1383 u31 31),(R Z6845 u4 4),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u49 Z2587 49),(R Z4292 u84 84),Z5552⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5730 u32 32) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1761,Z7513,Z1761,Z1761⟩,(R u113 Z2934 113),(R Z4972 u12 12)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z6120 u7 7),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z2145,(R Z7821 u108 108),Z2145,Z2145⟩,(R (R Z3311 u124 124) u127 127),(R (R Z5335 u48 48) u84 84)⟩,⟨⟨Z1193,(R (R Z6604 u40 40) u108 108),Z1193,Z1193⟩,Z2469,Z3726,(R (R Z5456 u32 32) u103 103)⟩,⟨⟨Z1413,(R Z6876 u4 4),Z1413,Z1413⟩,(R u60 Z2646 60),(R Z4402 u48 48),Z5591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5634,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1492 93),(R (R Z7121 u7 7) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2763,(R Z4530 u32 32)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5784,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1848,(R Z7698 u108 108),Z1848,Z1848⟩,Z3041,(R (R Z5005 u12 12) u32 32)⟩,⟨⟨Z959,(R Z6292 u64 64),Z959,Z959⟩,Z2209,Z3496,(R (R Z5369 u32 32) u84 84)⟩,⟨⟨Z1304,Z6684,Z1304,Z1304⟩,(R u113 Z2518 113),Z3873,(R Z5501 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5667 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1535 93),(R (R Z7154 u7 7) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u63 Z2795 63),Z4680⟩,⟨⟨Z501,(R Z5853 u48 48),Z501,Z501⟩,⟨(R (R Z1946 u6 6) u40 40),Z7727,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,(R u60 Z3072 60),(R (R Z5030 u12 12) u103 103)⟩,⟨⟨Z998,Z6440,Z998,Z998⟩,(R (R Z2264 u12 12) u48 48),Z3591,(R Z5404 u84 84)⟩,⟨⟨Z1349,(R Z6793 u4 4),Z1349,Z1349⟩,(R u113 Z2553 113),(R (R Z4078 u12 12) u32 32),(R Z5533 u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5710 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7276 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2871,(R Z4956 u12 12)⟩,⟨⟨Z594,(R Z6020 u4 4),Z594,Z594⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z7781 u64 64) u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3197,(R Z5317 u84 84)⟩,⟨⟨(R u24 Z1108 24),Z6552,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2335 45),Z3672,(R Z5438 u48 48)⟩,⟨⟨Z1393,(R Z6850 u4 4),Z1393,Z1393⟩,(R u113 Z2602 113),(R Z4308 u84 84),(R (R Z5561 u48 48) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5738 u32 32) u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1770,Z7533,Z1770,Z1770⟩,(R u60 Z2958 60),(R Z4977 u12 12)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6140 u7 7) u40 40),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2156,(R (R Z7831 u64 64) u108 108),Z2156,Z2156⟩,(R (R Z3315 u124 124) u127 127),(R Z5342 u84 84)⟩,⟨⟨(R Z1198 u88 88),(R Z6620 u40 40),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R Z2484 u80 80) u108 108),Z3739,(R Z5460 u32 32)⟩,⟨⟨(R (R Z1434 u12 12) u32 32),(R (R Z6883 u4 4) u64 64),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,Z2660,(R Z4426 u32 32),(R Z5598 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5643 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z7128 u7 7),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2772,(R Z4538 u32 32)⟩,⟨⟨(R u65 Z447 65),(R Z5802 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1856,Z7702,Z1856,Z1856⟩,(R (R Z3048 u124 124) u127 127),(R (R Z5010 u12 12) u32 32)⟩,⟨⟨Z980,(R Z6376 u108 108),Z980,Z980⟩,Z2231,Z3505,(R Z5375 u84 84)⟩,⟨⟨Z1323,(R Z6700 u64 64),Z1323,Z1323⟩,(R u49 Z2523 49),Z3877,Z5511⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5683 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1590 93),(R Z7160 u7 7),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2834 u103 103) u127 127),Z4714⟩,⟨⟨Z512,(R (R Z5956 u4 4) u6 6),Z512,Z512⟩,⟨Z1963,Z7735,Z1963,Z1963⟩,(R (R u60 Z3077 60) u64 64),(R (R Z5037 u12 12) u48 48)⟩,⟨⟨(R u24 Z1007 24),Z6500,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u109 Z2313 109),Z3620,(R Z5413 u84 84)⟩,⟨⟨Z1355,(R Z6803 u4 4),Z1355,Z1355⟩,(R u113 Z2557 113),(R Z4262 u84 84),(R (R Z5537 u32 32) u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5715 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1723,Z7318,Z1723,Z1723⟩,Z2878,(R (R Z4961 u12 12) u48 48)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z6068 u6 6),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u109 Z2110 109),(R (R Z7797 u40 40) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3209,(R (R Z5322 u48 48) u84 84)⟩,⟨⟨Z1140,(R Z6572 u40 40),Z1140,Z1140⟩,(R u109 Z2358 109),Z3684,Z5445⟩,⟨⟨Z1401,(R (R Z6857 u4 4) u40 40),Z1401,Z1401⟩,(R u113 Z2612 113),(R Z4326 u32 32),(R Z5572 u48 48)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5745 u32 32) u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1800,Z7559,Z1800,Z1800⟩,Z2979,(R (R Z4986 u12 12) u48 48)⟩,⟨⟨Z894,Z6192,Z894,Z894⟩,⟨Z2182,Z7840,Z2182,Z2182⟩,Z3339,(R (R Z5352 u32 32) u84 84)⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),(R Z6636 u108 108),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,(R u113 Z2506 113),Z3793,Z5467⟩,⟨⟨Z1451,(R Z7029 u6 6),Z1451,Z1451⟩,(R (R Z2679 u84 84) u124 124),Z4462,(R Z5602 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5654 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1527 93),(R (R Z7138 u7 7) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2776,Z4566⟩,⟨⟨(R Z483 u12 12),(R Z5821 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1865 u108 108),(R Z7712 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u60 Z3055 60),(R Z5017 u12 12)⟩,⟨⟨(R Z985 u84 84),Z6396,(R Z985 u84 84),(R Z985 u84 84)⟩,(R Z2237 u108 108),Z3563,(R Z5380 u84 84)⟩,⟨⟨Z1333,(R (R Z6734 u4 4) u7 7),Z1333,Z1333⟩,(R u49 Z2528 49),Z3882,Z5522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1654 u88 88),(R Z7168 u7 7),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4943 u12 12) u84 84)⟩,⟨⟨Z542,(R Z5988 u4 4),Z542,Z542⟩,⟨Z1972,Z7756,Z1972,Z1972⟩,(R u109 (R u93 Z3151 93) 109),(R Z5043 u12 12)⟩,⟨⟨(R u93 Z1076 93),Z6520,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2318 109),Z3639,Z5425⟩,⟨⟨Z1360,(R Z6839 u4 4),Z1360,Z1360⟩,(R u49 Z2576 49),(R (R Z4270 u32 32) u84 84),Z5545⟩⟩,⟨⟨⟨Z176,(R Z5721 u32 32),Z176,Z176⟩,⟨Z1749,Z7364,Z1749,Z1749⟩,(R Z2891 u88 88),(R (R Z4968 u12 12) u32 32)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z6088 u6 6),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u109 Z2122 109),(R Z7809 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3304,(R Z5330 u84 84)⟩,⟨⟨Z1148,Z6588,Z1148,Z1148⟩,(R u109 Z2363 109),Z3710,Z5450⟩,⟨⟨Z1408,(R (R (R Z6868 u4 4) u64 64) u108 108),Z1408,Z1408⟩,(R u113 Z2616 113),Z4370,(R Z5579 u48 48)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5757,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1815,Z7582,Z1815,Z1815⟩,(R Z2995 u124 124),(R Z4993 u12 12)⟩,⟨⟨Z928,Z6212,Z928,Z928⟩,⟨(R Z2186 u108 108),(R Z7848 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3427,(R Z5359 u84 84)⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),(R (R Z6652 u64 64) u108 108),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R u113 Z2510 113),Z3823,(R (R Z5483 u48 48) u103 103)⟩,⟨⟨(R u29 Z1477 29),(R Z7086 u7 7),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2726 113),(R Z4496 u48 48),Z5610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5625 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1488 93),(R Z7105 u7 7),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2749,(R Z4520 u32 32)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5775,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1826,Z7630,Z1826,Z1826⟩,(R u63 (R u60 Z3006 60) 63),(R (R Z5002 u12 12) u32 32)⟩,⟨⟨Z936,(R Z6268 u108 108),Z936,Z936⟩,Z2198,Z3488,(R (R Z5366 u32 32) u84 84)⟩,⟨⟨(R u93 Z1286 93),(R Z6672 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2515 113),Z3864,Z5495⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5659 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z7150 u7 7) u40 40),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,Z2785,Z4660⟩,⟨⟨(R u78 Z496 78),(R Z5843 u48 48),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u45 Z1873 45),Z7721,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z3066 60),(R Z5025 u12 12)⟩,⟨⟨Z993,(R Z6424 u108 108),Z993,Z993⟩,(R u60 Z2245 60),Z3578,(R Z5399 u84 84)⟩,⟨⟨Z1344,(R (R Z6743 u4 4) u7 7),Z1344,Z1344⟩,(R u113 Z2550 113),(R (R Z4058 u12 12) u84 84),Z5528⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5703,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7239,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u24 Z2853 24),(R Z4953 u12 12)⟩,⟨⟨(R Z560 u79 79),(R Z6008 u4 4),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z2070,(R Z7778 u108 108),Z2070,Z2070⟩,(R (R Z3182 u61 61) u64 64),(R Z5313 u84 84)⟩,⟨⟨Z1091,(R Z6540 u40 40),Z1091,Z1091⟩,(R u109 (R Z2328 u77 77) 109),Z3649,Z5433⟩,⟨⟨Z1388,(R (R Z6847 u4 4) u64 64),Z1388,Z1388⟩,(R u49 Z2588 49),(R (R Z4294 u48 48) u84 84),(R Z5554 u48 48)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5733 u32 32) u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1762,Z7516,Z1762,Z1762⟩,(R u113 Z2939 113),(R Z4973 u12 12)⟩,⟨⟨(R (R (R u15 (R (R Z750 u7 7) u13 13) 15) u31 31) u47 47),(R Z6128 u7 7),(R (R (R u15 (R (R Z750 u7 7) u13 13) 15) u31 31) u47 47),(R (R (R u15 (R (R Z750 u7 7) u13 13) 15) u31 31) u47 47)⟩,⟨Z2150,(R Z7824 u108 108),Z2150,Z2150⟩,(R (R Z3312 u124 124) u127 127),(R Z5336 u84 84)⟩,⟨⟨(R Z1195 u88 88),(R Z6608 u40 40),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2475,Z3733,(R Z5457 u32 32)⟩,⟨⟨(R u60 Z1417 60),(R Z6878 u4 4),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2647,(R Z4404 u48 48),(R Z5593 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5636,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1493 93),(R Z7122 u7 7),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2764,(R Z4532 u32 32)⟩,⟨⟨(R u1 Z408 1),Z5796,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1850,Z7699,Z1850,Z1850⟩,Z3045,(R (R Z5006 u12 12) u32 32)⟩,⟨⟨Z960,Z6352,Z960,Z960⟩,(R Z2210 u47 47),Z3498,(R (R Z5371 u32 32) u84 84)⟩,⟨⟨Z1307,(R Z6688 u64 64),Z1307,Z1307⟩,(R u113 Z2519 113),Z3874,Z5504⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z7155 u7 7) u108 108),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u63 Z2796 63),(R Z4694 u48 48)⟩,⟨⟨(R u78 Z503 78),(R Z5855 u48 48),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1948 u6 6) u40 40),Z7730,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,(R (R u60 Z3073 60) u64 64),(R (R (R Z5031 u12 12) u48 48) u103 103)⟩,⟨⟨(R u24 Z1000 24),Z6444,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u45 Z2298 45),Z3593,(R Z5406 u84 84)⟩,⟨⟨Z1352,(R Z6795 u4 4),Z1352,Z1352⟩,(R u113 Z2554 113),(R (R Z4104 u12 12) u48 48),(R (R Z5534 u32 32) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5711 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7285,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2872,(R Z4957 u12 12)⟩,⟨⟨Z599,(R Z6024 u4 4),Z599,Z599⟩,⟨(R (R Z2080 u72 72) u103 103),Z7783,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3199,(R Z5318 u84 84)⟩,⟨⟨(R Z1120 u6 6),Z6560,(R Z1120 u6 6),(R Z1120 u6 6)⟩,(R u45 Z2337 45),Z3675,Z5439⟩,⟨⟨Z1394,(R Z6853 u4 4),Z1394,Z1394⟩,(R u113 Z2603 113),Z4314,(R Z5567 u48 48)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5739 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1788,Z7536,Z1788,Z1788⟩,(R u60 Z2959 60),(R (R Z4980 u12 12) u32 32)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6148 u7 7),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2159,(R (R Z7832 u64 64) u108 108),Z2159,Z2159⟩,Z3328,(R Z5345 u84 84)⟩,⟨⟨(R Z1199 u88 88),(R Z6624 u40 40),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R Z2486 u80 80) u108 108),Z3756,(R Z5462 u32 32)⟩,⟨⟨Z1440,(R (R (R Z6893 u6 6) u7 7) u40 40),Z1440,Z1440⟩,(R Z2675 u124 124),Z4442,(R Z5599 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5645 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1505 29),(R (R Z7130 u7 7) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2773,(R Z4540 u32 32)⟩,⟨⟨(R Z455 u77 77),Z5803,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1857,(R (R Z7705 u40 40) u108 108),Z1857,Z1857⟩,(R Z3049 u124 124),(R Z5012 u12 12)⟩,⟨⟨Z981,Z6380,Z981,Z981⟩,Z2232,Z3506,(R Z5376 u84 84)⟩,⟨⟨Z1327,(R Z6708 u64 64),Z1327,Z1327⟩,(R u49 Z2524 49),Z3878,Z5514⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5685 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z7161 u7 7),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R Z2835 u127 127),(R (R Z4937 u12 12) u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z5964 u4 4),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1966,Z7738,Z1966,Z1966⟩,(R (R u60 Z3078 60) u64 64),(R Z5038 u12 12)⟩,⟨⟨Z1042,(R Z6504 u40 40),Z1042,Z1042⟩,(R u109 Z2314 109),Z3632,(R Z5420 u32 32)⟩,⟨⟨Z1356,(R Z6807 u4 4),Z1356,Z1356⟩,(R u113 Z2558 113),(R Z4264 u84 84),(R Z5538 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5718 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1733,Z7330,Z1733,Z1733⟩,Z2880,(R Z4962 u12 12)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6072 u6 6) u40 40),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u109 Z2115 109),(R (R Z7801 u40 40) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z5323 u84 84)⟩,⟨⟨(R Z1142 u88 88),(R Z6576 u108 108),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 (R u78 Z2359 78) 109),Z3688,(R Z5446 u103 103)⟩,⟨⟨Z1404,(R (R Z6860 u4 4) u40 40),Z1404,Z1404⟩,(R u113 Z2613 113),(R Z4352 u48 48),Z5573⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z5748 u32 32),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1811,Z7564,Z1811,Z1811⟩,Z2990,(R Z4987 u12 12)⟩,⟨⟨Z906,Z6200,Z906,Z906⟩,⟨(R Z2183 u108 108),Z7844,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3341,(R Z5356 u84 84)⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R Z6640 u108 108),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,(R u113 Z2507 113),Z3794,(R Z5468 u48 48)⟩,⟨⟨(R (R Z1461 u84 84) u124 124),(R Z7034 u6 6),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R (R Z2680 u84 84) u124 124),(R Z4470 u32 32),(R (R Z5603 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5655 u32 32) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1528 93),(R Z7139 u7 7),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2781,(R Z4604 u48 48)⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z5823 u48 48) u103 103),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1867,(R Z7713 u108 108),Z1867,Z1867⟩,(R u60 Z3056 60),(R (R Z5021 u12 12) u103 103)⟩,⟨⟨(R Z986 u84 84),(R Z6400 u64 64),(R Z986 u84 84),(R Z986 u84 84)⟩,(R Z2238 u108 108),Z3566,(R Z5383 u84 84)⟩,⟨⟨Z1335,(R (R Z6738 u4 4) u7 7),Z1335,Z1335⟩,(R u49 Z2530 49),Z3883,Z5523⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5693 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1655 u80 80),(R (R Z7169 u7 7) u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2840,(R (R (R Z4944 u12 12) u84 84) u103 103)⟩,⟨⟨Z546,(R Z5992 u4 4),Z546,Z546⟩,⟨(R (R (R Z1999 u7 7) u40 40) u47 47),Z7761,(R (R (R Z1999 u7 7) u40 40) u47 47),(R (R (R Z1999 u7 7) u40 40) u47 47)⟩,Z3158,(R Z5045 u12 12)⟩,⟨⟨(R u93 Z1077 93),Z6524,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2320 109),Z3641,(R Z5426 u48 48)⟩,⟨⟨Z1368,(R (R Z6840 u4 4) u40 40),Z1368,Z1368⟩,(R u49 Z2577 49),(R Z4273 u84 84),(R Z5546 u48 48)⟩⟩,⟨⟨⟨Z182,(R Z5723 u32 32),Z182,Z182⟩,⟨Z1752,Z7390,Z1752,Z1752⟩,(R u113 Z2921 113),(R Z4969 u12 12)⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z6092 u6 6),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u109 Z2128 109),(R Z7810 u40 40),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3305,(R (R Z5332 u84 84) u103 103)⟩,⟨⟨(R u24 Z1155 24),Z6592,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 (R u78 Z2364 78) 109),Z3716,Z5452⟩,⟨⟨Z1410,(R Z6870 u4 4),Z1410,Z1410⟩,(R u113 Z2617 113),Z4374,Z5582⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5764 u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1817 u103 103),(R Z7598 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2996 u124 124),(R Z4996 u12 12)⟩,⟨⟨(R Z930 u84 84),Z6216,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2187,Z7849,Z2187,Z2187⟩,Z3462,(R Z5361 u84 84)⟩,⟨⟨(R u24 (R u8 Z1220 8) 24),Z6656,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,(R u113 Z2511 113),Z3830,(R Z5486 u103 103)⟩,⟨⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R Z7087 u7 7) u40 40),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,Z2731,Z4498,(R Z5612 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1489 93),(R (R Z7106 u7 7) u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2750,(R (R Z4524 u32 32) u103 103)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5779 u48 48),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1832,(R Z7631 u64 64),Z1832,Z1832⟩,(R u60 Z3009 60),(R (R Z5003 u12 12) u32 32)⟩,⟨⟨Z941,Z6272,Z941,Z941⟩,Z2199,Z3489,(R (R Z5367 u32 32) u84 84)⟩,⟨⟨(R u93 Z1292 93),Z6676,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2516 113),Z3866,Z5497⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5661 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1533 93),(R (R (R Z7151 u7 7) u40 40) u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2786,Z4666⟩,⟨⟨(R u78 Z497 78),(R Z5845 u48 48),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R Z1920 u103 103),Z7724,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z3067 60),(R Z5027 u12 12)⟩,⟨⟨(R u24 Z994 24),Z6428,(R u24 Z994 24),(R u24 Z994 24)⟩,(R u60 Z2250 60),Z3579,(R Z5401 u84 84)⟩,⟨⟨Z1347,(R (R Z6745 u4 4) u7 7),Z1347,Z1347⟩,(R u113 Z2551 113),(R Z4062 u12 12),Z5530⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5708 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7258 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2868,(R Z4954 u12 12)⟩,⟨⟨(R Z564 u79 79),(R Z6012 u4 4),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z2073,(R Z7779 u108 108),Z2073,Z2073⟩,(R Z3183 u61 61),(R Z5314 u84 84)⟩,⟨⟨Z1095,(R Z6544 u108 108),Z1095,Z1095⟩,Z2329,Z3651,Z5434⟩,⟨⟨Z1390,(R (R Z6848 u4 4) u40 40),Z1390,Z1390⟩,(R u49 Z2589 49),(R (R Z4296 u48 48) u84 84),Z5557⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z5734 u32 32),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1763,Z7519,Z1763,Z1763⟩,Z2946,(R (R Z4974 u12 12) u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6132 u7 7),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2151,(R Z7825 u108 108),Z2151,Z2151⟩,(R (R Z3313 u124 124) u127 127),(R Z5338 u84 84)⟩,⟨⟨(R Z1196 u88 88),(R Z6612 u40 40),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2482 u108 108),Z3735,(R Z5458 u32 32)⟩,⟨⟨(R u60 Z1422 60),(R Z6881 u4 4),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u60 Z2648 60),Z4406,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5638 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1495 93),(R Z7125 u7 7),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2769,(R (R Z4534 u32 32) u48 48)⟩,⟨⟨(R u65 Z434 65),Z5798,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1851,Z7700,Z1851,Z1851⟩,(R (R Z3046 u124 124) u127 127),(R (R (R Z5007 u12 12) u32 32) u48 48)⟩,⟨⟨Z962,Z6360,Z962,Z962⟩,(R Z2212 u47 47),Z3500,(R Z5373 u84 84)⟩,⟨⟨Z1321,Z6692,Z1321,Z1321⟩,(R u113 Z2521 113),Z3875,Z5509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1580 93),(R (R Z7156 u7 7) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u63 Z2807 63),(R Z4696 u48 48)⟩,⟨⟨(R u78 Z504 78),Z5858,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1954,(R Z7731 u64 64),Z1954,Z1954⟩,(R (R u60 Z3074 60) u64 64),(R (R Z5032 u12 12) u103 103)⟩,⟨⟨(R u24 Z1002 24),(R Z6448 u64 64),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u45 Z2299 45),Z3596,(R (R Z5408 u48 48) u84 84)⟩,⟨⟨Z1353,(R Z6797 u4 4),Z1353,Z1353⟩,(R u113 Z2555 113),(R Z4254 u84 84),(R Z5535 u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5712 u32 32) u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7290,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2874,(R Z4959 u12 12)⟩,⟨⟨Z605,(R (R Z6028 u4 4) u64 64),Z605,Z605⟩,⟨(R Z2082 u72 72),Z7784,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3207,(R (R Z5319 u84 84) u103 103)⟩,⟨⟨Z1127,Z6564,Z1127,Z1127⟩,(R u109 Z2356 109),Z3677,Z5441⟩,⟨⟨Z1395,(R (R Z6855 u4 4) u64 64),Z1395,Z1395⟩,(R u113 Z2604 113),Z4318,Z5568⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5741 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1789,(R Z7549 u108 108),Z1789,Z1789⟩,(R u60 Z2962 60),(R Z4982 u12 12)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6164 u7 7),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2160,Z7835,Z2160,Z2160⟩,Z3333,(R (R Z5347 u48 48) u84 84)⟩,⟨⟨Z1200,(R (R Z6628 u40 40) u64 64),Z1200,Z1200⟩,(R (R Z2487 u80 80) u108 108),Z3763,(R Z5465 u103 103)⟩,⟨⟨Z1442,(R (R Z6951 u6 6) u40 40),Z1442,Z1442⟩,(R (R Z2676 u84 84) u124 124),(R Z4452 u48 48),(R (R Z5600 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5648,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1507 29),(R Z7131 u7 7),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2774,(R Z4546 u32 32)⟩,⟨⟨Z459,(R Z5807 u48 48),Z459,Z459⟩,⟨Z1860,(R Z7706 u40 40),Z1860,Z1860⟩,(R (R Z3050 u124 124) u127 127),(R (R Z5013 u12 12) u103 103)⟩,⟨⟨(R Z983 u84 84),Z6388,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2235,Z3531,(R (R Z5377 u48 48) u84 84)⟩,⟨⟨Z1329,(R Z6712 u64 64),Z1329,Z1329⟩,(R u49 Z2525 49),Z3880,(R Z5516 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5688 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1639,(R Z7165 u7 7),Z1639,Z1639⟩,(R (R Z2837 u103 103) u127 127),(R (R (R Z4941 u12 12) u32 32) u84 84)⟩,⟨⟨(R Z536 u12 12),(R Z5976 u4 4),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1969,(R Z7751 u108 108),Z1969,Z1969⟩,(R u109 (R u93 Z3141 93) 109),(R Z5040 u12 12)⟩,⟨⟨(R u29 Z1044 29),(R Z6508 u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2315 109),Z3633,Z5421⟩,⟨⟨Z1357,(R Z6815 u4 4),Z1357,Z1357⟩,Z2574,(R Z4266 u84 84),(R Z5540 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5719 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1735,Z7344,Z1735,Z1735⟩,Z2883,(R Z4964 u12 12)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6080 u6 6),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u109 Z2116 109),(R Z7805 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z5325 u84 84)⟩,⟨⟨(R Z1143 u88 88),Z6580,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2360 109),Z3707,Z5447⟩,⟨⟨Z1406,(R (R Z6863 u4 4) u108 108),Z1406,Z1406⟩,(R u113 Z2614 113),Z4354,Z5575⟩⟩,⟨⟨⟨(R u78 Z281 78),Z5754,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1813 u103 103),(R Z7565 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2993 u124 124),(R (R Z4991 u12 12) u32 32)⟩,⟨⟨Z907,(R Z6204 u40 40),Z907,Z907⟩,⟨(R Z2184 u108 108),(R Z7845 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3413,(R Z5357 u84 84)⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),(R Z6644 u108 108),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,(R u113 Z2508 113),Z3795,Z5469⟩,⟨⟨(R (R Z1463 u84 84) u124 124),(R Z7066 u7 7),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2708 113),Z4474,(R Z5604 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5656 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z7142 u7 7),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,Z2782,Z4606⟩,⟨⟨(R u78 Z486 78),(R (R Z5828 u48 48) u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1868 u108 108),(R Z7715 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u60 Z3060 60),(R Z5022 u12 12)⟩,⟨⟨Z988,Z6408,Z988,Z988⟩,(R Z2239 u108 108),Z3570,(R (R Z5385 u48 48) u84 84)⟩,⟨⟨Z1336,(R (R Z6739 u4 4) u7 7),Z1336,Z1336⟩,(R u49 Z2531 49),Z3884,(R Z5524 u103 103)⟩⟩,⟨⟨⟨Z88,Z5694,Z88,Z88⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7170 u7 7),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2841,(R (R (R Z4947 u12 12) u48 48) u84 84)⟩,⟨⟨Z547,(R Z5996 u4 4),Z547,Z547⟩,⟨(R (R (R Z2001 u7 7) u40 40) u47 47),(R Z7773 u40 40),(R (R (R Z2001 u7 7) u40 40) u47 47),(R (R (R Z2001 u7 7) u40 40) u47 47)⟩,(R (R Z3179 u61 61) u64 64),(R (R Z5047 u12 12) u48 48)⟩,⟨⟨(R u93 Z1082 93),Z6528,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2322 109),Z3642,Z5427⟩,⟨⟨Z1380,(R (R Z6841 u4 4) u108 108),Z1380,Z1380⟩,(R u49 Z2578 49),(R Z4274 u84 84),Z5547⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5726 u32 32) u103 103),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1759,Z7490,Z1759,Z1759⟩,(R u113 Z2928 113),(R Z4970 u12 12)⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z6100 u6 6) u64 64),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z2133,(R Z7815 u40 40),Z2133,Z2133⟩,Z3306,(R Z5333 u84 84)⟩,⟨⟨Z1186,Z6596,Z1186,Z1186⟩,(R u109 (R u78 Z2365 78) 109),Z3719,(R Z5454 u32 32)⟩,⟨⟨Z1411,(R Z6871 u4 4),Z1411,Z1411⟩,Z2628,(R Z4378 u32 32),(R Z5587 u32 32)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5769 u48 48),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1818,Z7599,Z1818,Z1818⟩,(R Z2998 u124 124),(R (R Z4997 u12 12) u48 48)⟩,⟨⟨(R Z932 u84 84),Z6224,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z2188 u108 108),(R Z7851 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3463,(R (R Z5363 u32 32) u84 84)⟩,⟨⟨(R (R u24 Z1223 24) u32 32),Z6660,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,(R u113 Z2512 113),Z3854,(R Z5489 u48 48)⟩,⟨⟨(R u93 Z1484 93),(R Z7093 u7 7),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2734,(R Z4514 u32 32),Z5613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17167 ok17167)
