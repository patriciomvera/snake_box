import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s31871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8560262118987189125158) (lf 57349)) (node (lf 121506572181645) (lf 1144013269854748707) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 810742494416699432) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130531062167699512) (lf 1990885) (lf 1990885))) (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 6346382606463792283672) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 9371900847131911159852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126030764565946538) (lf 101164197019656) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11745222795) (lf 810733699330375708) (lf 11745222795) (lf 11745222795)) (node (lf 368681) (lf 9371810764144247308312) (lf 368681) (lf 368681)) (node (lf 64327403610133) (lf 9371954895824997842998) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 891794095449096212) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836371463) (lf 123151745089571) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 9371810766343270563868) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441666201) (lf 882790749048438804) (lf 119311441666201) (lf 119311441666201)) (node (lf 3547567) (lf 17181474884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3342667) (lf 1153051259327840312) (lf 1204363)) (node (lf 8191210140077751713934) (lf 1008906378532118582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 954862082686615592) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 972886377069330459) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803497552822404) (lf 89620398538776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7181017131) (lf 7379409281792660979736) (lf 7181017131) (lf 7181017131)) (node (lf 48933166948361) (lf 9371765740242601426990) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718439) (lf 882780299124572168) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1008892084880695324) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 7084261378811794538524) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 9371954905720602493000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580601) (lf 7231862349700968775702) (lf 16443580601) (lf 16443580601))) (node (node (lf 118208171532423) (lf 864785690951942188) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 900806791724859422) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 12349300792) (lf 1827027) (lf 1827027)) (node (lf 3293461) (lf 134154915053656) (lf 3293461) (lf 3293461)))) (node (node (node (lf 78582687194285503361908741) (lf 3375457) (lf 1153055658313941062) (lf 78582687194285503361908741)) (node (lf 88255274414894044026257412) (lf 1144019866924613667) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1144037459110920232) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 130852286480464) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155211) (lf 864774695634100248) (lf 1155211) (lf 1155211)) (node (lf 130304812884133) (lf 6715389545532692463640) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258756) (lf 7084369478396991160372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224480056519836713138) (lf 6051207674188580175886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 819744752982736926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 6641602571436743295004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 140747891343368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25502253116) (lf 107763145932836) (lf 25502253116) (lf 25502253116))) (node (node (lf 31337759285257) (lf 878301994572759086) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 7379481342685233922078) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 16846258284) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 7969741127546529169444) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 1008922875703066708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295801989) (lf 7379517379178834346028) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 5534689829625983565832) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750407) (lf 1144003925751349272) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 7084360455804573614104) (lf 61026049777679) (lf 61026049777679)) (node (lf 14899789966) (lf 8265105214304626065460) (lf 14899789966) (lf 14899789966)) (node (lf 69826975162455) (lf 108861583835156) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136283269) (lf 1144003926154002462) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 6715425576528734748700) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603545) (lf 698140415144149006) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 17181229094) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878684850667668) (lf 864790088797028387) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575901) (lf 7379562407478526738462) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 140748495478820) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 8560262117887677497380) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1153051258119880742) (lf 155659)) (node (lf 990895282651873420) (lf 864791188510081078) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 1008900880973791272) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 138001863278660) (lf 1990887) (lf 1990887))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2751766537) (lf 7084252369413516525592) (lf 2751766537) (lf 2751766537)) (node (lf 57729259987013) (lf 6715425586424339398702) (lf 57729259987013) (lf 57729259987013)) (node (lf 893029) (lf 127552476479496) (lf 893029) (lf 893029))) (node (node (lf 11745353871) (lf 878301993364799516) (lf 11745353871) (lf 11745353871)) (node (lf 3691421747) (lf 9371846792941266337816) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 9371846814931498893376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577896665) (lf 90170020102166) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615582834835) (lf 139648916504616) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 9371846795140289593372) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 738675561106538518) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 134153707094086) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 8560181070686570725444) (lf 7158066364012550996100)) (node (lf 352291) (lf 1144021519950659638) (lf 352291) (lf 352291)) (node (lf 9371810785588483047582) (lf 963870381587218472) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 1130531063107223622) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 774708756306296856) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 9371657641756916432920) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983726) (lf 8560181037701221892104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944596496403) (lf 1144000075715338268) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 8264852999531353325596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 10402988040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248755897) (lf 1153022669743390742) (lf 17248755897) (lf 17248755897))) (node (node (lf 7895918115861830975622) (lf 954857684640227372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 6420241643651337650206) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 16845930564) (lf 1728667) (lf 1728667)) (node (lf 3375385) (lf 130857453863016) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 1071986461069115472) (lf 13221568645)) (node (lf 1026919682631049378) (lf 954873085252239432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 7379481350381815316524) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1044953871208480856) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246853) (lf 900809545872900120) (lf 10537246853) (lf 10537246853)) (node (lf 1062944631225090188) (lf 7895981166252251250712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296242312) (lf 7379562419573154644020) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852433461) (lf 6789140487533087719438) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 878307491057238046) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796967) (lf 7822194192156302082076) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 747682759690207244) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244697662) (lf 127554355527716) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10330428896601853558792) (lf 878307492130979886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564827) (lf 9371729702649489375262) (lf 1564827) (lf 1564827)) (node (lf 1826975) (lf 16846340214) (lf 1826975) (lf 1826975)) (node (lf 3260709) (lf 1153012775078117412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (node (lf 819750800901554310) (lf 1144030864524427348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027664485213765386246) (lf 9371765739143089799212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 7305577260705321746440) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997190170861574) (lf 711654507528044572) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071961176664260774) (lf 8264952076524132401176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223433) (lf 7822284278442500816950) (lf 6510223433) (lf 6510223433)) (node (lf 17114783987) (lf 17181081620) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230218758660702340) (lf 98966985670696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 747682759824424974) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 127555697705016) (lf 3195139) (lf 3195139))) (node (node (lf 237595) (lf 900818892459933748) (lf 237595) (lf 237595)) (node (lf 499765) (lf 9371810767442782191646) (lf 499765) (lf 499765)) (node (lf 843877) (lf 91269867634726) (lf 843877) (lf 843877)) (node (lf 3178809) (lf 8707908128071660404772) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1153030368606601272) (lf 1106053)) (node (lf 1288063580369010710) (lf 954863187500105782) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8523341871) (lf 900815587817930792) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 1130531062973005892) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152083657170948) (lf 3539327) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 57727112224777) (lf 8264843990133075312664) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 7896017207143898185774) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 1153011673687425032) (lf 15906676909) (lf 15906676909))) (node (node (lf 9530605704) (lf 878307490923020316) (lf 9530605704) (lf 9530605704)) (node (lf 12282388627) (lf 8265105198911463276568) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 8265105220901695832128) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001657) (lf 10066984982) (lf 17249001657) (lf 17249001657))) (node (node (lf 118208171548823) (lf 783720904101576748) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 8265105201110486532124) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272217) (lf 85222218137622) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 15570108496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 140750642348100) (lf 2483101701)) (node (lf 1400995) (lf 954868679756480547) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 954873077803057192) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 1107994370387132486) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888517) (lf 878297595049787416) (lf 24740957888517) (lf 24740957888517)) (node (lf 3020251149) (lf 864774695634141208) (lf 3020251149) (lf 3020251149)) (node (lf 110514274869385) (lf 8265042160611307880494) (lf 110514274869385) (lf 110514274869385)) (node (lf 909417) (lf 1153051256106614792) (lf 909417) (lf 909417))) (node (node (lf 15944596496389) (lf 774708756708950046) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 810733698323644444) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1130494775062216712) (lf 48934106587159) (lf 48934106587159)) (node (lf 1108019664322756792) (lf 972859988790345750) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7896026205551422750854) (lf 1008900885470511148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499739) (lf 7379472335485979164702) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 1269840) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 135255768875116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 8781713156148537688168) (lf 11074183301)) (node (lf 1368103) (lf 1008916274136809539) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 9371729710346070769708) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798631) (lf 1130533264412213352) (lf 7986798631) (lf 7986798631))) (node (node (lf 1286285) (lf 954846689523949592) (lf 1286285) (lf 1286285)) (node (lf 1433647) (lf 6715398552731947221016) (lf 1433647) (lf 1433647)) (node (lf 15839494340) (lf 9371810779537410097204) (lf 15839494340) (lf 15839494340)) (node (lf 16443547861) (lf 8560027918612425900046) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 954852741804097566) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 6641611578635998052380) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 85221547048972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106334) (lf 135250937036836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094462601) (lf 963865988708352046) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056371) (lf 7896017198347805163550) (lf 2056371) (lf 2056371)) (node (lf 193520556769360) (lf 747687708499165220) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211559) (lf 1153022670682914852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 8265006130714777223212) (lf 14430052551) (lf 14430052551)) (node (lf 13282128667113555558440) (lf 82472499068936) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480967) (lf 107212853018652) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 7822239225953552613400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 7822320307239519846454) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 6789149498030877360148) (lf 17114783959) (lf 17114783959))) (node (node (lf 17044108140563) (lf 105564055535656) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 7822239228152575868956) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 1044920335231418382) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3285391) (lf 135252279214136) (lf 3285391) (lf 3285391))) (node (node (lf 1302683) (lf 954862082686738484) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 9371846796239801221150) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 1130531060959739942) (lf 942183) (lf 942183)) (node (lf 3391803) (lf 828753596270444582) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1153040264211398712) (lf 1597573)) (node (lf 855771350710796430) (lf 963870381587324982) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 1144009971319816232) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778629) (lf 878287699444989976) (lf 10268778629) (lf 10268778629)) (node (lf 57728185999369) (lf 6420178589958019465240) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 7379517380278345973806) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523735087) (lf 7969822176946659196936) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 954848888547205148) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 6346391615862070296604) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 8265096218100487585864) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985321) (lf 135249997512726) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615985488019) (lf 819749701120606252) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 783713199668396062) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 11007123492) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 2097232) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 972886377069412422) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 963875879145439267) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922748) (lf 963886874261880872) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 138003205521488) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206988891270258698) (lf 878300893584719896) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7315234853) (lf 1008889885857480728) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906181) (lf 9371900848231422787630) (lf 128107668906181) (lf 128107668906181)) (node (lf 893009) (lf 135249326424076) (lf 893009) (lf 893009))) (node (node (lf 46732801155093) (lf 878297595452440606) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 963856087935942684) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 137997836746760) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1153040261929697302) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346069) (lf 1144008871808360492) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834534455200006170) (lf 9371720695450234617886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 16846094424) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 17181868148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 1144024269602144328) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295834821) (lf 7896017206044386557996) (lf 14295834821) (lf 14295834821)) (node (lf 16577798375) (lf 1130534364192292972) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 963877532842246168) (lf 11610988677) (lf 11610988677)) (node (lf 7449468967) (lf 7895990173451506008088) (lf 7449468967) (lf 7449468967)) (node (lf 129757137633420) (lf 9371846808334429126708) (lf 129757137633420) (lf 129757137633420)) (node (lf 1103514964915290292) (lf 7969669061156398088212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 963877533244899358) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258007) (lf 7822203199355556839452) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1071941932861472780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 118758396592166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119307280490633) (lf 1144009973803499566) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150015983770) (lf 7379517371482252951582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 1044925283906158628) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162411) (lf 1153029267752779812) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 1144037459110920259) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 8265042159511796252716) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 7969669054559328321544) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302671) (lf 783715955829489692) (lf 1302671) (lf 1302671)) (node (lf 4362461225) (lf 7379562404179991855128) (lf 4362461225) (lf 4362461225)) (node (lf 8929188018558074372242) (lf 7896161326730020814902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 1153022669609173012) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 116561319460904) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7379562406379015110684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764505) (lf 9932333076) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375365) (lf 118760409858116) (lf 3375365) (lf 3375365))) (node (node (lf 1279055281468424212) (lf 963877534721294388) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058205) (lf 8265105202209998159902) (lf 12685058205) (lf 12685058205)) (node (lf 548899) (lf 882806692436803640) (lf 548899) (lf 548899)) (node (lf 3375425) (lf 9076626837863919976486) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 9076770953051996094502) (lf 90117)) (node (lf 846763051944411276) (lf 1144013272338382900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 819749693805658152) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 891820488761327684) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 6420169582758764707864) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 107761266884616) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 878300893853155356) (lf 96217938911367) (lf 96217938911367)) (node (lf 532525) (lf 7822320290746845429784) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 7822320312737077985344) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1044916484390387732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 123156241842216) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 7822320292945868685340) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 137998642053140) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 13288210502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3391829) (lf 1153055657374416952) (lf 1597579)) (node (lf 1335331) (lf 1008913531129298998) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1008905279020367912) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 972886381565771846) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 83567380332568) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 7822131139562495524888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7379562416274619760686) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 8560172030501967134728) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 7379409283991684235292) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 9371909876321398472788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443449529) (lf 7305649325995941199894) (lf 16443449529) (lf 16443449529))) (node (node (lf 118209782210711) (lf 900814488306286627) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 954849988058611742) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 16845832248) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 135254426697816) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 140751984590928) (lf 9463472261)) (node (lf 99517413499013) (lf 1144019866924638272) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 6641611587432091074604) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 864780748853870616) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 7379517383576880857140) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 819741998096760862) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 6715389547731715719196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 698139315498287116) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914994790460) (lf 108862657576996) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945329673) (lf 864786790262095907) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056381) (lf 7822203200455068467230) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 15973179502) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3178869) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 1008922871206674499) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369543813) (lf 7822239236948668891180) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 1143997876692082712) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384971431) (lf 7379508360984463310872) (lf 131403384971431) (lf 131403384971431)) (node (lf 15973531790) (lf 9371909858729212428340) (lf 15973531790) (lf 15973531790)) (node (lf 69826975031351) (lf 118757188632596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6641530511650192507012) (lf 1144001175226966046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 7084360458003596869660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 10403037198) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304291655872) (lf 108863999754296) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 7969822186296669536392) (lf 864790095440904244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532541) (lf 7822284265248361283614) (lf 532541) (lf 532541)) (node (lf 140752589668572) (lf 828753601303609382) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 8707836070477622345764) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3260741) (lf 882806687403638840) (lf 548875)) (node (lf 8117414155484147122316) (lf 878307492667850806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1144008871808172072) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 972885282054144068) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7046766629) (lf 7379400274593406222360) (lf 7046766629) (lf 7046766629)) (node (lf 40136939708425) (lf 7084360467899201519662) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 134149546344456) (lf 892973) (lf 892973))) (node (node (lf 9597722761) (lf 864776894657355804) (lf 9597722761) (lf 9597722761)) (node (lf 12282405043) (lf 7896161310237346398232) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 7896161332227578953792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896633) (lf 101165136543766) (lf 16577896633) (lf 16577896633))) (node (node (lf 118207768879251) (lf 139646432993320) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772715033) (lf 7896161312436369653788) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307448473) (lf 747682760361295894) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326217) (lf 135253218738246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1153030369411907652) (lf 1089541)) (node (lf 417827) (lf 900825483422728227) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1008906378532012072) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1071965573368102982) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 774702703288090648) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 783709901133512728) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485861384) (lf 9371810776238875213870) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976913) (lf 1153030365385375752) (lf 7449976913) (lf 7449976913))) (node (node (lf 29138736029715) (lf 1144021518205829148) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568025198314593337364) (lf 9371657643955939688476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 16845438984) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15638143161) (lf 882787995705966614) (lf 15638143161) (lf 15638143161))) (node (node (lf 7896026205551489900690) (lf 963864884028997667) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 6641602572536254922782) (lf 12953526425) (lf 12953526425)) (node (lf 1126021967398977690) (lf 13288128539) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3408153) (lf 135255500439656) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 140753863868496) (lf 10000375941)) (node (lf 1026915284114751620) (lf 963880277192015939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 7822203208151649861676) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1130531064315183192) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988677) (lf 900803493190197272) (lf 11610988677) (lf 11610988677)) (node (lf 1062952877763674252) (lf 8264916047727113371672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1486246156182241290) (lf 7822284277342989189172) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13724904574675183108148) (lf 7231862345302922264590) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670547) (lf 900806791724818462) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796951) (lf 7895981168451274506268) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 828747552983023628) (lf 118211661586583) (lf 118211661586583)) (node (lf 210015244632126) (lf 129753378816036) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10330573028832560988180) (lf 900827139535339566) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056383) (lf 7084360459103108497438) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 2097179) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 7969822192339821985828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3309941) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981531652258) (lf 1144030862041055299) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 7379562415175108132908) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 666607517010395144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 878288799225069596) (lf 10671480971) (lf 10671480971)) (node (lf 1071952929991475342) (lf 9371756720948718764056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 7896071254737473241142) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 6125057704176870785044) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957683957892) (lf 107214463729704) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 8264952078723155656732) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 882790748645785614) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 129754720993336) (lf 3219847) (lf 3219847))) (node (node (lf 253979) (lf 900818886352986164) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 7822320294045380313118) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 137999850012710) (lf 942181) (lf 942181)) (node (lf 3211577) (lf 8781695104366632828964) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1044936275599687736) (lf 1138821)) (node (lf 1288063580369010702) (lf 954863182198366262) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8523341855) (lf 954858784151683112) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 1071964473856475204) (lf 1925283) (lf 1925283))) (node (node (lf 10268778631) (lf 98966985793588) (lf 10268778631) (lf 10268778631)) (node (lf 3825541129) (lf 9371648634557661675544) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745223) (lf 8264952088618760306734) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833233580) (lf 1153012773199069192) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1163404) (lf 900805692213452828) (lf 1163404) (lf 1163404)) (node (lf 16308953267) (lf 9371909843336049639448) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 9371909865326282195008) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577798361) (lf 118757322850326) (lf 16577798361) (lf 16577798361))) (node (node (lf 100615582834823) (lf 810742494416699427) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953443865) (lf 9371909845535072895004) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 137998776270870) (lf 14564270233) (lf 14564270233)) (node (lf 3326221) (lf 15838576720) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 1153040265016705092) (lf 4630585349)) (node (lf 1466531) (lf 954868685058244672) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 963880277192015912) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 140750776483867) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652997285959254020) (lf 810731499300347928) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7315234859) (lf 900803493189976088) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906183) (lf 9371846805035894243374) (lf 128107668906183) (lf 128107668906183)) (node (lf 909393) (lf 1153055654153191432) (lf 909393) (lf 909393))) (node (node (lf 29139004497941) (lf 783713199668355102) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 819740897712603164) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153055660596461752) (lf 1044917583902015510) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1253401) (lf 1008900880973979692) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 7822194193255813709854) (lf 516147) (lf 516147)) (node (lf 1810645) (lf 2056272) (lf 1810645) (lf 1810645)) (node (lf 3440925) (lf 17181802604) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 1153055660864077932) (lf 13221666949)) (node (lf 30239724216359) (lf 1008916280780783688) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 7084360466799689891884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 1071984265065775208) (lf 6912794663) (lf 6912794663))) (node (node (lf 1417357) (lf 954870333587488792) (lf 1417357) (lf 1417357)) (node (lf 3154468879) (lf 7084333434206809341976) (lf 3154468879) (lf 3154468879)) (node (lf 14765555852) (lf 7822320306140008218676) (lf 14765555852) (lf 14765555852)) (node (lf 16443547829) (lf 9002749776382260445198) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525703317) (lf 954849988058832926) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 6715398554930970476572) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 972862741059141644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106302) (lf 17181212708) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280507017) (lf 963877534318641198) (lf 119307280507017) (lf 119307280507017)) (node (lf 1400987) (lf 8264952079822667284510) (lf 1400987) (lf 1400987)) (node (lf 23623114840) (lf 828752501791981604) (lf 23623114840) (lf 23623114840)) (node (lf 3227943) (lf 7969876235535350530084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 2751782949) (lf 1144031964036055126) (lf 2751782949) (lf 2751782949)) (node (lf 13490512007) (lf 9371810775139363586092) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 6789077433839769534472) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 3154485289) (lf 7896026202248525037592) (lf 3154485289) (lf 3154485289)) (node (lf 16309215443) (lf 7896107283534492270646) (lf 16309215443) (lf 16309215443)) (node (lf 17114783927) (lf 9002758786880050085908) (lf 17114783927) (lf 17114783927))) (node (node (lf 47830433718291) (lf 109962102112296) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 7896026204447548293148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 1071941932995690510) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 17181376568) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 963869282075574307) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 7896161313535881281566) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 1071947981182058534) (lf 843843) (lf 843843)) (node (lf 3506491) (lf 8560118003799113007142) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 8707908139066776682552) (lf 1204359)) (node (lf 999886538786652302) (lf 963877534855512118) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 819754091852234792) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 140750642962500) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 734173610880778264) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 6641539518842936737816) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 7822239238048180518958) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 8560117987306438590472) (lf 17114718443) (lf 17114718443))) (node (node (lf 82814444134824463330082835) (lf 954870333855924252) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 9371900862525073948744) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985305) (lf 17181098006) (lf 17248985305) (lf 17248985305))) (node (node (lf 118208171532435) (lf 878301994438541356) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 810734797835272222) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 16845668388) (lf 1810643) (lf 1810643)) (node (lf 3490067) (lf 127557845188696) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 1044943972181082182) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 963875879145463872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 1008922871206674472) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 127553751547984) (lf 16443547845) (lf 16443547845))) (node (node (lf 1206988891270258692) (lf 819744752580083736) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234829) (lf 1143997876691861528) (lf 7315234829) (lf 7315234829)) (node (lf 119310502109321) (lf 8265105211006091182126) (lf 119310502109321) (lf 119310502109321)) (node (lf 860241) (lf 7231862344203410636812) (lf 860241) (lf 860241))) (node (node (lf 29139004465157) (lf 810737553727979550) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 1008892084880736284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788998) (lf 1130531058946473992) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25502318700) (lf 1153051257046138902) (lf 25502318700) (lf 25502318700))) (node (node (lf 31337759301641) (lf 810743601377476654) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 6641611579735509680158) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 15570526312) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 17181884534) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 963886879429279828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369576645) (lf 8264952087519248678956) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 1130538762775740532) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611119757) (lf 1008889885857701912) (lf 11611119757) (lf 11611119757)) (node (lf 7449468943) (lf 8264925054926368129048) (lf 7449468943) (lf 7449468943)) (node (lf 14966907023) (lf 7896161325630509187124) (lf 14966907023) (lf 14966907023)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 1008895937332641822) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 7895990175650529263644) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 17249067233) (lf 127554489745446) (lf 17249067233) (lf 17249067233))) (node (node (lf 119309428007049) (lf 1144009971319988270) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 7822239229252087496734) (lf 1548349) (lf 1548349)) (node (lf 141302345474265) (lf 1071946881670430756) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375413) (lf 7969885242734605287460) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 3825541159) (lf 1144037463741677664) (lf 3825541159) (lf 3825541159)) (node (lf 14430036103) (lf 9371846803936382615596) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 8559964864919107715080) (lf 16040960235) (lf 16040960235))) (node (node (lf 1433743) (lf 783712101566103580) (lf 1433743) (lf 1433743)) (node (lf 385065) (lf 7822284261949826400280) (lf 385065) (lf 385065)) (node (lf 1744981) (lf 8265096208204882935862) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 7305793440084505690132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650327059) (lf 117658683621416) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 10403086356) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 127556503011396) (lf 3416479) (lf 3416479))) (node (node (lf 1279055281468424204) (lf 1008905283517022260) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12684992669) (lf 9371909846634584522782) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 138001057972280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 1153022670817132582) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 1153040263003439142) (lf 548869)) (node (lf 990878240020267148) (lf 1144013269854871604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 900814488306286632) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131))) (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 6641530511643681980440) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 9371909854331165917228) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 108860778528776) (lf 893035) (lf 893035))) (node (node (lf 10671480967) (lf 819744752848519196) (lf 10671480967) (lf 10671480967)) (node (lf 532521) (lf 7896107267041817853976) (lf 532521) (lf 532521)) (node (lf 12544308436063486623812) (lf 7896107289032050409536) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9372058511608756486326) (lf 9003056024455457079316) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84023517546404981246148614) (lf 123151745310760) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 7896107269240841109532) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622493385) (lf 10066550806) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3424597) (lf 891820483728162884) (lf 1335443)) (node (lf 303139) (lf 1144014371850010678) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 864791188308672552) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1130522267014070342) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 107212584583192) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 7895918115857467949080) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 7822284274044454305838) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911023) (lf 1153029265873731592) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 7822131141761518780444) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248887001) (lf 8560027923010472411158) (lf 17248887001) (lf 17248887001))) (node (node (lf 118209782145159) (lf 954857684640038947) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 1008893184392364062) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 13153894427) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 17181638744) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 1062977062656868432) (lf 10000343173)) (node (lf 125906229502117) (lf 954873083104755784) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 6715398563727063498796) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 138005084799056) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537246859) (lf 864774695835664408) (lf 10537246859) (lf 10537246859)) (node (lf 846771849111306380) (lf 7379472332187444281368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044945627757707400) (lf 8264961099116549947444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679221) (lf 135249460641806) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190675) (lf 878301993499017246) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 7084324429206577840156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 10403020812) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 11006509092) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846101) (lf 864786796906020910) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 7895990176750040891422) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 16509747227) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 1008922877850550356) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 7896026213243641315372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 6789068426640514777096) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215988393071165446) (lf 1144021517937393688) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 131403384938639) (lf 7822230218754297856024) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973728398) (lf 9371954894725486215220) (lf 15973728398) (lf 15973728398)) (node (lf 13798732086116386390102) (lf 134150351650836) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822122132367603810436) (lf 94568939094056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730988573316399126) (lf 7379508363183486566428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 16845488142) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 12348686392) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667656) (lf 864790088998453300) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 7896071241543333707806) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668568) (lf 882796796832153638) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424567) (lf 9076770951952484466724) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 8560172056890246201400) (lf 548883)) (node (lf 1302559) (lf 900819985864613942) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 810743593928343592) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 1130522266879852612) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869319544422404) (lf 3441023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 7822122132363240767512) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 7379508373079091216430) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 135249057988616) (lf 7315693613) (lf 7315693613))) (node (node (lf 9530605704) (lf 864780749122306076) (lf 9530605704) (lf 9530605704)) (node (lf 12148170899) (lf 8265096191712208519192) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 8265096213702441074752) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249001705) (lf 107762206408726) (lf 17249001705) (lf 17249001705))) (node (node (lf 87421443301511) (lf 139651063988264) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542185) (lf 8265096193911231774748) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368537) (lf 882790749182656534) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 17181491270) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3490135) (lf 972885277557784644) (lf 872488965)) (node (lf 1351843) (lf 900825483422752832) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 900825483422728232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733))) (node (node (lf 765696608578928779) (lf 783715955561054232) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 15772016811) (lf 810731499300388888) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 7822320302841473335342) (lf 119310502125765) (lf 119310502125765)) (node (lf 909421) (lf 1044909887320621064) (lf 909421) (lf 909421))) (node (node (lf 29139004465171) (lf 89620801191966) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 774704900767809564) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367)) (node (lf 1153056760913526968) (lf 8560172038198548529174) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7896026202252887867526) (lf 963864884029186092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 6715389548831227346974) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 13288824902) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 17181769832) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 1153051261475323992) (lf 11074117765)) (node (lf 1026919682161262724) (lf 963880284506996808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 7895990184446622285868) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130534362850115672) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155205) (lf 900827138058944536) (lf 1155205) (lf 1155205)) (node (lf 8707709974640019669132) (lf 9371720692151699734552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906414733) (lf 7896071253637961613364) (lf 15906414733) (lf 15906414733)) (node (lf 16443662549) (lf 7305649321597894688782) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283283) (lf 900806791725080606) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508531) (lf 8264916049926136627228) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116066455) (lf 882790748511567884) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563640382) (lf 130852890460196) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84628054252196339615170568) (lf 954858789453594670) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466539) (lf 7379508364282998194206) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 2097307) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 8560118002699601379364) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3162487) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 1144030866671910996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 7822284272944942678060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7969660047360073564168) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 89620666974236) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 7084369463003828371480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 8265006136212335362102) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 7969732111551181389844) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230220957885309060) (lf 100066497314856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 9371756723147742019612) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 85221681266702) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 130854232637496) (lf 3227907) (lf 3227907))) (node (node (lf 221203) (lf 900827139937992756) (lf 221203) (lf 221203)) (node (lf 499757) (lf 7896107270340352737310) (lf 499757) (lf 499757)) (node (lf 827459) (lf 972868789379727398) (lf 827459) (lf 827459)) (node (lf 3277113) (lf 9076843009546522525732) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1071957873766563896) (lf 1204357)) (node (lf 10551816850382935736334) (lf 954870335600754742) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 963865983540641832) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 1098986071620747332) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 734172511369134104) (lf 13490004103) (lf 13490004103)) (node (lf 7046897705) (lf 711652306692849688) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964745) (lf 9371756733043346669614) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999))) (node (node (lf 1163400) (lf 900827138327379996) (lf 1163400) (lf 1163400)) (node (lf 16308920467) (lf 9371954879332323426328) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 9371954901322555981888) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577798329) (lf 127553416003606) (lf 16577798329) (lf 16577798329))) (node (node (lf 118207768879239) (lf 810742501865848876) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511025036863824265240) (lf 9371954881531346681884) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8265118743802991411352) (lf 972862741730230294) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3162383) (lf 15972810832) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1153051260133146692) (lf 1409392645)) (node (lf 1351717) (lf 954868679756505152) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 1008916274136809512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 140750777180230) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206980094170578948) (lf 810737553325326360) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926403964941) (lf 954846689523728408) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502125705) (lf 7896161322331974303790) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726417) (lf 82472767504396) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 783715955963707422) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 900805692213231644) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 140747555340310) (lf 2089211) (lf 2089211))) (node (node (lf 13745439023113) (lf 1008913530458210348) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 7895981169550786134046) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 14496235547) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 135255903092846) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 1144024267454660680) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115941660810297348) (lf 7379508371979579588652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118569510) (lf 1130534363923857512) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95118293049477) (lf 963859940656201752) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 7379481339386699038744) (lf 7449468971) (lf 7449468971)) (node (lf 15839297676) (lf 7896107282434980642868) (lf 15839297676) (lf 15839297676)) (node (lf 16443416757) (lf 82473304375316) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190661) (lf 963859941058854942) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 7084333436405832597532) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 1044920335097200652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 101166210285606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119309428007063) (lf 1008901984982138926) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056363) (lf 9371756724247253647390) (lf 2056363) (lf 2056363)) (node (lf 23623114832) (lf 882795697320525860) (lf 23623114832) (lf 23623114832)) (node (lf 3309863) (lf 8781532974780047196196) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 1144031961552699459) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 7822320301741961707564) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 7231799291609604079624) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171591) (lf 774704902311346204) (lf 1171591) (lf 1171591)) (node (lf 4362461229) (lf 8264961083723387158552) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 8265042165009354391606) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7969822183543728963604) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 116559171977256) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 8264961085922410414108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1130534357884059662) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211))) (node (node (lf 1269899) (lf 963869287243235380) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 8265096195010743402526) (lf 12953559197) (lf 12953559197)) (node (lf 876611) (lf 1130534359494672422) (lf 876611) (lf 876611)) (node (lf 3522875) (lf 8707691956389057855526) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 8781695115361749106744) (lf 1335431)) (node (lf 999903581552459926) (lf 1008906378532012067) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 864790088797028392) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 108862053679174) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 711652308504789016) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154485291) (lf 6715326495137909162008) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 1153022668803866632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 6641539521041959993372) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 8265105225299742343240) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985273) (lf 6125057705276382412822) (lf 17248985273) (lf 17248985273))) (node (node (lf 118209782145171) (lf 864785690750451747) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 819741997224230942) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 11141341222) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 129756868477016) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 1153040265150922822) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 963877535526600768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 1144030862041055272) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 138004279394384) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246859) (lf 819738699561877528) (lf 10537246859) (lf 10537246859)) (node (lf 59926403915789) (lf 6420241640352802766872) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 9371909855430677545006) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 8560027917512914272268) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 810734798842003486) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 1144000075715117084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617969311018801217558) (lf 1130534357481406472) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 208914994790460) (lf 91270471270436) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945346057) (lf 878300895061114926) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 6715398556030482104350) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 16846225512) (lf 17114603743) (lf 17114603743)) (node (lf 3440927) (lf 6789149506826970382372) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 963886874261880899) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495621) (lf 9371756731943835041836) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 140753998405750) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 9371729699350954491928) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040648847) (lf 8265096207105371308084) (lf 16040648847) (lf 16040648847)) (node (lf 69826975260759) (lf 91269397528596) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117108525670533) (lf 1008893184392585246) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 8264925057125391384604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 1107970729880502284) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067201) (lf 129753513033766) (lf 17249067201) (lf 17249067201))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 1098968479434702884) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391797) (lf 8560181053094384680996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 2751782921) (lf 5829873772398985314328) (lf 2751782921) (lf 2751782921)) (node (lf 15503777927) (lf 7896161321232462676012) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 90169080578056) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 878297595318222876) (lf 96217938911371) (lf 96217938911371)) (node (lf 532527) (lf 7896071238244798824472) (lf 532527) (lf 532527)) (node (lf 64327403610181) (lf 9371900852629469298742) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421687) (lf 882786896194338836) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371475) (lf 117653516083240) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 16845537300) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 129755526299716) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 1008905279020490804) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 9371954882630858309662) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892581) (lf 972878684984377400) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 1153029267886997542) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 8707908129171172032550) (lf 548871)) (node (lf 990895282651873428) (lf 1144021519816441908) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 954857684640038952) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 107762542051396) (lf 1925351) (lf 1925351))) (node (node (lf 9740061028098481635332) (lf 3359103) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825541157) (lf 6715317487938654404632) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964805) (lf 9371954890327439704108) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 9127460872) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745222791) (lf 819740898585133084) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 8265042170506912530496) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577896681) (lf 1153055654958497812) (lf 16577896681) (lf 16577896681))) (node (node (lf 87421443301523) (lf 123158389325864) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558569) (lf 8265042150715703230492) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 10403102742) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 127556637229126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7969885260326791331908) (lf 1597587)) (node (lf 319523) (lf 1144014369366499382) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 900819985864507432) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 1044943975603830854) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 774702701744513048) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 8264852997332330070040) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 7896071250339426730030) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 891787498379329544) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 7895918118056491204636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 9371954913417183887446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248886969) (lf 7969822184643240591382) (lf 17248886969) (lf 17248886969))) (node (node (lf 6715326495144419672198) (lf 954857689941966892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 1144001175226744862) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 13154607172) (lf 2056403) (lf 2056403)) (node (lf 3326231) (lf 129757942218856) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 1071984262045827152) (lf 11074084997)) (node (lf 810742502000967812) (lf 954873077803057219) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 7084333445201925619756) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 138005219033168) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988683) (lf 878307490654584856) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674276) (lf 7822194189957278826520) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258696) (lf 9371765743541136310324) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852564533) (lf 6125057700878335901710) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 864777994370547742) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 7379472334386467536924) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 738675560435449868) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640382) (lf 118758262374436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 48932092846089) (lf 864786790463569966) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 2089183) (lf 16510050422) (lf 2089183) (lf 2089183)) (node (lf 3227941) (lf 9002758795676143108132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3228021) (lf 4764852231) (lf 4764852231)) (node (lf 127005338427527) (lf 1144030862041055267) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 8264961094718503436332) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7231790284410349322248) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215997189164187654) (lf 734173611149213724) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 855780147877691534) (lf 7896017195049270280216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783495310) (lf 7379562420672666271798) (lf 130856783495310) (lf 130856783495310)) (node (lf 13798700558169410289718) (lf 135249863294996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957885309074) (lf 95668450738216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957927) (lf 7822230220953321111580) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 738675560569667598) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 118759604551736) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850651272) (lf 878307492533633076) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074909) (lf 8265006123018195828766) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652184) (lf 891803996086911014) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506487) (lf 1153040262869221412) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 1153029269094957112) (lf 77978150488493595035746308)) (node (lf 1288046537603203086) (lf 900827140072210486) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4228243487) (lf 819750793317302312) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1044942876092203076) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152083657170950) (lf 3506559) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 57728185999397) (lf 7895909108658213191704) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 7822230230848925761582) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 17180983304) (lf 15906726061) (lf 15906726061))) (node (node (lf 9530605704) (lf 864776894858919964) (lf 9530605704) (lf 9530605704)) (node (lf 16308936883) (lf 9371900836136794882072) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 9371900858127027437632) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249001689) (lf 108861718052886) (lf 17249001689) (lf 17249001689))) (node (node (lf 100615985504407) (lf 783720896249823267) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 9371900838335818137628) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272265) (lf 891797948437413910) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 14496235600) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 1044942872669454404) (lf 1409359877)) (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 1008911876090232872) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 1107994367903711259) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 783709902542848024) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 819738698689347608) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 7896107279136445759534) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944145) (lf 1153040260990173192) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190509587) (lf 86865915215902) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859493557) (lf 783712100156768284) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 747682759421771784) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153056760913395896) (lf 1153029266813255702) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 7896026205551489900678) (lf 1008900880973791267) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 7084324430306089467934) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 16845946950) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 1153055659521900632) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1008916274136809507) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910847266882) (lf 8264925065921484406828) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798663) (lf 1108004263508508699) (lf 7986798663) (lf 7986798663))) (node (node (lf 11611119757) (lf 954852741401444376) (lf 11611119757) (lf 11611119757)) (node (lf 1062952877763625100) (lf 6641611576436974796824) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611341) (lf 8265006135112823734324) (lf 15906611341) (lf 15906611341)) (node (lf 16443662517) (lf 7969732108252646506510) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 900827138461597726) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638441930791) (lf 9371720694350722990108) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 891797947766325260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358953199) (lf 134151425392676) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 84122774184073) (lf 954858784151855150) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466523) (lf 7822230222052832739358) (lf 1466523) (lf 1466523)) (node (lf 193520556769360) (lf 2097403) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162407) (lf 8707691955289546227748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1008923970718318659) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 7896071249239915102252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047028777) (lf 8559955857719852957704) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171595) (lf 85766403588124) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 7379517368183718068248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 9371810780636921724982) (lf 16309199059) (lf 16309199059)) (node (lf 17114783975) (lf 9002749779680795328532) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 107214597963816) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7084369465202851627036) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 972862741193359374) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 134152767569976) (lf 3260675) (lf 3260675))) (node (node (lf 1286299) (lf 954862087988478004) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 8265042151815214858270) (lf 499741) (lf 499741)) (node (lf 827427) (lf 1044926383417786406) (lf 827427) (lf 827427)) (node (lf 3359035) (lf 1153051257985663012) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 140749837041720) (lf 1335429)) (node (lf 105014031999119) (lf 963870386754863158) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 1008901980485435432) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1107993268392067099) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 702645109250031640) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766601) (lf 6346391613663047041048) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735147) (lf 828737103596027912) (lf 8523735147) (lf 8523735147))) (node (node (lf 1147016) (lf 954852741669879836) (lf 1147016) (lf 1147016)) (node (lf 1482805) (lf 711654505716105244) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 7896161336625625464904) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577667257) (lf 130851950936086) (lf 16577667257) (lf 16577667257))) (node (node (lf 118209782161559) (lf 878300894926897196) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710483300376) (lf 774706000279437342) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 190221015138330) (lf 1044920335768289302) (lf 190221015138330) (lf 190221015138330)) (node (lf 3211535) (lf 16509747280) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 1153055658179723332) (lf 2483134469)) (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 1144024264971190312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 118757658394704) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206988890263601156) (lf 810731500307120152) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3020201997) (lf 963853888912687128) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147913) (lf 8265096203806836424750) (lf 128106595147913) (lf 128106595147913)) (node (lf 893033) (lf 90169349013516) (lf 893033) (lf 893033))) (node (node (lf 29138736029701) (lf 783713201077731358) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702859460757) (lf 954848888546983964) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 1130512367248523272) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 8707836062781040951318) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301653) (lf 1144008874291871788) (lf 31337759301653) (lf 31337759301653)) (node (lf 417819) (lf 8264916051025648255006) (lf 417819) (lf 417819)) (node (lf 1810589) (lf 14496784472) (lf 1810589) (lf 1810589)) (node (lf 3522845) (lf 135256305746036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239321546759) (lf 1144024264971190339) (lf 30239321546759) (lf 30239321546759)) (node (lf 11953940565910645915652) (lf 7822230229749414133804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1071986461069115419) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246853) (lf 963853888912908312) (lf 10537246853) (lf 10537246853)) (node (lf 3154436111) (lf 7822203197156533583896) (lf 3154436111) (lf 3154436111)) (node (lf 15839494284) (lf 8265042163909842763828) (lf 15839494284) (lf 15839494284)) (node (lf 134705544077493) (lf 6789077440436839301140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235077) (lf 963857187447791646) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 7379481341585722294300) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 1130531059214909452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099197104318) (lf 11140726822) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101715094446217) (lf 1008901980485607470) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 7084369466302363254814) (lf 2056347) (lf 2056347)) (node (lf 193520556769360) (lf 972867689868099620) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326247) (lf 9076680879959936892964) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 7896107278036934131756) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 675614716265152520) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745353871) (lf 878296495806578716) (lf 11745353871) (lf 11745353871)) (node (lf 385069) (lf 9371765728147973521432) (lf 385069) (lf 385069)) (node (lf 16309182611) (lf 9371846809433940754486) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 9002839851673342902292) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 116553870237736) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9371765730346996776988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1130538755930636302) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 13153992772) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 963869282075697204) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371900839435329765406) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 140748629696550) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 9002839861568947552294) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1153049060304551992) (lf 1597575)) (node (lf 999903581552459918) (lf 1008906383028650038) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 900818886352863272) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 138001997496390) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135177) (lf 878288798956634136) (lf 13490135177) (lf 13490135177)) (node (lf 3020251147) (lf 7084261376612771282968) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745221) (lf 8264961095818015064110) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 7305793433487435923464) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 963877533110681628) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 6715326497336932417564) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 9371909869724328706120) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580633) (lf 6789140491931134230550) (lf 16443580633) (lf 16443580633))) (node (node (lf 100615985488007) (lf 864785697394393132) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 864777994169024542) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 16845684774) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 130856380121176) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1153051260267364422) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 1008911876090257472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 1008923970718318632) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 138004547862608) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988683) (lf 878301993096364056) (lf 11610988683) (lf 11610988683)) (node (lf 130303739125925) (lf 6641602569237720039448) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 9371954891426951331886) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443662547) (lf 6051198666989325418510) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 878300893987373086) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 6420241642551826022428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 1130538755527983112) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 25502318652) (lf 101166076067876) (lf 25502318652) (lf 25502318652))) (node (node (lf 48932092846103) (lf 819750800632234030) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 7084333437505344225310) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 15838961772) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 7231871364596804927524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 963886881576763476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369674949) (lf 7084369473998944649260) (lf 15369674949) (lf 15369674949)) (node (lf 16577847527) (lf 140754334695542) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 1143997876691820568) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810471) (lf 6715425574329711493144) (lf 61026049810471) (lf 61026049810471)) (node (lf 15973728454) (lf 9371900851529957670964) (lf 15973728454) (lf 15973728454)) (node (lf 69826975260727) (lf 101165002326036) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136348821) (lf 1008913529518686238) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 9371729701549977747484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 140747891376140) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358772929) (lf 135251071254566) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 972861642219094152) (lf 878301994975412276) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 9371765731446508404766) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 1130538757407031332) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 1153030367264423972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 7046766631) (lf 702645107438092312) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044231) (lf 8265096202707324796972) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 810737553593761820) (lf 10671480971) (lf 10671480971)) (node (lf 4362444841) (lf 8265006119719660945432) (lf 4362444841) (lf 4362444841)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 8560172037099036901396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650327047) (lf 117660831105064) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 747682760227078164) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 135253084520516) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 1008913530995081268) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 783720896249823272) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1044936279022436408) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 140748629082150) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p31871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11242599166a337182c30680288c97192c235486d8dd21862428c87910a217ea137c22f04dd0246431887710d9023e40991348003023c0008090a3330dac1375185888e46128cbc653224d465607d8114a3271ec43dd519189ba0452894d129100d463e0ff816aa31b00cc88c518b844e19441ad825ea30b014c8c25189844e194c12f51878cba43828c2c4b908c9460e16b825ca3031e2c3fb881b226945fe220864f0a6611b23e7c4270b9608723d2c35106461f3c3d2517d8a3205928bdc60f0d5145e616c825ca23310fc31384fd08a9155e22484b1223115562aa85a10aad45de2bc917589da154a1a2c43f00d6122429c9175068a061231dc1b30141145e31d8517223541be223906e868b0d1440b51758c9e14e42365173811a1e2641f8788a2e3074c8b7c07101410dee332807509010de61bc83c506f51e9611387a4a2db106c847516b8fa61e664378798a2d3185430491678a9212028b2c0110351458e113828104ba44bc04647a58c9201a412f434590be1e921a0c345077a0d028b0c1eb08261d248308210a2bf1704238854ea2bb16b42dc85dea16b020485a515b832217142a9515982a616d429251578b76178a85ec425217906be1f183ed18a506ae0d7801b03551e8637987a0a2ab45548ab8f49051a3da28abc29105323cfa8aace891d020a3c73e51539cc63a2c1928e7c9ecf08b402682469e270e441c1838d15d93b8e8a98ee31ece06dc7895153a2a63b7c0df8ed4a2a707140dc8f0aa2a304740b151498b1e45222c2c5ad0b0a177a8a7c6470ce1093e31f824e8a27144c2d5514d81fe00a28a5c11d035117fe2fe85ff0d5145263b085e4a28f168c270485b8c6e42823b3c64900da19c43b3885aa28b17042d5487d877221f443d508583e242142d55143882e430a2f3c59909bd17962f385990bc91fd644883b910061fd28a0c35f227f22343f2c8750fc9087e211821e841307bc104513d882e1aa289dc5bf0bbd44e627786c090cb21e4432513784620a9c014512780c2449a408c41708651d9e3b3881108d544d6329846b888211aa899c44100da11b2434c85f10d144c611786630c3144be40087828a8b048c2a284f8a25b16ec270512b81161f163e2912990f21e12893c44108d644960459123902221dc3c14d378952123c69b512180de138288fc505223b2204412c8751049446e22384bb2233012423251178126045a43ec8890fdd090611290a904811dee43e877b222b210c2e9511387c210b2229c43f08a5444643b8810a21f443c7ad82731e91443e145827f1e7944362cf84d2a2170d4c613423d844a08f2884c06f00ea138239ec3e90e791afe39b86bea20f10fc30f849b08a544163c887c6a20716ec2ef46bf8d7e16aa3e7c3950f9e21dc3f45101823a059287fc1910b8a088287ec5cb084e1d5a838c41f20e143ee2d9845909a543e639a85c30e061d5287bc1eb081605d410850f588361cd4374875d0ea943ce424884b0ffd08760f8821ca1e315a42e741f98efa1ef20b6c1e90ba614040fc416782ce00540b6443d845a011c31e8333049910ee21e83bb08751dae3c28769801e1dac3b450ef8baa43b63a590eb910e21023d6c8750f5943a62128758a1cf18cc33b50e5845e09b2870c22f21c1438e117866904d943861b4826e8f4310843a947738ee61e8228dc3770aa60c2c276816a8a23144428d85aaa1bf08bc32e826ca1bb16cc26b50db86160dd286cc05302d120c641687ea8ee31dc441885708eb31cd43ac47ed90be1fb2134c22f04d1435e223822d00aa00a286ac4ed0b5535d62d985aa8f3b21e43ce4d739aea35cc2d5480d907e2032416c8790f891f361c08aac8eef1ddc3e640ad83ea02b23dcc82d0f71434e2d784d2a18f431c3dc50d18d2a0bb2138c73504e2198c3338758a19f199c13750cd845e09c2865c11d034d43261fd8206a18f222442050c582ba052c0144157828e055c01450c3854a0bb2103c5b5040d43062d98522a17f42bc2ea421f8b9207c4084821ea15b07bc85650bd8e6a171c3538756a17708bc3348270a1730fd421c479190de1e42855c1ef2155202e0a0880b0f3f217c3cf50b790f2201a85ac66904dd42ce42088279112209a858c7b1108542be8338842905b222443d482b909620b23bec77d10551f9e416884b0fcd42b62db90ab87ea0822854c80d107e1f2a853c3f3211120be2b8880710f220ba852c5b70f691d4e39a8752a147201c43c885ca14319ec349509f8fbe21d4440509d854a0ba284dc77f1105426605786832111425e2098bd882c30584230852aa12b0fac83e5093910e21ea848c3f30865423e1d2905ca11b035c104508b846208cc1ec5089854a0b2a843d07508591f663fd87b190fe1ec2151c7670fb20a8a842c12304391f7643f87dca107112c2d5508181b2090c166507f824e1b0c292507d8d161d0283dc30b20f30a941fb83d8a0ef07a40fc5075a0ce1fea839c3f902a24162838c1f1031e0872837c63b08c9200643b87ce8f031e04400484f8ece213c2fd506d823a00a2835c1f1043d41a62768524a0cf21fc43e50658ff2418e44487b8a0c3223c3dfc84b0f7d221e4448886a0bf0ef41ba505d87e210ca82dc88711121fe23dac1ef01b60fec104477f8efe1ed2103c1ef02a6081a82cc1ef040d415e0f483e103f141560f584050421) (ReplayFast.packedGroup 6 0x3cf413d8f3e86cf019c78f886f1e390d1642b82cf10921abc03981131e4a47340eb822f008606cc27191ab0cc609bc1a38367073e3c2409288711e8647dc7768fe11fca0d147e94f259e7e3c247a18f470a6a30cc14a8f4890af3b0c3578849059e3d1479288569e473c8c78e4f259e7a3c8c7928fe104fe3b3a792c535221e30ca791c0651e463c9413f8fda9f9b107c10c46af80ea3f0c41e86ae90933d148fd8f451f9a21240ec908c909347c44248113008618c42c68464a2c7458c7a248499f9a044c02182cf1e8a0784424863108ca16cc8ffd1ab0e4214927e6c11300863d1403a883d090217f4232858d22d5217e42f8fcd04fe3ef275ec5b70409252e75e910681cb03944a591f8a3f747ec8fecf43090a3d028fdc075107a3d0424d8f48a3f31e643b64f219e4a126c79046af8d5e3d128fbc53518660c14682476980ca089c76d8eb71e12046401a80a50ed141be31b84d68a3f147c83751f580ea20f28f9c5cb044147c67a291f100ea458a8f8cf4522c601241678f4509020dec2fe846523e2076c8b551f18b1a078428f87309097172410d42cf859e212a766c62d0ced0b3e04c82ce9d973b342428eca9d7b1d94402484b80e20b3c00a884a8fa71f4c1304ebb9d7a126c75d51ef80ca0b5c324825c9f8719842404ed19da2123c7664fbf9da2126c7654cd39f86126c7df42cf99a601c41678f3ea2d73d242528f4681d3019416b825d22d603a28f6d05f0869334e0388f45014245c40e791eb107a138c8e9908d2356195c33b8edb1e8e0dfc318862f1e82148c1a08f4f09fe0c8c66951eb9e8a478635d8f48866f0cdc2904ecfa3c23b3c7ed8fc088a313fc22851e980ce3f6a430c86122691abe7a486af1e9946ae2d084e0a30710741ba51639e92123c7a1508d9e8e12347a14fdd817a00a27edd1350ca60b5c4304889911621fe833909490f316fc83548778eb6179243ac5b1040921264248fdb091e3f82438c447018200a2437d1350ca60b5c13d886190361f5c12e485f852a09ec7e148598cc6439242bc6bb1fb921562e4842720d5214e3cf800e909706a40d6841f0b9241aa424c4a5091a3f7241fc669090120f632d84808f4706e43d14571837215c241dc05f22c509c611782709073017c8c145ef80d217ba401c06d235505862d98160842707ac109423b8b6e4232112c225047508e61128238847f089411f41fb83d207ea0fec1e903f9113e21f844e88a310fc2284457887e115a10ac1eb042908460f58210841f07ac1074261844e098212dc22704b511b6220846c84bb089c12e446f888211ba3e0c8030f811ede40187b68fe3212c3f8411b9096046a3fbc84b10911dd63fb87748f271fdc3c9478b8fee1e2a40cc83f10312076430881c8cab21d432a47df90ea1f7a3cdc87f0f351dbe43f876e8fe722243f947e191121f8241bc85f10e11de643787788f1f21e43c7476590ee1d9232ac8590ca917ee42b85fa906b21542fd482190a617ea2cbc83d0b2d207e41c85968fe720d42cb47f19076165a3cdc8370b2d132e41084ca8ef3207c26543b98fe60ee23b7c7f10771046e3cd811a80831de4020400f8ede003a3b6c76d001d1d963b2800e8eeb1dd400751e78c1e1a4a403c1ef100d192e033864aa3cb16c489d515d8ae645728b4c07f22d14626036918886f711241bd424f845a093a89cc737227115162258544a26b01b489a50ff83e243fa8f1c4172121438603e90e0824b07cc09246c18e6e1b023a8c7350ea11d5639a87548eaf1cd43ab426b845e09aa101c1ef040508160f78204841707bc105424d845a0932124c22d0491092e116824a8d031ce434044818892120227cc44b09f1091e1168246843707c410d422183e2088210cc1f1043143a61f7873ea19f01f486746658b8e43a22a6c6650a99461e03e9186a1f3108487c50fd8e6a43f285dc08121754786033806d1d8d477e1e683c706e909b6014860b04d947760c38028a3b701c4167c1d101410b2616483bf059d476609381e0a39f165c1dc91cf1075475e07d8112a3ab12d4224854706f5474e2cc84e0a0f7107483d51d1809202828e7c84b0fe54736039914e8faf1fdc3eb51c783b201148e351cb809212ec8b8434582320d128e4c32315591e9614187a4a38f01cc05050cf845e0dc486751c585a2039a1b5c22f06d6199c135514f845e453a411c87f1045470e18b8140a33311048cc451d8b8e16aa289c51d0a25115621f845484bf089c12f50b5845e42d28e0c02f038602328dfc1010051466629a846ca2f3089c8bc50b586d242d28a7c6672331428e851914ea1d31a9c87451a583ae46928ded12f010d459e03f91668a1f143c2d551bb89b616aa2a6c44900fe153424051b98b6614928dbc40721dd46d637c91a88f2b21dc3ca51b383b246928c2c631230946c605180e6a35f16f42f151858a3246123f7c8890fde0ee28c1c22704fa460a3d3c7f70f4d46b63c587f7103611a62208468a3570d448c451a9845e42d28d3c58303c120ce37c83788a57073c05045278a4e166c2954571823213fc0c285710f4e1fdc41951a5808a02828d1c6f90aa911962238464a343039c3cc8814900f16d4102408f900e21e4036808ea33f0efc17347a3807a13fc08c8455030a201443b87a2a33b0d5437345ef8bde17a41a8825ea303460404651678cb6)) (q (ReplayFast.packedGroup 6 0xd7c89fd13f0e914a162d8925ca5070564292432b87d20cac39f52818fca1ef293fc66304d548ae1fd922aa4fb16f42ef527b89e2049293cc26301e60b9a915c5b1245549de1d58432a4e7033c1019273059549d693882c4a4e70b140a792718c720932937c3ef24db1a0c3a0526b87e648ea934c4ed0aa1499e361833ea4cb0eac21d52638ab6440a930c1270681497e0ac833ea4bb16ec2f0525b91061fdc2e75259a0ce1cea92bc0fb2285495620d875d0871494e2df9070a4a31b8c1848746a49f10541d08436a467108c919524d88261d24925d0610425492609990768657427c1955247879a0b1a922c15f20b1490e415874ca4831fc4447523f904a141291ec5b90afa178291dc417087148e620b82eca46f1b8c3a452358ec248c20fec13f03f948c62c39230a46703dc43c52318b5a1782917c0f705d948b632e826aa45348a40e4482b9056223a915c0cf041148a63d887aaa0bb10541cc905ca44f01441235225882608543a4922382de1b6c1bb52218c660922891c5b1041111b602f84950ca60234891846ca43f18ac7f5521d839e452a417c1c509fe00f44178454a43718cc90cc0470495485e8fa84b7032e02828fac4b723e920c68cc83211061485602d8086a42707047f287c50001446601f919921524462100c04b02d607bc10085aaa0db01dc83652118ca60972907c5e904b948363c48000a417195c87347698a061da228ac0790a29463e025918f02d6422c7ee5209809a092a903c6570ced47ae31f91eaa40b0a243148325010e1f1411f51d180a24742901c5c520d5463e025918ea403439483d826ea3ff014431e8339049947f6414853a82e312b40b851fb8c423faa8fcc415211d47de01691f180b6022a8f5c05508c93b06760823e9e4318ac790517980aa3c7228fc0530a3d19363269178a3c30adc05b51d18c664726198824ca3330c848cc4743910a1d0a8ccc629047d45ae3158452a2c70c2c1bb483190620e52760cec10281451632e839d04d5428e03e8f1ca11b1d947f6c78d016d3fae01b82b704793f9601e8fdb863e08fa7ebc4bf008e45c212fc06906a2097a7eac825103d3f4e185841d06ed3f2e2cc85529f7f0fdc8444f4d81a613527a3c18b02493d0e02380731e393d06319824a9e4b13b48a24f23807e18ac790831f0eef203c3bb823e9e4313fc22a4f1f84c21f0a78ec65d0c663c2613790e5049a41ec1254eed8c7e0932769c3f308663b461e382ca8e8f1fd43a34ecf8f221db240dc63f0495205e40d85350ee31dc440b4ecb808e091a764c5c109c93b1e2e0854e9d87172410e4ec18f3e1f22614c37f06f20d446144ebf82a23aee1fc8eb78b6e4162669d0b708a5252e324828504b921c6329806d05b22182228c03d08a1216633480fb21c903a630f90a301d1215e2f384d2906f04748a6914a8a2b0b9442c450f8a2a143a40dc06b23310e7e1cf843281cb03947614435882a10d240ac5d30f36210a401c0670c960b6c8d042ad855a1862373c5a109c917ae092802881cb3d1407285eb1e8e12fc8f0464f8b4a13822f5c0e51036200c233855b10ae113426080730cba09bc1a390e505a2120c7a985eb0e1a3d422f5c0670c9e45fc2998813102a205c85b8799106e039c37380030bd6114a42bc85701ca3d0425e8f4890df119c27148578d763d12424c4190871206e7618f3d1006039424191eb097e12f47a08f4700ce44d416b88150f32039c0018813216e44648f4827b1e7e1c847a7480381ca47ac25b8f428faf10841ec47d38f62415a237c3bf04110cd619a8520859f1fcc3d74261a22244d20ecc5cb20d50396072807303b211ba0b9c14d024903a601c910681cb3b0c79e80e503b20b3c0748f09226a206c3eb865300ce05cc4258539068e09823b4c62708a905ce58281730306098616b826081cb03948fa8f428a7314e45f6817519e514e60bc817717b103960728ec282e3146423240e5859e03a40728f2303b2443c0b8417390962a82072c0e903b20b3c7a280751f86028401580490086011407241718a723f3435740e590963c24031876902e22fb44a6817301ca029475b417180c63d2479e817102ee3adc7a08227149602944a5476980c6232c79e8eb71e9a1da405282e10f2e039a357cab3186605dc5d04539956630cc0bc8c26868b0b5c12e40e983b23d1407483451d8e01cc41f91d11d950d16074834503b23d1429c872b01d23d140ec8345059e3b0429c91f51d96461475f85171da63b241a081b7064609ec55645399da214e47df40e983b203a4039846f8142010c089437ba3f2039a074c6af068a1cac79f86af06f60d140ec82cf1e863cf47a28f0904f6194c03188030faa47f440c8517230a03a42378f4f06823b6c0bb91c88d5f458c1bdc1d9059e3d1403a837b107a3f0c24086430d5e018c05080490086334c75d80a510920b8442b80e706b61e643e948579fda126c7eb48499fd6126c7ea46afa3a23c8229cc04900ea02821a2cf45211a01d441e916a83b30d140ed81d90d5e212416791eb1e861c7c1a08f091db63d3c29c83231e7d14e666a85390e263d421b3c3f520b10d16761834506ce19747a286770d7218b47a54367859e2124357834506ce075c7a18f091e8e14d48e991ff1a2e1c8476d85011e9d0d9e7a183671f963f0413d8ece86cf3d0c1b385351866) (ReplayFast.packedGroup 6 0x34a411683d307920f3c2d483771a6601e413582ed0cf6186436786c09a6709f46f1436d809a0db2696c3351bc234b419a82871a8234ca6f0c289269e1c9c6f04d418e4e3502870d1c521c5380e029917c9b33012c0874771866a34a22b8c19703c10db631c82c304950cd61b68d9d00e60cd4990931d1b310db619a827b1b410cd62d285a9066a06cc0eb81db03a20db4870822f229e4d6c2a993190ae220fc7018d871b5a36dc6bd8da71b8e01ac3b84571845e4d6c0e881db03ae07cc0fa8483013a466c014826f08920d1c6c38dad1af601ac6d38db70a6a15c298cc65d074609ba870c33503a2076c2d285a921c24d8c9aa91f4a1c30db46cbc64f1b13042c990436d80de01cc03a93630b4a4dda19ac5a5066a0db4037807300ea01c46c5827f26f10db619a81f303e24c8402180a123364c746c48d870352069c1b693749b134c648708d890516365a98ec2c326394de66cb9377a6a6139a9bac5a50b5212dc25f854ea6e7163c2ef4335866a4dc60088043264144260b283429a5f07cc0fa86110c2600a219ad109066913fe037864e866b34bc9b8816f0b4a16a4050932102164dcc98c84b7097e154419a84ff04e603929b9c1f30b4a07d4117935c9a5f4dc488480a126b608bc69751098b4a44229b8c5a50c72092c1619109264135fe31686770c0f181c34944ff8b52167c29185a502de15446f68de71bca35fc29a84ff03722c2a760c629064a3b029b7c72b067d038e0718782a42b09f416b81bb06a24854897825aa6db07cc0fa822f010200a2895c62b007e44ac11e536b84ee022a9b4c07d06d209a2071c2270f2a200412e825b01c617cc0bd8764a65312449944e419c8219346f4536787de1d026fbc27d1bed4d96832842ca1c7020487153639b7609fc6ce517d83e607bc8be535f84fa0a5c6f74de38526378a9a9c01d003e195c9a9521f8c5a481a429c85302813926378854e9c4706f429a846c9c1f00fc315935f243d380e7018e490912127c7114e039c06383c2498e0a9c933924713536185ae259a724c4871c914d7e8548452a6bb00a422484e09b3336641438da0a68f12dc33b4df39bde1ac46f94d679ba20b5c6b3532187a60f049a382c526424d7430286130d254d7608b859f09a64d6e0f981f5088e0124014531d808e4c729acc4672685465e13e9196a69718b48504dff893a37fc9a55357845e4d4a71bd3571c16127471b53578942129c70353558e2a154a9a9c62d079e16a433d86190e421c543605351811644bc32651bd80be46f43264dffa15245aa6a4c2931bfd200e6a48df31bce200c6b44d4d805a00cc6a6477189fe1dc29a7c2890526374a882d105016d4d361ce833e9a8f00c40168d46a6970a2490f53498d6239026c6c6711b194d1e0f9859f03ea435c2695345811601846d653438b4a137a401c0a5100547ee14591faa683014c8a8533f8d76354299ec1f303de01440b2533b8cf644c219ac1f303de167c2d48165066a058a338c1f303e215240d446458c8a19c299cc24305894cd6030828d26694cde1409335838e02328cdc1f303ea466a999c65d0ced4cc618f8353183507560f983c9079e07c40d481b103aa0dd2997c24108a54cb602e81b5010d4cae05280b6a65312a426e8e269c371c6470d532788a644a40454ddd9bc21c646ee53258d9e0cfa991c54706ed09b6117826c9ae735cc16d82d71be535ce2d2859f0b5235a416c8d72a63b07cc0fa931ca643167c26b531fa25e022a98ec24b045a180c014531b880a10b2697d319097a4c6c13982891a5d4c6e6e8827d1a594c6698c828b04fe374298ccdd904e637ba98bc647224d1dc6299877122fd4c560af815307594c4e8438740a623171437c81a30aa54c3e39c85aaa61b08c411782e6a61716d405585ab07860822984c19b034200a2983c1e90f354c1622384d0a607107c2e281a304394c0620f818f04314bfe2e2819104354bf62e2819104394bee20f819f04314be685885d2a5ef035c10552f584264bce86385d2a5e3221c83184132586084c34a80dd09cd40ee2e084e6a05f13b42e084710aea457c2a886db02de4582756d02f1d5a122c81d52ef81ea11ec27152ed8b7215f42ef450989d6158428452eb8de61084974c5c70ea94b9e0a8834085df1bc42e1875485d70bbc1e382eaa5cb054c40352c187f24b02971c6f10cc94b869458740a58b1c0c96252df82a6148a96ec19503c94b6e3c08596a5b322343a452d781a2081296ac41705d14b4e333826aa5a3106c21952cf89ea0492966c47b09c14ad61d592b4a59701e413452c9a352138a955d2ab11014b1e34c92c2a58b065c1bb52c388261d2a960c1510405499e0939266a57f105c847517b8c1245ea8d7c75f235d434606e90d0a57b16c48ab4437874e10da95dc07d04d1092631c8248a5731bcc3aa509fa13e0ca295bc75d21794ad61fa8436a567034485652b186124abe364832aa55b1a543a552ab904a1422954c6c321d14a9e2038748873f10541cf52a58b5a4a8e2c39102a5430a9494fc0fb05cd20ae1f486c90e7d14fe415853ea4e70fec06782030286053c049913724e54a762d785dea52b032c94a529b854a03ec353842505d94a6634c874aa52f0c1459a5295817e00a2949c0ef01594a46185833ea51f134c946c63708c94a2e3f88882a5131b6c0b78378a50f))) (q (q (ReplayFast.packedGroup 6 0x35460bb82109a9f03741094d4d881a425a6a5c5c91a8f03e48354d458ba643ac3a44d438b96109c3aa4d2d8b321684694c6d5250525ce0c7841f06e51d461fb924706791bbe35086ef0ea1252e0298513251921b62db820890b31a6c30c483987de07ea401c6ef10d90d8e21391f286c30d8c1d983608eef47d42e086310aae1dc62d990d48d5f18c4257808108ca20f4324c5b31e490cce038811d039e06b211fc325047d075603f854903a9016602c8d2906660cd60378d88866736fc19a83330c9201d43274649a6e207cc2d2859f03ea4c8426685df0c8e11249b680291b62369c1e483d305ce12646b78ded05ae13a44ea46479b4e36dc2438dac86670cd4199864726e207cc2d281f526ba0f24117930d12ce367416b8d628c8f0f4c2d283c90b5207c403a809500e601c404982e70aa230443578d8b05ae358230fc62b0c9113fe315803f0c3d0cd6199833509fe01d425a844926e24db40fa81f300524c846df84cd0c8e169408584e51aaa36ea323d3210216191c6d3474f82ea361a323c3c907a60b9c4b9896709361dc227fc0591a5213fc6cb406d80da191a324c03f1071187e3b483250eed0dae2748db0866b016469440e3807e18ac11e40599b7e0cd402c84830c5a481c9a1861f00b301643248dac80b3038c1b583331b7e11249b684cd00b221644a58da708924db40fa81f3005208b4401803301161e0c400864d09ba1d3a42cc44906d64db442c805f00b635a242cc3c908920dac9b683d305ce07d40f980590052038c6df84cd066621646b593611bc921661168dbf099a11241b5936d066600cc04587850f0642dc400880322d6114c6b3920e80b3038c19a8dbf099a11241b5936d06660f4c1e4805900f60b9c42c836d1a59216600e865b089218b442c4d2d8e9e1acc7038e4100664c7a3a7cddb0e9e384a401cdd11bca1d3e0188d4481c70ccc1b5864926421d3c02c801f1c3a4db403f807b01c51d3e99080830e9e34b440148598cf61aa442c86189007192419a8dbf243e200a3a7d10d264201643248335066636fc2578d4f005a022c3c188011006195c327807900ee379c6c78e350e9e462c71848038d6638aa324c335066636fc2338061100600b40178649264235346a38d431aa246148e88d531a96071c0008783222245fc6ae86590d6635643a78d5e8c931924401d359100636fc19a8d558c5a19ec430c0d30d25200e990833508ce200c327807700f20184199808b0f064444030919708d244346c58535097237b2401cdbf066a487c030833301161e0c400862d10c24ccc23388031ae64842430c06101161e0c400932100f2370c3268d9c90b316941e483cf0b521ba43aa87190d8120e622990a904791d3e2d2874f020e138235ecd6d038245cc3e5436b86d64d0c6df833500221af499046478ca621821b5c01126420cd46df865b10b2191c32d804d0096013c0158017002200646df862d10720daa6a2c08b0f0a42dc8b54839809e38dc02f802b0666022c3c28783216e20043268453009a36fc3158ddb0d7b18b433d80d90d250dae71b805f066636fc6c08dd51c160dac8e091bd240a1e0c7098e15100219ec30c86bd1c32194441c84dd1ad521666df833500224c84026861f1b3a3514027802b0666355442c8d71038600043c290b7105a35ec6fc8f211ba535ee0089321009e01340158d7b1baa1da46ee4d7b866635b48cc8e1b1c2935c67058dd71bfa18ac9094d6d8c563f9242cc0110cb600646df83d307924d5c871885905d935560089321009635ea6a2c65b0c8f12cc766461f866a120c32d8ecd1b7d0dae0e186471c150cd66df83350c3e36ec25484a306d5191e0d981b51b19187e6dd83351b7e1aec30f803306d5187e1998647066a1aec6df8d450f0a42dc30f4d458116351426e93489a8b016c6b6494b80be3672324c6491b7d191e19a8dbf0c8e192601984cd1b4d191e32486471c39187e30f836a8c930ccc32487852689192685b8649220e369a324c4cd1b7d191e199931686d713347034335a6420cd403c86471be60ccc990833500f2191c1b58d451aaa192401686b11ab1192699080590666022c3c1880112960b641998649224e38aa6aad32100b235546f78e53005a4d42323d321066a01e41b58d710c8e389c6aa8def1b2300b48cb464786660dac19a8d711b22191c893802d267d36461b586bb1c3935c69948e3b092e387230fc61f08a5352632988388e9f19ec3a786a89a8b351424b84911c75351671384a91c39038e6b68d911aa237a46a2802d014a0b5c0714d45a3ee35126a0d0bf0e8134ce85787409a5b01ec08847719bd20b5c6b6436ba64201ec19ac08302190cce6df83350ee24d7c1b5836d2642020419a877106d60db4990935f00f20cca1b5c29705123762199c7710b4a139c33d8335079e16a49af8d2d052e0a247138d711bb2018431c836d2642355400f8011005a0294898824d04960ccc15786c106d60b4407387970f1e4caa696c2971a910cd619a85a51a5a0db49908d291a8234cc040807909c1350638a8d41066a34b41b68d29264201f46999353264201fc2d2807709cd37861ce83a9035535066a083351a52197469987271bed3506696836d26420044316824d066a34a46a0872726a60e746fb83d3079201e4176826a9a8318b4696836d26420044126801f066a) (ReplayFast.packedGroup 6 0xaac05653dba5020d72925d2c30826492a9dec33b277a092a3a6c6e30e994f667f9874a8d3f1a7c3528618a7af13b42ba93d58b66116429053d3910e4f4c34a92c2a7a7102c0f59063110e084c9e580dd0fde0a6c17653d1833e066401453cf867201f417353cd8b664ec29e5c40d1ae60d6410850d58e6e43529e4c04b009a0d0219cc33905d939f67448e7f04f239f2909c5b707f2484a9e3c4f50b554f163de93c38f5a072a9b1c41f26c54f060f785b721054ed636a85b5276948269de920906754efe43d8740a447104c831888724454ae621092b8a77b0cec31e833ea777107c1ba53b9871630ba9dbc07f0359389e1858e26a76b057c9d853b38f7a1eb40e453b18aee41a2110c5c5044141d683a90e8a75f16cc26853ad8b9241c27f9c77f111d1dae3b5808c8e871edc3a1429985323fcc74053ab8b96420a9d4c7d908594e9e1f093a5826a41da9d1c2791ea90ce6352826f05cd0b0e1fb83390586082a996c41306160dd49cb86db02de4cb27f9c29704fa3fca9d0c10510954e7e27986eb0d9e45fa9cec5c709cd4ca6209932925854e6e2c185549d4f1224753537988264de29ccc4dd0aa94e5e1858372a72b087403b906aa72721ec4438dd8a723041410c538f9a6a0a5469d474786921d1a9c6c4711c2b170426f48598b6a38523abc4dd1f191bbe2e386ef10b21d5a9c5c4131bb2060c9945389a7120a341408f3ca71339fc13a8e7c85330a6414182811d110a667ad82991cfd48a61f7922920ed1d1e204835305ba1d1a9c3c12703c53f267fd8e93051a3f229c2c7491ae2222a9c1c30b0de60dd29c0c58303c94c4e1f79312a6ff1b6c3a65379854a0b9c84e80dd0d2a4de4109537d90461eaa9bdc07304dd418683086aea6f3418496153778de6350a9bac5010e7d4dc627e900ea6db036c16253638df2068c1bb536182ea0d7a965c16f0439394e2da8e52a4ff49fc85d92cb20754d7e2db84d6a6bb46ac2a852d3a5a642ec134807d0aa9099618592f720f61cdc132535988020e242164701824e1c029abd35707260e24615535795ea0e1c55c5355861a047419d535387c61cfa9a8c7030eb10996185907b083a1ce4132534f8b0606440f0534d8b8220fa9a4c6d502b20d029a2c69b0d014d0e23884c284e3109c2e58270a67f01bc03b81dea66f38d4448533588e2138a999c16f06e54cb66b99329a0c20842911cd7324460842990c59b09b145ce1199172a58b101c96250d1a5864344109531f9b9a373c83d531da0ce49b298cd09b10714c5e2cc84d6a627419c3d883f71ae220e43a09273879a49ca986c58306f2438c8d1530b8e720aa41ec52f787ee0914369833ca5bf1a5427252c590f6221494ccd691c6947760c691dca507036c1015273815e1a0c16552678f7649263d89076a48f09143698340a29b061c93d4105820a45328dfc0af21b9041e08391bea0f307cc1869078a41f0fbc9079076a48b16040f252378cea040e369873081fb040c07e521d848605541a052159ffe3cd41a89016a427056c97b5211881e084a907d09b21d148166b887baa3ef172c83851f38292056c01451ef9036149a8e2c403080a2f1a138c27100f207626fbc57f1bed19063698675048a19028e0c663237b01f487246418d221902156c3cd077e0f4c156519b9622060c553518d879a0efc19e40fd81fa00a28c5c145005133fe57a8cff02ee2f728bfc30f0d8145f619e833f00a2092a4dac9b1136a18628b9c30d00511c0636183428dfb1c0437e516b85d2441c17642ada1160ab41ec514f880a10045ee4f41809a3d02883c07904dd435618783d8a17f060c10a4e079c0e0d0a84bc245059141be9b290f69fcb01cc1344fcd88b2162c2934f218b96109c3ac4e5382be082a351c6a30c311bf637e86189c3716cc70d4d878b6a361a720c6c31bf316246fc4e3b8de6199271bc401210d38d63c0842c9c63162c96f4e2b880a084a713c41f07b1387615486809c3711642684dbf87f236fa70cc183042138561fb815f1c27036c1054e0b82b2149a320c45b0c81099630c8dff04ca0dd2703c3cd059937fe37686f70c3137f61fc90589bf311642934df788e215526f9cd5f24e537be13e91bc9bdb017c90a4de983de4c2a6f3c3e32625363602f93369b03125499a40e9891e03a26b1c6d51b011abe20892988c8b16d46b146299b1a1aba30ec61d0c8908fe314823e9bcb00c46ff4de388424b126eec02f2659376e1f39248868b00dc8b541ed80ca0d1208dc1ed02350a8e11482a28ef3110c3bc44cb8886132a3d2c1b70f49376620692369baf16ec2724d2d8b1a34b2377c5c70ddd37562d784d69ba700fc8b5467180fe19c26e8c4a123191da601e87689b8701c490e4dbf8b6a49120b8c05302e136de13f91ee9b2f106443c423b83de08ea6c7c3f5040d359e2e48d669b1b11249b6481b80aa206a41fc081107d093e02a824e9b13104c83188871b11362e20c92fc9b1335cc10886db02de154a6c3d059041202ac8624d818616057c9a64d7b90f6418c443821305b64b0a6b9c4130e9135c61f787b120ce41dc93390e89adf04d46b6c3ef20ed35ae2de84210ea935a6831888704220d543a44d67884604241104d6382be1b542924d61a0de134a6afc0cf2581357642085d29ab303449724d558de60dda6a9c1a31f99214e052803510a5)) (q (ReplayFast.packedGroup 6 0x137a729c3f91ca505ce27881729c4f07c4713538f82ca0d02703c0d91c0e1352700d38f05260a5c70054c787c207eaa62c231058d3d1e27a8f46a27f18c42324365881a44fc1b254c3971e15ac54954c1a9822bec2b28d0aa98315ac2ae8afc9c0f015470354bfa7162e5aa5ec3f922e60cfc19e822d23e552ee2db84d0a9730f8c98d54b782de4bcaa5ac0cd00510c36185842106e505ce1868172a96718e490c4f47861a3d1aa58c5c71e42109c2a6821ca95f0eec3ac518b808a462c05054ad83064bca863d0c704214bce97982108faf1cd418587d69c0f0fdc02780531c0d52ae1868145024952a603b8079272d21b6068886ca94f0e246f354a5880a528e2ea94a1a18e084aa4fcb99070e2ef2a4ed3650425526e20792f4a87350e45cc82f5172d50e617c82ff17514ff620292f4a1a3221c83182a5083a43429fbc5b50f694bfe07c92fea55b006c008816aa5431b349fb526b81a64372933c41f1a95466e203840517f9450e07c88548fc70eec3aa40e181c2351c20d87e305de49940d593fc9d9f103c6a847e3a5d60386959926501c21f8c62d8d4719ca308c9ed8cc517a651bc57490f70f7e223c17d8c9301f64ab48a147e381c20c0461140e1a7b6351c0708c41172a2ff4680946f07063b3c8cd87e324ca2c523f1c30902ea1f8c1ae519b84a2094c65f841725413b3e9328c41190e08dc68083090706351c5fe946f172a0f9ca44949d162a105c07d813302ea0c9ca1c87da81c349940708a911d9e4f6c5ba830916760e0c1959441171a2e442bb85c109da466c20b80fb054a0b9c19c91a900fa15428cdcb3b05f62d72767c0e1169a0c0459d40e1a4ca526c93393db1a8e466c070926b05f62f1c7678ada81c30abc50e8a2117ba0384a0f8c9ea937499493393db1a8e466ca4f830129362edaa4fc30118cd527617d8301189d499e9ed8d4724ca30ac5d283e7157204cc93390f6a9373b3c565547d903609247b384d4a7ff16340ab81e6a7b70e8421d4ecf861204cc9ed8ecf04ee51f29edc30907ce04cc87b93ff064d3b3e209817527b5038634c83e72586222c44787b10f7e20e483b93f1014a04ec09680b701c23b3aa4cc37f0875525e1f787b120ce20e43a080af28bd351e2e484191a8d4f6e9ed90f6a92b426c84a5493a1261d029fcd3f9212951c60c9826306f14ff667f8f1aa3374ff46118ab9070a30aa67fd19b19fd4f8e20594708d7b00cc35e50cd80fa43328cdd3e323354fee9fd8c2b18460e0461754918b6a148aa47c42726ee0bbc0d651078466009400e81a906f90766213910703b152361849401881650020fec3e703f9522e1348fe500fa0772a44c1e903d62ca2102c5b7029e0812965c5c92595521e36a925ea4a30a74928548583064502a41d28104294a0e1fd9282a85f05d4a175481841647fc162474d881a1d32a3fc3f3249d512e099944aa8431074a10547d881a05d49d9d3b3042151ee2e08d88840b035c102547999260e0464f547787c61d02a3ac6eb09e6153aa39c1390a1151c63de87e526c151be20584131a0151b614e83e50edd21261fa8848a6c30c241c29360a887428433d9442a8d74194a055469a82a1eeaa33cf3f2827504c83b5465818e0b32a31c4210b8e516c34d8758a87b1bc4a1e54618de61d621afc38506bd1f8e3f187b11bb5517e34182c8a8bb0f9c09994031bb5516e2e386190dfa1a843ac5459a1321feaa0fc41707e6507aa2bc41320dd515620e9378a8a70c2419454518b32139299bc407266d1b0627b86c0a89f51143a5432b8d9204e4195544d8b6650c683b90e9024e50c2a25c1391719505e87486db282d5126a07909b105551161f79444a88f0e3c9d48ddaa88b222c4488e35a82a38d293bc41924ed4e469e89390a88717f4354544182f24502a1fc31106ed50f62bb9174a877418c44393f125860374a1d483b892a194c41d543b8d2a0bc2a1cc7e10fde0d7414d825105cd4d462109350a86f196c30c543588421bcca19c75d0ea950c636193b0a3db10543ae86f323d950be20587e120c60d7410a942d84a2037417352e988421bcc3ae92e8a7874f0c3d9541587de5052928c4090d3249428a0c40d0dc645046ec542b858a50a631c9422a84f098c173404d854a4224163804d284b18cc12651398d9a44e2a11c04704995086831888724460f34868541f854a426444587bb21a14c3637c81972619507631982c8a8371aac3a054198d061352a0bc6c30e5d45de0cb85c122ed50563d8906720ee0c8c8745413864a43a2a08c6d10e65503e1f3813f20ed4abe09f92aea81b1feca05c401085942661f787b120ce4262868c41321a1502602281629c33102c70c5099907242643a054078cb21c12778c3251de1501602a8eeca8071ecc3ef8326a803060c1af928104214ffe3ef87bca7fb4ff4662839115e94ff61c5838315d14fee9fd8cc5071a33b29fdc383070e333a9fcc8830efe376a9fbc6d10c311d0e1f7874310714e8e9d18f688d470134025833a8d3b1a7435153f5882608429f9c4131ad14fc62098212a7df16cc26c53b9a77a011c19d5357a6ae33b49dc8afea7db0fc440853eb87163c2a9f4c5cb02124f9e35384e4a4c31b0c930462f8c6618bc1a053e588e24d762e0935ca7c705e40ba8bf8a5934b2417553e188b243029efc6350d254cde99b874aa7bb) (ReplayFast.packedGroup 6 0x80a142ce7d05220a1479e47c9808a36623e2c69921dd096e1f6868b1a810136026825a8e271fec3ff87078f62419c3fb865982da43a230dc1351ada42c4a8945f1883650ca295c5bf0832087222bc071008a14aa1cbc7c52331097e1a883950fd2097c40085ee84bf1fac3f488651002097a13ac483007e096e32c8676848300c49b542258ca644ca034c70d0e2a3dca01fc2410c6218b431987150e0e1c3401f87eb105a01a48108fef206a1f2482940698e1a1c1c38a861b0c6618c402682410e2600fc3f5882d044a01a47ec4225893217c2034d00f206e0c8415c8224807f01a43898241009a18c4319861b0e2a1c1c3868fdf1f02121c01f90112082115c8cc40698e2609d412086310c6619d438a87070cb21c348fa86f926f601a42a6900f206e3f64797825b1ff901a63898241009a18cc24c80690f860e5c2f8c7511e890e5e3898675048218c431686330e2a1c1c3868fef072e0c0c0714069809a1c4c24c88010cb209d48fa86f926f619d412087cb0e2a1c34034425b837e0d44190839480d315347ff8f350a9a01a490a8c2505fa096a12fc6cb0be2097a389c62d0e261c3482186b920991f2601f91988ea30ae407142758c621c4c386827520661c3438982751d5e1c3438987150cea013413a9019048218cc383803309163f9c3f6904f10620d1c79c427584820134318862d0c6619d430d87150e0e1c3413a8eb1094240d213ac275092a128480781c7205640dc7ec854d00623cbc418834706a246a47fe42758d163a447598ea509fa038c01f87c88483013431886330cea1c5432c87130e1a1d4412090312a221284243950f1d221be413a8fc91d56020413742418e1a1c4c120903d0ea109063a886310c661c3412082871fb10906406868b009a18c4319861b0e2a1c1c38684990481203602686310c5a18cc38a86590e1a40d4804848700e609bc81f86f923e91d46026870d0e261c5480c8631201e126480b41d9884e0872026c7cb0c6218b431986750c361c5438386590e261c343a881d9009a203460f932f070e330a406c04d0e1a1c4c32c87070e2a19d4319862d0c621f2c3a881d9101a309c1c0900f20423f44345861e901b1c3438986590e0e1c5433a86330c5a18c43e58751060a0762026c70d0e26196438387150cea18cc31686310f961d440ec804d060a307a026c6750de61c3438986590e0e1c54319862d0c621f2c3a881d90db6013412cc305186d013612c82fd06060c146088c0507f60132192c3051865096620392a7060a511459a41d98c02186c36d8cc903b21be43798d051a1209645f084131ae6222c44787b120ce1efc4158d511a062be42938153024e35b45bc4259985a1814301825907224eb457c4259883e406481190211fa24dc434583251a0631ac77c85b30a42136408f80c700964e420ecca2d185a332451586db19ce0e0c1849019201e408c8108fd126e21b143428d031ba616cc4028521109e13b412c87051a0a3fec0ec940117c11d4630d923d219e339c6168317265e0e2c57c93491a062034345875118d5433e61686f90616341497b833d18d6546c345904d207e402429a90cf1e755476445906726cd4cbe80790211fa21a2c01f932eaa2715742e9523d86060c143a88c04a07b18cca8950058b5e48f279cd03d0a9a46a479c835120094dc69b89022aa370eec1de854d107e0dcaa8cc1270a4d545e2ea90eb1ae540c68188ea4aa1f543c74882751d39543e7e48ea5107e121c755480daa1e414a3e5c70d0e2a10ea22bc7cb09fa203422b504b8b661482818cfd9051a403a120cf452062412ca8b803f09fa090422b55179e8a412c1909016aa2b01cc8725009a0423fbc13a9008aa234064a888fe6aa270a1c7f35511851a3aba854c0d305911fb624581bb207a153479c47c9a152115a1cbd05320423fbc81a8321007e44642439199207e1f242a687ed1e7606fc1cb550fa09a13f481a4fdf9fbe121c7ec550d882a0e84219506982ea102c97945738b5a15cc83453ff8026004404e93feaa17210ca0cc7b120ce20e49b380af2831464e6b69193042154266ed91931aa151061849440a4bf0c2c1cd925eaa0f07c432447f5853a1fd435752ab90561b24955550587ce41daa81c07921bd534e2098214a7bb534c2715383873a4e0a718c5b51c6136060188d80a17f102c85f514d828e45326b1c3f91ac508fe01d823e820304049ee46c1862a1b021e9c3d300b21a0c1e082caa5c30f8c9704c2982de30a241bc077106d1e8e21f87a2aa035404681856b15f154062b7856915f553961f094e4a9ff167426854fd81f204526bdc4031af543b687685d2a9f71524a6c54f99612158c58954f7880e100c2008ca0a9eb18c42578464a7134e2474082891e7d53ce1f6873ea9e30fac0fd54ef832e468a8f7c1590daa47bc9a454ed9fe6415a9ecd3d903f553ae1ed8740a9d334cc2e954e7a9ce29342ae8a48a6930ea49a454e78ac615a452f54e5a75207ea7a3c1451e8d538e2028d50a9c301f48a554df8f6220e405783f705960f346b85113880a444aa6ecc9719564e2c65354db8b821542a6cc07f0901431e86385d4a9af317c9c58c6ea9ab488c43d54d39d92120261ecc370ad230f2a68c5fd0901533e2e9840721d9302e60c82f5181553361e283bb0679532e0a881e6a98b08b4a6254c98b46)))) (q (q (q (ReplayFast.packedGroup 6 0x3b1a661c5c31985237620590c690c716dc2edc4990bb51d0e211906a8bb711248e980fb11e2167e17d88fc893f16642248447098616cc270809f1ab603ec48d80dd113223ac47e856b293501b62d78499093e167c2ed806d0c8f163c881406d893e24542d8806d089236bc6f5910280db127c69e86110c161124223844b0b7616ac4318d9b2992138435482e51b3e09cc03645db893e167c2258dcf0bca163c48a85b10b4917662d793048b4b16ec2d5459f83de24542d2859f26e5127e2248447093e176c2ec86471b5a12146d845db889236bc2448e051b7917663a1844b092617642ed85aa8927112470284928e87127c2248f8d1bea121c6d88fa4893f237422484471b523e047ba8da7091a37ac7bc4499893e111c24c8f76893f1d0c24c8e05093e38362448f90893f1d0c24184491c0a3e1c7c684a31d0a127c7c28449003e0064394871b1ec63e2405091b30b1a3b84281829512f13816241860b0c0619da24cc7430892111c6fa8dfb0e4a12647ba848d1ef1126624c84851f0937ee22484471bf63dd42478f7a9bf7121424d8f869beb11242238f81090a3e326f8c4a31d4d36e66c88d6c9b6708a4115876e9b6336c46d98deb1f3134fe22385b309a5330e224844b1c9129c63bf89b5824e35b246ec4471eed1d0e66183ef0e8626d469f855b0afe163c2c9858914e2237453284eb1b7137ae2ed85d92105356e22485c91ab536e69d281351b271ecc41285069ab703e42704d3f8e86156c69f91149a6f0fc421c49b599861d0c22389b51ab634dca858d838ab6174a69bca650b6634da4daccc30e86156c1f786110c16180c30a84471b06210c6c985930ba623744da93a49b27163c3a148e5880e10b23a1c8e514be356c46e86110c16180c30a84470e8629946b789b58f6e22149b390950d063d344da4a5f888e112404f84c291cb111ca8584470892130c2e988e50e86234e4698a5f0ad6027c46c48d38aba159404f88d291cb174c224844b1b261d0c69b85990a9e111c22484c30de229b42b5809f11c9364e3a284490c22182c9c685c109c203ec3544d3f888e5062661cd3f19861d0c5244d91a1364d9a661cd5b14a634fc2238cc31ef244546c1c7b120ce35b428190e8998713ec6ad8a531a7e11242258cc30ad6539c3dd88cd0b821384a6d92ff01ba05bc107894e9ab716bc69b4d578d86049c9074d3f8ab634ea69ec7350b7a420a69dc4471a6e16bc529950b0ba534de223930509a61a0c698c0af1a574c649b34743888e112c2d98521275e134c3618683015e1d0a661d0670f62111c8748d6d0d86049c28085271491308609c8133166d2ab66108b31026a2ab2616c0732349202e02e803103760a3404647698a061da4191880a902f0fd491d463d8b7e1782299c3ed20f912962528f0f0a6e3e2a252c5350a663c62249c63d094a3e442498f82894b12942468f868fd316b42ef463f85160a1c7b4463d9f1e1aec7cd41db83b636ca123c3ef210e4d9a0edc6bb048e218c0ed84bd1b79076e1238e5510c6501402a91eb03b6168c31f81590c7918fe1e183d10daa0cfa0edc86323d6091c72a863f00aa168c2d3843d08fa46e40ed863da242028216ccd3f06a60b62123c24710c61fa435d863d1c52195c3598e2c848f119c39c8863088e1cdc31f881710c61fa41238cc30d6634ec32b8d3c848f1ae412386bb0d6634c472c8df5185a0db46c88d2a9a63218c3f482470cae39446f8836d1b22355a695c8711ab530b613e8df490cf168c890486580ea12d48ea80a122e2076c1bb484f83b6028240bd13129910a0e6cf82831b451fb60df8816811f023c3b4447d80a24722123c7ed10ca501424191eb048e11f442791851b5e34ac24a8db890cb091c23e8daf1a56122c6d448638b3a134c1b684d0909f0f0c2ce83d10b4e1b549b785248fdb36f423e82470f4b34dc69c84971c3d091e123806f0b4611f42704247808e11f42418247088e180c305824d0f4a1fb433b8e4b1c52121c70847a5890602841e183d10f4a1c7c6de884f091236ba427c4471b51091e241804701420f0c1e8824710ce213ca0242478906011c4318021014211f41e183d1045a21948d981db180a4a549048246980b16742694863808e120c1e885a7045a00a443188678906011c050847d0b3a169c43294051a5247aa432c86510ce38942428e3890cf12642438e1e90cb3814704848d1c19218e8b891b3024911f623e8da91caa1fa433086bb1061213e28b87a48c7b3014616400b90c6219c4278791001602da23ec4490e721cdc116863d0c3211f411687370e72112431e86190cc2395424f84a3090621943588d3c85b334f469883d507960ba413f82d890cb08b439b87390892186433083d507a2169c023824b10ca45c48d9812500524a5494948658d6239323d2d1b303b60cfa31ece550936128c226848307960f4431e8d3910ca39140238075014245c48d981db1b26360c7218dfb0f4a37aa72acdbd180b08b43198c0485b30b646074e43a3524c8c41f4d99a35a0232661c6bb1a7130b63f486611caa1acc71e4c058e721cdc2249436945700b4045406d8e721cd435482d100d921964328e0d093638e2432c49f094a3822418c6b11c85203637a854e8fdb1fb424484931c191fb6712849f1c091fa639c8737045a111c31f86188f970ae411e429187ea) (ReplayFast.packedGroup 6 0x92c24c84491132418c4208d830926174c46984e1114a256446648a58892111c261810b1a7d226682a8211081e2722431c93905fa252224cccc30e4a15fc2e187352782387c6fd8449088e3ddc7068f8281d3092c39a860b0c06009c00f801910c60eec1e083f901d21bcc1ce88f721b606a466190f90aee1c6c0b28f09068103a6125886307f21264013801f034e112c0748a1a8933126444c486384961cd4452886301d212642e393c11131218e39a860b0c06009c00f801908421bcc1ce88f721b60c2c0d48cc30aee1c6c19f833d267a3c22074c24b12fe1124013801f088e069c2258a151336171c45888630e4a03a44a78f0f1e1a122478a40e98892111c26284e102163ad47878f0d1e163c54788839301d1218e2e387350892111c249894f0986138419a88632105253e507894f140e2932458c24b12fe007c01381a70896285439487270e22124c33284c105fa272a260c449088e1302452c24b12fe22c41ce88a5003e092c01381a70896266c00f824b004e069c78d48a5918e0c1445248b192fe092c013801f13f2108421281a71162112e224844b0b861bc42ac4a1b93363c6a50ac949147a282c503c56520d127e617790bd003e092c01381a911ee25fc458c8b11336009c00f81a91e3522c646382fd1161266e6d68a1b02ee25122e8d0f70ba21014505497f803e092c013875d08360bbc0d492e912fe227c4a28dad1e3525fe3ae90bd25d2106c177824b13f2266c205897e93f3236445f89ed83063c6a4cdc5c70be21b6c3ae841b05de17443de90630fca210469b899b13a715942e9499b94364d844fc49598aca29322e8d0f71aa2286a125c5d10495245620d89ec8ba31f2c8a185d10f96164c3058603122a19dc6fd49158ab634ec48a48fd893223f22e8c55b133611242e384df09c21a9c06e89590ba2210483189ff1c32084c2078405138250d44e4495992b2274c20794a10ba127fe24c88ea892f125c75049ed8eba4ad24efc3891e15266e2c18cc283b3523c0ec4997a1e610b24b5c1f112d5261e21382ee92ff103c4e04979881e54224b7c6d50b1a382a4b5c735275524ae3648ee4924b1b247a7491f89321f2c492491b82ea3b52488d36721264b0a21ac399086919161f886449213109c97e49038b6e4b5a47bc30b08423552478c09f03cd1f663ec90768c8b0c2c1cc833e8c2b106421b449f882243b2147ce8f04ee3d82125c4930c061854223844b093e092c18b828f145e191424c89111c6228dc36c86c91f71191624f8e29051e37d424c891103de112c3b1851d8e6a1472147ca5f051d167e24c892a851f0eac12583171c52124c30184490c2a294c1478d8f14921b643648f6f1f42539c66194ef1b162964507894f1a9a35a443d882a851f124c70f424b893e126432284990f96240c24c88f10756092c8f1859e8497126447886110c060064223824b11ee47bc349868b12363df47ce8f6b1f663d2c27e828f1f5e1c647d347cb8c22180c2238e25297519166fa89e720e6244224fc64507c638a424984470896127c4ff89ed093225ac4818e3111a6210c83387410d061a2c4cb85b701b6136224fc7cb123e0f8c24c849f11e20e34a05842d2636242420388eb23ee24aa3e5ce290926111c2258a53093225ac48a87cb133629244afc84320ce20aa48fc3e30c8a127c48f896b088e112c718830512f220ac85788d2923f38a44ff8987071a502c216931b1446101c4af91f714f5127e3228e290926111c22587fb20ce127c48f8a5313fe38c44158a64923f127c3ff87f70ff6419c4b5844b26a61b0c8ac88d39336112422385d311a6130a24fc7fb20ce191424c8e290926111c2258915124a240c415935312361b0c24f85208c8b25ac24c8e29088e1914492891f12de1fec3ff90670fee4d4c2e986c30aba382c48d496f8c8a126447883e312de0e1ca0548d391a6539a322c3a9089619144ef897f0d86006497386031abe092a4efce29092636a4529497f92d60f8c9a98883110a1fdc3c0896f28160e1c4bf951312f1266ea7385d292df0ea424c896f13360c14478499b861600641fc81511abe4ef24c6c421270525be4b584991c52124c3018019088e112c5078a231212286c7188151142a15742e9884320ce4d4c3618e4a92d70f8c24c8449198653bc4b5890912de2634716838d05fe277c6af899a931b1124a778493141e112c22389091c6228543fc87fb1452419c41589de92d7330c1f184990926180c00c8447089625ac52c892b1c622634536838728161fec833935310561b0c50383a91c9936a604f94ca92d739246d48381070e25aa6d4c3e31b51392666183e30856126471483a91c924d4c3618e5528161fe444392a70db639663b1872e9cab0f8c24c8e4926a61b0c1c383a90c0600644788e4d82a2392e97392830495392622494ef198621ec44287811c5a28a41c3898d0802221c224844b1ad24a9c36d854f22b6166483988ea9453221c831844929de330c1d4890914520544953934f0db625142aa8e3982de4152716d40b085a101c5144da9a8161fe444392a70db636a26fac5b71be938a62d791029c4b42943494e1f89322452708c28b04e64002702c419240537d624c89109bd70f1c21947cb82a652422f0c5b10bc1189631287ca9b631d8c7d24daf893640e26d6c17502f225626d4c4490896)) (q (ReplayFast.packedGroup 6 0x41526c1c4071afb0f74a234d77a78a08426b5c7b120ce35b483f873e9acb101c6a24d5b904a1ef26aac6a10d360f42160c49d06890afe15f82c107b102762e390f4812f027404b80289a9b46ac8af4d3f8df2065c9cd445584fa193201cc03908a934f6019849d00be4c9a69dc0ab0096006269cd06b0776082269ac81b29661352661c34110364fba61dc6f31ad51afe33d866107a1144635f85110db1021e02d802d010d150620392430a8130e626a824f1e8930c643d888320c61dfc10988539ada214c41c4c058f5e21ec55a4aada9ca2ab412340d788ba035c2694875a3ca07bc2dd85af0b1e15f42c8828310ea16ac43c84e11096048c20f93b6956b20e49b38aad815e1a0c6ea4a7b8826418c44393f10e96037434a8dd694db13ac29e4a658b5e178a52fc1890326266a52cc5c70d36139200cc01920d9294e00c93fe949b0064a5e4a49803245ca51ec019231528de00c91f2945f00649504a2b80324f42514c01923b9288e00c945a94370064a3149ff80324e8234fc0190d3d1a7600c869c8ddf006437741078032041a082c019020903f600c80fc855b006415642658032099237ec0190df9279e00c8d8690070064401483780324cea418c0191bfd1e9600c930882af00640ab466d80324312334c019231d187600c92948c3300646f945a3803220da2cec019226d0f4600c861880530064014400b80161b2a1a9c07509621204324855685b3014478e42838b46373c38783530cd218744ff859d0506168c0ed83c307960f441ba8d9f05b201bc8d9833b1afa366c6d193311b910b663d284dd05b212a441842d987a20f2c1ba82d91a690d4e30e89ff0b3a0a0c2d18dcf07aa0f2c1e8870f0e360dd41738d9f1b46076c1e883c3067a0d4c60782d71ac90d4e0ed83531bbe396c6bb832105ae3032334c61d13fe167414185a31b9e367c6d189e70e1e37222f5c019239601242f5459d8b46373c30e89ff0cd219b41e183cb0e6a10cc2ce8e010ec6076c1e883c30c3a168c6e7871b067a156c4ff85910afa161c3d28ab3186630c44318c1e942b13ac955459d879618741e184330b46373c039859d0e6a1d8c2c880a10092010c269466987a20f2c33494fb1c85283e85b8dd2857b0af46004a0ba12635ca503c3812815168e30e8dcf0786168c1e5859d0e6a10cc503483b838e20ea4ffcdbd1b9e18741e583c30866168c2ce873513fe281e2ef876293ff1c946e748678712515a432cb8919b2512468d485da8922faa31bc65d26f50d161a291291455187e35593668483017c120461d93fe187430f863710ba1adc71f485d8d7618de30f8e3d0d72394230fc2c70e7218dc34942c783b60f541e182c5099a0b1a30ec9ff1b7a53fc6e781db0d763d1414588311c12076c7a2873910ca34e4251861f055e4f7c7228dd3216e217430e87111c8d187e25181db0c3e3d12432cc0510ce0f542d183cb07a2169c0218a070216451c1738669107e473485a826f10ca154a503c73501a6510a433c07510cd27fe3938dce93f30ae489549e787960f4436d8375221521d600c85b10b7603fc43a83cb0786087411d906d20b121d600c85b103de16ec2d5887501ae04144a5c11f210a0eec82c48758b6207bc26b84d3129621d24e5c38f0045272626b894b09a51a8e00c841d054a0c2c83d907903ea0f4c35180292952509a4e0c479207526f602a881b1f7e3bb24cdc019018252d24bfc01901923f724b5cf0b1d0206d476f495980321f2401480bd02c5253e6108aac929325244a78c3b0aca30e24a7c56b0ac230fa4a4cab51572157455b4939a98224e24a2c0190c724cea49fc01522c924e66868d110ac22bfa48fcc810ad62b3247ec8fd1d1209f47ad48fd852e09fc73f48eb87363f4a46cc2a508911f4e07b93008f971fe498d45d98fa6210a2cfc3dd071e10b2224c423245d0b6e3568d4080db4ff416d90ec804f17142ec401980da356c00c87cb0892009c27180fb01ba167a469d0b1274923361f088e48d7b0a3435e459f93fe167c47e906127e122c620a88b0918f0e6486d47c588221f1245fc417213922e61f593a491630e648b1428f851e3d4a42fc85f050e4e8a452c7251f751fd620887f48ea7106c3a9489f81f60baa163c3d5058d226624784a91d3d01b6036891e90c713ac09c92aa90c3107c10e47438b2238a2308c0f71aa510d61f884348c071b2478345d981ee1d0a223d4932585009e2238027088e180c2ec460b8eb6178a301c6830b5e016469e45db80b21adc6dd45d181a6434a223c60b0c221aa43018449088e03ec8e984d310c21342163c1db058d130620990ec8933027c08a449387d60aec0fd444b83b60f541e182c684970fd44088727247503a61fa8432804f006448f401f83823b6200cc0190e6a172c9e080190bb625aa00cc24b004e007c4bf80e90032069c22585c70932130424988c68983171c24c84490ba2418c3fc84e101f6218c2608a0b05fa2702431c9e705fa26f2260c385142a0f74a0544998e6a227c4a2893f12920e141ee940b0ff61ec46ed93c111d5124e45f88b911b20e041ee826da8d6386200cc01925d5008ea719065263500664bf8e3b10c638ec1258027003e12640d486f30c16226400c872921ca0de200cc493003223340bb8a4c8033009c00f801900461304393826d06f122664bf8e3b0b8e) (ReplayFast.packedGroup 6 0x38042ef87290b0e1c6c9c749258702245e1f18e370e7d23b618288ec920b101411782330ba64bcc421816f20ce0dcca3b83bb0d065312473c68b13310cae47383b3065523ce184832a915b41d4216450383e2140a44ac3e127524e9a3fac0dd02211d3e2b585d28a071cd4213908a886310c444a88ce886339a448b89ee885f10bc4c88303138910be17b82fd133d0b5616a83a7087610c41dd82d5046608b41d3833d082e08bc38c885f18420bdc4b342d5885e10c420b841b08320ffc3a78503136e2654498899107d20c240f5873f10f6221c3f782d50e95140e21884170836140c4ec82f31311140e1f6874f085e10c420b85031376259c18482370706427ca79450385e61d3c2188419125a140c4b4474f8862105c20a89251331140e0f5843107fe0c24a36888b0d5d10be2188417082a106c1ff842f0a0607ac3a78a03136e28944ec83e9053a0c243b787bb24ca43dc470474f8a0610bc218874f24ca105420b89bf0832007401281a7115a05d478d474f8d5e140c2178431082a223c3df874f13ba499487b88b48e9f222c3d88431082a1d3c93288bb2566376c482474f911e1efc44581eb08620ffc184946d24ca43dc45445038862105c20a841b083224ec4a0893512c224c4309860d0c0a1a4c354874f0d321a2c72b442f8862105c20c842f12620bdc49a442f886210bc281841708360ffc11687f5136e26544c883e90d5e222c83387412566364475047f58862105c3fa82f713751fd61f681eb0d8610c420b841508360ffc364895b11e6273450883090fe9256e1f68a2513b20c24299829d10f923ce2188417082a23cc492c2f7137d23ce0f58431085e105c1ff860d0c0a1d3c299887b110e1d246ec86db13a215dc276915f0cee1cc2281c5030862105c20a841b083226c453b895b143e27544fd81eb0e9f0c241f487f4886310c41e1843911e610c430986050e4e1a4c3a748f388620f0c219474f845e08b46e0910f1b360ae44b245db874e10ca218c9250d1623cc118801d004a08cc21883a520ba0fc4454899907b207c449881a70e9d10c64798231046610c41ec85db087110c621883f5002e009493281631c5a3ba2479c92508660f6c1f883f5148a2654610843b11e608bc119822d0ec21d7438689b1136e0dd44cc840d1b233abc44588430e961aac2ea4c21845e08b470f4a458d1624922edc7270bb5249602c8925211509fe7e0827f1fc124964928a450c26181411782730d263d72522c22d0c2618143498f4a924b25941fa83db11da36443098605045a07ec34982ba912b225445a491b8b5e455a44ac13f1129140e0ec8761257a07648a4891b0e86181430b822d12561b6428188b51152233c49288a092571d847524503804a005c0b186050c2e1b644958a450c0a005c00e8483010a028423285029257181430b86d912ea25a4610892a94671d84802491b83b223fe1f988c3846208b406982c483b31d0c0ec92a51186278c3028017004a185c36c81691cfe28ca0ecc743002e00940ec88ff02d2240a47fc1d90c0716c495141d98e86181400b80250c2e058c95286d91cfa076447f89ef026a180c91982fd137507660ec8139122f04cc48b41d9803a009477286c91d021d6c61d81d9034e284448d89509cc708bc00e8025046606a49dd81ac8a0708b47418e6322a63a2c28189ee948b005c01281690c0a185c36c88c913d2291473fc139125539f63a18e7f119d076600e80250b7e0762142c2851cfa3d6c13b8f489d5f1ec4833941528cd3aae1c08e849d4f08bc11991829d4b16ec9184ea18d1623ca74fc9dd1d230e1c4b44e85a92e503255ac7b120ce2ad2072c0e503c53a0648b8d8314d1261e3ad89869ca31b8c1af4e45880a101c4b0492786124aba486c22f0466107c0d186f906f923e620288e79c9220aa301c22f1cfe180c3ad88e72892278c49d8a03080a1f648c9837f1c8a05bc0bb89dd106627d2473c8ff121a239c493882b07ba0e3ca2b830305fa21ec48288f321a223e2301ce7f0c0a185c27d86d9004a005c0b18e510c0623fa728ce8113c624ec9d387af0f62418c3fd94e313ea394487b89dc9ca3101461d8e5114060dfc4664e818d92181430b84fb0db23c1a73fc8b528922252734c135027223fa72dce5b1cd23c0424e8efa9cd3122c2488efc9cb739a473384851cd539560cb88329ca308bc419816f0421393611782331c32084499989dc9c97153c2a886db02de4a1a724c8850f02167a723c5c32879391672283850702230a722c8b50712278a71fc017004a08cc116833d06761b540b24e3d845e08cc37c83749c6341544b04e2d932a22a409988f285770aec15b8f4a924b08dc492435f86120d7a07ec0fd10a920de03b807f23a50bb6176883705cd387e42f89649c1b170423884e09c174f0c6b64e09a6ca0842700c5bf14c937fe3ad90049bf705dc2b292f2909703e44254df58d2a138a6f9d35d09c605bc34a93288c1716f43054ddf8afe457a6cbc3f50b62448c6cb90589b7b1724526d06b272a279a37fc4f50336154a010c0210036293237dc6ff0df60f422eec5bb0aa6166c2ee4d978a5634ec6cb4d5b8ef620aa284c5091ab635426ddc47129b5251615289449b5b0a94861894585ce42244a282c49b530ea40f047d987c21f644664da38f62419ca184d9f8a4a4d042904d87a0c6))) (q (q (ReplayFast.packedGroup 6 0x5bc06e812701c9088e0d388ed03923914a22816507c207a41178231046608b4953874b0db609e43fc87fb20c61ec4833941520ae20e4a09935326ce0c7405782230fde0e8c15a837506f23a9c7de83bb02de0b1416f9055175109e6a2292a70db60f84117842d06fe50541c683790f7605bc82a892c8393069c0b288ed04f2107c48681c904460cb436d83fd11c2101ca2292a687fb360c6ed8a7306871ec4197c84313a50cb6117823306ea0df41bf816f119a238453981330aca382a111c7fb0ffe1ec43fb8ddb1072235405785d30ac643ec46441c9804a005c13c8163121a107c0d3816511da10ac11782330de6140c6a1837506fa0ff4394837f0e3a05bc293832d109a07243fd87b11bb623542e9856308b223220e4c3e1045a10b41d994970f56088c09989d328ba0724144897a865b1edc6ed8223860a22820d3c16509f60074476842b045a27ec19681a71082210c4269063110e1ec4833878120ae4d4c09386c3085e27d411188b529c624ec20f832f1406140ca4b83fc865f08bc11992a7119a1b6c1bf83748447224c11181b304f224ec202821320aa018c0be8852834f0cb427d832f034e1b0c907834326a50cbe1178017004a049c0b19057074609e43d78e551276418c44389f5080a415472685d30a6e10846b98a02834f0cb419787af20c610bc4fa89d3034e22d2217c90d09da15dc9d886f91276166471c8552865f0cb427d83e120ae0cbc1a1c893045e088c43d9063068606cc1d182791caa24ec4fa840504264154031817d18610d0e43d9063110a22d44e989f5121a24ec2ef81b720a90cbe19788b513a651344fa432d93ba3a44196432fa89a069c4fa432d88020f84a05824729ca1fec3ff8683015e1fdc2d993ef08b2368c4f489f503b3158c2e941a78ba6158c7e689e882cb181430b86d911da0594012801702d6069c4f781d9086222d482b82bb8f62210c3a741d983b224ec13c89dd08020f8415d871308590aee0ec893b04f23a7a0ecc3e1045e08b42028713085a0dfc4b4827b050e0bfc1c38fc71dd626544ee85011209069e012801702d651240d381d884f308bc11983a312e5076621888cf20ae35f43d884050802210c4a88a1113a6243452d41a7a892069c4ba838d03b20e3411682731e7d0766117822d1f7a3bc47fb41a7a8920f840f4822d06fe0e8c508840128160c2412394e50ff21fbc15a8e85134d059630286170db2009400b816b003a23b4117822d13f62984364813f1dde3bcc7838983071a09e477b87271e09007615d857d085e183415d88ed0856069c36d81d9073a007445d8401085607641ce837f07c2005c01285b9115a0594361832c803b069c36d860d057623b421581d9073a0dfc00b80250b72059419686c3065e1c749078701003a26420d3c5730c1a0aec1a188ec803b00740128987034e17721a1c42b03b20e741bf83e1002e00942dc8165065a1b0c197871d115a397472f83ff21150cb621581d9046608b41a183bb0bca10ac19681d88b7310ac0ec85b907c200742d684ed0daa4ec46d18553024e432c3fd87d9130e502c51245738c1a0aec476842b03b21bc4385832d86fe184c196830513110cb61bf84070e02233444a83f7065a1fec2b99067212a269a309c8e10e020fdc309460d885607641d4842f91da10ac0ec842b126a0eec1fb842e8bcb1d6c17745df87c21e043db931b1ada226c099893a85770aec21581d910ee1d6c2de85910bbe1f8c2f245df802e009411685910b0e05942ef45e59c7e005c0128233045a161c39191088bbf1c5c38483408b0b1d6c2c885e48577183421581d90b0a0dfc15d8e3f07ee23b4309839312ca0bd44b39233071224b42ef896c8c2722a417f88a0885f08bc118929f085d18362c282bb11c20e4c4c442bb8b0a0dfc21581d911da0aec181860d12690aee476858506fe2504203842b03b208bc119822d126a0eec1fb82bb0d860d040938d6d0f5e1edc443888526ce184c1ba842f11ce48cc6ec89548c271b6c3a442bb8856076449a83f721d2220c3bf88390c2618141168693085e48cc15d89309283101c2c8837f0856076400e8025041a177c0d881e106fe24d41dd822f0462049c6b687af110e35a4a1d86af137d24d6119822d067a355c19d45df880e0f841178233265a177c1dd86db2709177e1178233045a25022c2c8ed0bbe1612306c3f7136d177e21581d907520f84116860d1c8a24d44b085df12b605bc70445df885607641d485de92b708b421581d907520f841179397299a1b0c456494186f20dd40b783bb04220cec3dd81272491183621581d90752494c2efc42b03b208b449a8a2508022ab22c2c42b03b21834117801d004a185c11985850e0a0e7471f83bb06e6177c0d44935880e0f844ad45858856076449a88ed12820fdc21581d913321c04470858514e51c0620387008b0b16fc512898902f226449148e0b010a158452a858514d12646119822d13212666119822d1c8a1c045398a2511c225840bc91931323049c09a83430daa29a24a0c42b03b224d447683e1132226647228941136e0bfc4c44941885a1fe44438dd91176008c4a049998856177c0ec470187c208cc11688ad0e021f624c8c42b03b224d447683e1142e29cc46a94570bbe25524adc8ad24c21f6249ac22f073a398c1bc45df8b7e005c012822d0b5e) (ReplayFast.packedGroup 6 0x20ec23687850f0614bc3c7880123120d3c1a4811b016a02dc1f5829d077101ee0188f5104823eac6e3802f00a601dc78c871d1ebe46147d1849523a23dc414081c71a9248343ea4077805e09047d591851f4600c47a891d11ee2071c041816f03ca01dc2aa84a505262ada03bc02f04823eac8c280311ea24744041816f03ca3e8c7b881c70c62014c6e38dc9095e0b5c314851f08ca006c7af8fb709f60a0412f8317049e42940b14031805e014c1208fab1b9200c47c5862900dd00c6144802f04823eac8c28fa3092a0184233803100ee3c6425281bd1b3101de0048f5f045e00bc1208fab230a3e8c030803100a604748c3807d1ee200a46c080a30f0a1e0c3c7882d0f2a3e5c03d8ec500ee039c2f482f7047901ee1178d3b23c23ae203cc0091ea101be0048f5e80ab44d47af402f81c63b9c6e38dc900de3b1403c8f8b095e1ddc746802f00f63d7c004827d1ea2015416b91eb00fe13ec78c81b5023237743c2879d2386509203dcdc91b8e1ddc746805b010218a416b804f1ea23ae414482b7014a4384052802f0f2e1e643c7882d0f0e02cc11c8133010d01e60378ec500ce18c47738079240e119c6e38483097a12e47468fa3005e465c0e18f5f01121e143c1882d222211ac23485e9094a01f48c387231ee23d441438fda80f301bc43740778922449a037cee704ba01dc037807b00f23c647468f8b1ebe00bc13e8e2304c1097612e8261914a3e8a12ecdc91b8e09747a882d704c23e2a16bc4af107a19248f5426184ba3d441308e8d1b8e1c8c7af827d1dce070c017805f092a4602130cdc70e463d7c02a8dc90eee12f405086171f163e5c24683a91b92371c3bb8f8b097a18c47b8827b10e2481c7da425d80123d7c0b8c0fb2a0501961308f8a8013371c6e480091f1605c474680651efe08fe3bb80e384823eaa032cf9700ca3b140048f8b0d6613747da406582e23a3411f8eb90086019416b80091f1601d41398f970d763eac12e82df01c61f0c3ca80e701461ae47d88fbb002e18b438c86bf0d8200a216fc2af05724d2c7d8425d80123e2c0b88e8d096e01d432d80dd27b908fe3158273056e029416f417182e208fc7bf42418d763e5a0b8c05f00123e2c13981711f5609043268db71f6a1374762424180621f4441691fb0c4a3ae42668fb082e300c402f827302e2090476282d723e21e143c1882d1002189412e8fb10bd213347f58eb8848300247c584dd04823ed20b8c0091f1612bc318865b00be09cc22a8ec509ba3e5c7da84a70c9a3e8c3ea817129f61e247738ddd1e31115622a8fa3094e3e5a22ac0091f1612bc32d803129f63c646f6872b1ee108fe139862b1a7a3e5a01bc49d1f2d002622a8037090600247468031091612547bf8fa30c624614773872b1d1a3dc40e092071bde3ed2004c03700123dfc2428f9683db466401dc71f1f6d002601b848308aa194c13980490c62119427d8f97091a3e8c28b91851f6e3b9c01d823f0f861f1c400879103da3b14085806f1d720adc05b80090c763b0201bc6211d1a00dc7cb46218062465a22acfab08aa3eac2478f9688ab18841398766806f00dc35d8faa806f09cc8f48ec5006e042c75c403784e621c47da8e0f1efe12f478f80370c4a487c7d84241848244bc22a4345868a1af475c8d3b1dcd13be2778d74807f00fca0842758e5e09d439948e189da4c4246ac015002206b21a1c3431bb5233e06981129193101ca2748c79456359a461c41d077a0c44189861d1b5922ee23891a2916b1eec8319067108222a6a3b86b90ba922861f087f90ff6418c3d89055037241da44dcef5036a3a62449c6951d91206e2ae8a6c857f076c15f40d78b6e035a3f1c3dd13950b660ed82d88c2b0fc430a47ab893637c23a3c38528811c8e0ed91788e3b076c851445580be115238bc3a31ca91bfe2e286fe80430054010470b882a231a384c4bf238d1c061ce88f6855b0f1c15646d983b63d0a363c75b1875185e31994228c271a3c70e42e185c21d1a306c3e524a118161fd94808bf7094461445e58842288a132c39d04c9177e2c68d288bbb0ea4a4345b988164d821eac3a123d90ab61ea82ac8af7192432781f503e611ec4cd802908c244322b9c4ed0aea36ea1fed4210ff10da63fc859e85e3106c3ae82ee84634d2440d896e82cb0da4178401d932e174a00bc3fd11fe15cc1fe857b045a08c421788c307ee059417e88c307ee08b4118842f003a23b44ea8431002e26fa2bdc573138a0bec4b8457387fa08bc118822d01a60b141dd929e8a0710941ec443187c23aaa217c3fb26d90ff616a899f060a2592196c41b22790b7e01b910504790ad67e184e084f311c46a642338af6440a111c3a32619072634c9328834f15749794165834e278a072c6c70d8a17ea012c3ef070e10b200bc8ed034e08bc00b8025045a072407281b3026635f40b18edb1dba1014139892c81cb07240d3816511da0f84117822d01ca088c72282331caa238475787fb04f108ce722857709da0f8400b802506fe0e8c21688ad02c6226c47087f90d864ec42cc8d888447391c210816f032e38f444d837f080a3822072c1c9045e08cc07286f30842441c1d1837481cb072447681a702ca0f84722822311c216341d180e5085a0e344c440e592c239141f0822d0ff21fec83187b120ce38c410990572826)) (q (ReplayFast.packedGroup 6 0x297a144c0170d7d0a0600b8d5484cb005c37d40fd802e03f2130c0171499097e00b887484bb005c6cb4241802e17aa11fc0170d4508f600b897e8473005c4cd4019802e0062117c01714a508b600b8a3c844f005c51b4225802e28ba100c017145507fe00b8a2883db005c2f241cf802e286a0dac01713fd05c600b869e82af005c34e411b802e1bba083c017020d041600b810481cf005c13240e3802e1bf205ac01713cd02ce00b88028147005c418408f802e4d6a046c0170f49022e00b81568113005c3364087802e1872041c01707a100a600b802880ef16bc6ac80d1251e375200bc0770602005a03dc6f11e4101e6274825a80ef01dc4b882d5055e005a03bc303002d01be1fc886c80d703442db85c901f234e2033c0d126bd019644386ae80c3496c415405f86121dba02ec3f70fad016e34a938c80ab418c44393f5251235ca01ec4ed0aee45d48da8550807713b42bb85c108f2203201cc8fd0e4e3a3c13e8f60806f0f8c43340338232018c3b2403180c602941bd402d808a115c014811f0aa50026071802d1ebe01e40188fa30e5600cc74680311f463f5c78c80391dce04640048f7f007a00dc7b881b70ed200ea01cc0331d1a00c47d18fd71e3212fc01b802d1ebe47447b8837906a209ec613403180663a340298f8b243608b401b802d1ebe00247bf855b00623b9c8e891ff00aa3edc29685550c4e13f41128071023a204c30e90b7007100c6018803700123dfc02d8f711f6e189c417852d00b9016e0198e8d00a63e2c01b802d1ebe00247bf843d00b500e601c8eb880bb00cc746802d1ebe014c7c5803700123dfc02a8ee70062016e0478fb680ab3dc40168f5f00663a340298f8b0ca6486c30b83f7006e00247bf8dc923fe3edc27e87ed1e320ccc6e191df1c4d014e319865b268d00de0048f7f090622947d184871f16196c01b90e71ea100de016806e8067016c0168f5f00be00247bf8033050200dc02987d50f1220646c6808d1f4606ec78c916700c1014e0168f5f0502017c0048f7f0066014c402880f0f1636340468fa303763c648b3806480a700b47af828100123dfc01980531e3217bc229405380123dfc02a8f8b00a63d448b38fa31ba23edc8ff84511dcd01560168f5f0502017c0048f7f00664494016805480a700dc0298785216e0172030d1351f1501760048dd31efd014e0168f5f00123dfc01b8281006636344058fa31e32459c7c5802d1ebe3c7c0f64037801200dc7bf402d82e200b408a402f8b26079a016c02d022614547da86b31f2d00b60858ec5008601cc32e937b005a3e5c029802f1f1647d425b80a10746469a017cf1900c600247bf8dc70db23d44315865d26f60d1c039802d1dce119c242805d1f4612fc427802f0141017625287a2805f371c36c8f51005a3b9c7b881e1005e00ea029c04300123dfc6e386d91ea219749bd8073005a3b9c8c38f71242e3e2c242805d03a6014a02ec04300123dfc05084bf00a73e8c1438f22805f00247bf8485050e13fa016c65d045e00246e38dc9005a14b40178e8d0e1201cc9bd804523ea3e8c86f841d094a04740e78dc306de00a42d1906b055616842cc83d9015a07fc4ac8337220100be7cb80091efe00cc24e802f1e3201740298f5123a247fc7b88fb70376189c0448cd30f09014e0178f191f2e014c02dc0671ee1014e0048f7f093a00cc0358052805f3e5c32e822f00123dfc6e3811d230e01f48de8f7105b20b441498f51005e3e2c8b38fa3038e016c7628d3b1bca3ae202dc0091efe1274019805b0582023475c878300961e548d88028805f371c03e82d91ea2461c7b8829300123dfc7cb849d045e01841a2802f1d8901ae405828d072d00b601680678e4e3eea017c0dd01060452016c1711d8a00bc0168e8d1ee2197403390e3237a09ac7c58f1903760a4c0048f7f091630cc1118ab280cf19747668fb11ee200247bf8dc71b920a4c0338f8b01024d3441f91a905b210747a8806b09423e8c8b38e430e3e150c2878fd3077a0f341888fb704020c8475c82cd057901ae7668fb100b600244fc8f7e80cf19747668fb100123dfc245803323e21e143c1882d22221d443258f5124163ed2017c02d1d1a3dc46e38483005e3e2c25980811f460b641498f5100123dfc88c80539f6e00c638c8fba805f3dc40168e8d0526120c746806100123dfc01991ad011500b61178073008a437c168802d08ae047424184b7005203b47c580a31d8a019c8d08468805b01cc86f865d26f610746e386d91ea23c647e98377005a120c25b8f8b00d600247bf8469141e204a016c045045e01cc32e937b062200a41e690df083a371c36c8f510e123e8c0048f7f1b92028407688c3005a3e2c8fa91770cd24a4a016c467090e15546198cd5046e31da004cdc7005e014c0168e8d00623e2c1208fab230a12f47d1851f1f6e00247af865d0db230b403990e526f63d447cb8f710142115c4758d3f064212342528cd4801300c401782411f5646147d1802d1d1a12f422b84a50aaa3c640048f5123a23dc413d85fa806300b47468dc71b9208fa016cdc71b9209047d580311ea201dc78c802d1f1601fc16b402d805e09047d580311ea247447b88dc700a601dc78c871d1ebe0a0402f8227230a3e8c0e3822d024e3714220849500f63b1469d80191d72028c01680010ed6) (q (ReplayFast.packedGroup 6 0x1b0c948463b861600b446d8377083e18ce313889c859b00b446d8d63116e0b3446283d1071a228a314c0f1083e16d410c8199047a0d1430e40f181e24bea313c445088614660f58814859b00b446d8d63116e0fa42228443082a0b3444e81eb08261fc4287888f110621043a587410d56173a166c3f50599097622284410a7609743be83b525b107e6313817703f223a40bc8907083e4b2a1e8c3e30c5107e629681f90c4e05dc0bc92b30c6610fc222844307c6205431483d11b4a36d40db85191af118ce0b789471412107c761448b891635d2315c3dd071e18a62228443003a0ed440a44ad895a152a313c1f9088211141b0853c8c4b172c2f0448b89e2041222bc54310a907e622b802d1246298c2458a790c4a25740fc92b3147d189601685cb084e09841fd89b30bc20c0c51f461d8112201a245c02d0c3a122c4ae461d805a36fc4fe85b50e8e288420f890302ba052c2a1821925f60d14100454381e2150a2f0c3f50832098222bc02d08ae248c016886d07f2218c4fe445788ae13ec29683d08a5701d4a688556892b01d47e143d1805a10fc2208db51b560f446d244578a1e35721e8c4ad0b290d8685985d28123094c1b0402d92361d8401685fb0122115c2228441145a28ec2af83d1118a1254521852b128e494c5048551881a1b8c29d877d25b114ae0488495148607ac2fd8a3b07a223140168457145a157c22284430f36147c252825d097e222c4f2816f0db6282435788eb138d125604883d1118a00b42fd8a3b08ae28b42af8441092a07ac4a3854b0b22388224ac091092a450c4a34495805a17ec0488a3b08ae28b42af84a503061b1c50443d1812217ec51d83d1121e00b422b8a2d0abe1252287c44508861fca1e8c02d0bf6024451d8457145a157c21f84450a1e0f4441488230a0d0f462fd8091147600b422b8a2d0abe111422083d10a7a251c0b781790b7e1892287c5b1005a024409381391bfa2792016c0910c4e24ac016425d888a1104287402d805a29ac3af891a805b0244313802d0ec214ac2df825d24622462295c52b005a1d8422b8445088215444a6895311d236fc1fa8d8f127a493c44e89430ace05e42068e510fce14f22a8c7610aa21644942802d125624622a8c4130a5600b43b085bb0bc223442a888968bc317ec22b817704221ef43be83d10ab6178430e45518b0e1782295c761005a17ec48e8a5d0b62161c92e402d805a18a42958591075624ac4a984130ec207a422284430f361fc44458883282e1d22016c6290a561d842d7802c8a5718a40f485fb08ae24ac52e8a4711a2154424589530a5605bc252448b8826122c6a846298122189e9528a348c4b218450445fb8afa38a2167c2cf1ad917ae4878d4711d1129622284410949152e42a84dd2961150e07580891205145e79284ed03ea07cc28b819508f649a228bc08b00521184291443d88c200a2048c743012101de1028076812317ac2fd809108ae10f42d792ed0c1629d452b854312c510f62df85af2276182c28b855b0a9624a2048c5af24c610f42d792ed0bd6024431288e8887b16bc97684070bd6380489d870f001213fc0f4843c89ff247437184fe8a2f161c3f440918122145a312c1e90c43101c21e461d923a159c489409183d6111422187f301221ebc9d345fb8bd6225c2d785fb0ab649f489d88e3113a180e53d8c048bf716bc30588e3220617ac44b858711a216bc97688d703d210fc22284410886207c3f884bf104a1df444788bd0a0e14f429d86af22ae04fc0b786db115e1ca42f7cfd3116d17ae22285eb120621b409383f9116e17bc2ad8587255623422f7c5b1220517ae2d892630c0616c497685eb14ba21b40fc83bb1a96254a2f5c06b0b624bb443683f90bd607e428f893c8bd7255c47c89f68bd321b428f83f913ed179624685a38a6e35ca2d0c6f9072d152e25b8a6a821316bc0f885bb1ace04246eb84e10d4a53642a582830b5515ee3ad891a8aa315442b6856714b91546468855f11ad02461f18443088a07ac3f888830e7e101c3cd87bb0ffe17dc2f68d510b3e11a404886ca8a87159c0fc452f8f02233228fc43f088a20ac364911e8a2f24740fc88968a1f0dbc8fe44ffa4ce241a0fcc3d103f2538a27ec2fd060623ec94d88f4897f111422192411bb112e61c48894896f10fc22281351b264e9a259c30b26c512be185839b1bc5129e70d86831a6243ea252c36f105214f2241c4830e81125621f8445026a364c6b7448d83d6111422185970f820842245c7bd0efa0f42243c0750051120e3418e1a88df1bc48af446d8d06429a235d3d5123111a620285f70be6222c3dd87fb1ae608448ce931a88af163c7144455813e043a229c1eb088a110c6f9879b01ba1eec9f8445188e2247221ec44508861fc4970888f0d5a1d2a1ecd23f103d0f46222844102ee14f21dcc5c524d109fe708827e86f716d40f7847106f50e5e2da81ef0aee13b48af837b85063c921b7c443088a1e6a1a7c3ef1a810d2641588830fee1d3a1a2c23d08de02b219bc5bf04020872199c5c90b6e041419983cb0786087400c9058866707bc4a585aa80a30144a12432187064ac216fc0ad14910b66212909c85af0b6c8db42d58eba1d4a016c5910c79005e00b802c859b005c6de42c1802e231a15ec0170af50ade00b8d3a812f005c04b428d802e) (ReplayFast.packedGroup 6 0x1fcc1b444539b7e10fc222844308d207ac3f9836f0ff21eec22988c511ae415470c8537117a0026379800888d322742b2895688a7159451d89f7071e52e221fc6f1072d0ed63b9886b0d95001e0c7823b000d0d1621f84450d9220ac88e850a800f35641a28007214a26e417f898a800f35641a280070653429418189a8800f35641a2855d000e42940c2c9ad05fe25f2003cd59068a15742b4855b0bee17cc48486f100121b9443987a707c606cc21f84450882110c003894d1d7e24f4415887b0fe636ac6d284b10651001e0068007088a110c0f584050fe612343fc818506aa10b21a2c345076a2424222844305e228d44a390a51d7e07ac4d089e50fe60fb4364887b0e7d0ed61a2855b148629ac2db8205215a15a41b380c514ae050c04b83ab25ba00a21a2c3b1122a0cce53a855d14d508ee0c783330476158c2ae8565068a08ec1db856501a20ed21dbc445088607ac92083b6868b03441a288d121f6232a1a2c90301a216dc1a243b5876a4b9444e4345840a050c1a2423b8886111411d895703d61fcc43d90a50a6626b211dc3d1147603fe1fa84190476172407f906a87a310ac3a28621005a1d8c6e543b7882617921dac9570aba254a1d8ca3b0aba28d2199c33303de0ec410383c30c910ec6199818f0ab60f442b483b11b16064497e930307fe12941da847113d628b450686c912490ed622284410886155436d8749111636ac3cd43b18ad2156c75f83b1088a110c4f5894d105607ac94543b1876221ec415893d08e2114a1d8c4450882110c23b41df82a23d1c960823d032a024c0ef4329887e11141da83b103d60edc49e882b0d9221ec44087e10fbe2094285812703ce077c1bf83a302de0ca44a1892f04e60d721e8c333088a110c1e88a351b16254c0f584130f36222c3dd85e10e950f460d9852d001a001c2228443080e0f8c97f895303d612341e887f30f3621cc3fc888b0f4e10b43a4835503090f46222844303d61e6c2344333831e156c199856f0ad60f4452384ad12a610f6209843c895b15ac9818a13081a15bc523843d888a110c21e879b1116016e02d874a887b110421e44778fe610f62388daa87a3111422183d103d6104c3cd888b08ed0f46222844307a20ebc1da840d0fe621ec39f86c3087a4f5c4a6443da6060ee450643d1887a0f446df84ed127a25342e08471072e1be44a183850612392a21ec43d0ff2221c23bc53b0e9110f66df843d077227ac2cf8a2c877317146df84ed0b6a07bc1dc93b120b2148c36883c30a210ee62e284ed0296057422b8de9011a00a423b83b888af171427685b503de41ac1e585aa887b24f42cf89468667429443692b311560f6c1fc88c5116e0ccc44e802705ea22ba199c407088a110c0f587f30ff221eca5c94f30e820c6415991ce81ff03fc199437b8d2a15420c7c43d06f6063a10dc5c5020a086c22b8d3886f711142218815076253a41da81f98d5a43b20c7c43d03f2063c0168a6f0e8a0dec46d84ad005a363c2bc8db086f700b41bd851913fa0e1428f8a210b42298a28cc37b005a0fe49da8a630a3228fc1c989848a330dfc016881113ae10446a3895d03d612340db851886f700b41bd895d256628fca5c83e30c571fe499b85e9a0c6178634a93f10aa30374764453b8db60e5a28cc44508863f54283437b805a171428c812706f628fc6c584190bc2236c10e8a6302de141c9be81ca86f7101c28c81270b8a00b41f1842d0ff61ff441187ad0a0e298c0a988db039605bc2bb837b24d1141e21f84450a0d1466016851914c6147c75d89fc8a33171401685190bc228fa28cc4ed0b6a00b49d885770d864c4448b8a208a0b0adc10e4457817a023221ec1f9031e00b421e84570a0a29bc1788a3e8a0b141451d875d0c4e21244ab450585e211142219143128e07ac3f9887b0a6642944d0445788ae1412256cebf09591416016830313660bf494d89d688af189c22b86f122860e5c4a9851f00de24f222bc95708ae17a452e44a58322160c0a88da8887b00b453c81f90c4e01ac4b143d18b8a17820fac649057a07d40f98da701ea10f2166c69504bb03ec76441f9805a248c222844303f2097428c88e884bb08342f541f9805a248c0fc862711d2063c48e84450886359440a83d106fe097444b862b07122404259890684bb17140c890711b0a0d5448341f99252450c12e88e8831f1104166818f121e14ec47481f912521f3c42a816f094a1d7471984dd21f907e6166853b11d207e428293ad120d14ee166825d805a189c491418f859a00b44918627005a0b3449188e92286063c3ff87f70ba5063e16688e903f224a4203825d0a0a1b6c483818f0746107c8b1890107ba10b41c688ee8a0b11142208550895b298c28f89fc859b07e401685b71ab203448398903040a050c1a284ad12ba298c4fe81eb059912b6093862709590d1610483bb020a08640c6834503fd12b62228953255624f21ecd33f04310b3621f844508861b241ec41f983f2225c2228441059a1b6c29d877d108a00b42e988da859b0b34256825d11c512b62208445059a14ec414843f08861e6c0f58e2f1c2e393c256889c859b0b34471802d11b61414319816f0f9e238a282c4a503d6450c44e42cd805a236c21f844508821b8c45e82cd11a2147c45b83f9073a18ec0b7881b1052208c2838505024e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1754057816d001628d41b4802d09d2030c52343af8c620a02005c00703d2110c22287f1110643a42cb87b703f641dc3c085f90bee00142f985ed0bea1014005842c86d302741dc802c86670274199802c813b001c0f48443088a1fc4441936707a21a0c1b4802d000e11142219307108617540f487f1110602743db888b0d561d2c96183af081a07ec87480af02da4c5c4a9907114250f461e8800686d3001c1b483d187de11421b4c445088600b4003930711160da41e881e9102a234411d856900b6232a1b4c3d106d202743db8007005a111422181e9102a0ebc2098411081a227445788bd07421144468823b281e068c37c85ee88a3001c04e87b703f602bc222844303d21fc444187410d0643721e8c02d000e111422181e9102a15bc2b5809d0f6e376c983884313a60da42ad83d108261034228845312a608ec4f88a1303460892229c007013a1edc1d781fb015e43ea228ca47149625344708a0c87a31114221802d000e4c1c445874b03d2210c2ea87f11106187a1dbc6d527ad002e191849300150da61b483d1076d10f61c3892e876f00b4003844508864c1c0f488150f76222c4a392c3076e4fc434a855114750f66359874a86d3001c2228443260e222c2e480f91a960ffc96f874a868b1b54322409d800e07a422284430b2d00fe2e3809d023600fc3aa42cf8f662094283415f8dea1bac041415b805a001c2b584b682a71a0c26b41058b9203e4272402d805a056c016815f14f20b3c46d800703d2111422181530fe221ec44783ab0d5e4254082403d832e20cc69f934d00790b3e016815f14f2351c4ae8413059e29bc0bb848c859f001c0168d4712ba057c53c841302a612343d7816f02ea376c51089fd044b1be4458421b87e6543210bc00703d2111422182ce82a700b40a98d4712b9082e00381e90a1d081e1f081831c1106d6279917e818b15e4062418f88be1184140848b09c9057e8a1802d12ba001c016815f147e110c22281e90fe61ebc6b68405091a05bc43d87f907de4d4c98d832313fa1c0451083871309057e016875d083634dc0af41059366478c4eb40c58b66145a061c09f022d001e01680071246063c2ad844508860314531810512ba07ac0da8a6f0abe158452888db0fe621ec1038a79097e20ac51089fd07460c2c1fc8151258207840f392090312030c04b4207805a001c49180c514c6063c0da8a6f0ac2236c48a8a3f020a25740f58443088a1fcc43d882b28ee27f43458151250626ca0dac02d000e03145318923031e06d446d856d14a2081c53c873501af16dc06b4207800e00b40c780c514c606d446d856d14a2041421e895c836b00b400380c514c604144ae8923031e156c0a9887b1056077c4fe415b947e0c144c240d783de170470680d70b5603bc07a84f50051054e0f5850e820b00b4003892302a63af401680071246054c0628a63031e049c08283c7068a27f40a8814902b6236c0da8561042e29bc056808c820b049c0168007018a298c4918153068a27f41fc814902b608242cc810520d503f620c85c50a0a3812062c02d000e248c07e820b12ba063c2ad821b11b6081c1de83bb25ca453410280c5047a07fc1ec421b800e00b4105895d01fa248c0c7855b043629bc2b38a510b6a4f8422c84f109a6035c11e810508e646aa10dc02d000e248c07e85b503de4ec401d82250e721922105c0fd000e00b449185b50416086a1afc3fb1c25082e202835f000e00b407e89230b6a054c729820b13fa0f0c1b4802d000e248c0f7906329c61924537435f800e00b446d802d000e3564491421b86ce28fa0afc75d01c103f607e8153805a001c068892281fb00b400389230b6a03f48558a3e81fb00b4003892302ba052c0a98407080a100c53c895d01fa275a0a9c02d000e248c0ae814b0b6a057c4ae8153043629ba0a9c02d000e248c0a988db031e159c87d8a5082bf001c016892302be27f40a988db031e156c2cf87e30ff229bc276843f28f629e2130ce4928ed001e003835f1252171c130818f0ab61144487841b05e20eac3ae85f121ea247408d855d007e2462228c00706be13f4494435f800e1114220835f123a114447485eb043e13fc47d884b0d3205bc2a04451800e063c1af83b712390d7e0038261088a110c97f88e903d6104c3cd888b0e961abc16688fa865313b470693e1056e43ea130c007031e156c44b856f0ad615944898919123a13b4130846f125109860038897031e15ac48c8565123a13b42b789130ab6098447485c52622241c206845122be49a436d816f0e9222343f2835f12021b542354261800e063c2b2891d0ad624642b7902f122508ee11d856b065108ee468856514b9061651a856b1189001e0c7823b000e061413083b9877215ac2b28a6b05e229721dcc8e311a20bc4194c55d11ad09860c28261118a42941dc42618ad60ca451a41858ab606141fa84530ade1594130846912c629d40f5836f0f7643dc2d08a2688d30bc43ae89571b96493c1b78a190f7643da229c3f511c60bc43ae88d71b962124927836f113a22f43dd8e1884c31894234418588a6061447188c50b96109c13083fb07730c0c45541858ab615bc2b284690b96109c13083fb0772061451d43b98b960ee437884ed0a96153a234ca57077229d2229cdbf088a110c229896311c6290c50281eb080a) (ReplayFast.packedGroup 6 0xa22372c6b90dc9002e2a4800a831f07c40c7446f8afe11ba277c73709dd1dde2b088628d2310343bb452b880a1a42258c4b10a550f461f883d08f0b0fbc757478387de368a3bec3e111591c4e1f78712804b1004012477782f239423bac40525e51dce0d9894e847f0fdc11f476d8806101c2028bc88ed70f8400e45e191161eec2f092c28ecf104c3b347698266464a3b3c4710b82418c4438213042203740b7933523561a549bf85588ecb0e4c597475782de1c02007c79f001d1d561bf84428ea704d4665464f8aa243c213cc64f0dea09e23a8d39f0da6020a144c5ff05111c461f481ae8db31c44394855485270f8c00e427d85263fec13e8e9c85270a4c36c45158bee145239ec699093d1bf627487c48cf71aac357465789d2528a327c4710c9e11c42e093350dfa46ac23f447da506036c23e419b8cf6195c354408d8432066c04647238c5a507238fc5c326a11c263588f948e0f4c8482540c58b8203122f6c5c126a21c0c2f682808dfb11c48e946fb8c42386a377c2a507e649d485346598f76418c3d8906710821962375c5ff240d1ba637290450d624122372c6ad0d6e411a335cad70ad22b5223fd30f0d5101ce23f807100e61554392866a8db309ec749447d858a11f431cc2cb0c720b1228ad17b0d52188428a46d7a71a0a0a365d0e30e4a19748de91a28d7f42ec392870d0cba43342aa46ab87de1aaa35ecd0f170235bc58046ab91161c1c44746a38e9e42c46b7469f87ee420222fc6d708bd1a76276854f00fe45d2231cdcf08c511a62bb86d509da4f5c8dc846920951a46203840117bd19d6310909689ff13fc3c646739a1e3344a078b808cdb5054421465b9a062de4a078cc88a8f1224816400b8a8e002a329c0dd27e11936421884d0f02147a325d4491991184e5f5856b1541118e6e68648832b062c0ca85970b3a519206cc62101b2137426a861308c6020a322c3bb1da118f60f993c689bf166c26f8d61050117be5fb90551a1d031e2f780c70051145615482ca8a071cd41528502875f11c49c69343075e131a1bec51506f918ee1c793368c67101c4209299109912ce1ce84b28c4f222c83386b928ed18962cd8fca86fb0c2c1be46218d221a3c04145ef8bde00a20a7d271029d187e203859e892f1c6c394833e83433ab43d58497204902360d085ef011917ce2f98af707022baa2fcc6730cea020a2fbc4790dea15522fac56f0ad6346a2f9c389071e331a22fc45f209517be2ce80ac8bdb13cc8af45eb87ba281a2cbc1950b2d179627490f08bbf094c1ae45a189da16cc2ef4597831600a22bcc5831b5115b61c288f28aa343ac3574169803600440b4454b8db60ed22a0c65705d514ee589856b1a4514be00d84808a47048c9db451f87c6505498d451990862134a0a852e8a2f0f9c0fd42758c02479a026c72f04ea013439945138d064c82235c40308d5063e39a85cb09de063a288c3f30a1f0eac40844d9a80a4fba148c4a717d9053ea0284d880af117402b40d5829e0354148411f823e436225fc6cb10d212fa092c12500510ad615a8dd687630c0c626403387621192002c005006500c6002803081cb0014072450b800a214a283c0050ed9003e002800e8a0b00143ba44ff800a1d9227ec005104113d60028850897f001441a44b78a1a35d2256c6c90e79129614191ba891b102c0ba848b826a464a23bc73702e102ae1fc80aa88d7100464e44698506144a229c4031af911462538b04888b210c221c7b120ce35c441c927326cd11061c4906e887b129c6824437a132210a1e8c41b0eba10da1ccc30b1ae106461cc819086274224162894506260afa19bc8b129c21c2a055c5b122464164025841f066e02ac43c43b98eba499208dc5c702350ed69f190f68763005427c411b8eaa1ba408d436f8752491a1b4c76112350cce1a786ad236d0b3e03180df042f1ec410b423b8eb642f210bc00507de35b40fd8119006a4232105c41303d6418c44393cb0fdd06461f8830b1ae200b20c2c7af10f6124c9b3416d8d064efa0adc3a727d902761dd9222805b1eec4458d7327ea1b6c0b788b0801b1d84927400b84163c82003c50121d10016002809d000e290c005821f13b60be44c54007801600141e88007146a0bf49f489ce800f002c003815b042e002c484800c800f001c005800d0de23c841f783d1084e00b40c890ff0b064e62016c005005a001c4628185274a04d4167400d84760f44006800707de001401681e9088a110c40a87f307621ebc420887b21d205b45098401004a25da11dc00700160f442e5802d03d21114221881520e208ea191c3e126b1085e17e93e9115d082e26e8362801b082c3fc400b800e07a4222844325b6002c0038005128e0f840068943087a502a006c00b000a251c04e89630de6199417e8936800b00b40038445088607a440a833305e2001400589570666106c2e5906b08821d743ab90fc800b156c003833306d206cc01681e90bee003400284450bda110c2ae82170fe2220c87486c307561d74399872f00d20c8c1da8140866702741b4800b12c6362c04e8a75000e00b40f484450886085c40a87f1024e0ccc2b1888314ae3904874436986de0f441b4436f805a001c222844303d22052005c02d0c4e00b400381e9088a110c1e883ef0b2e1fc41b787b71106210c0fd90e90e82)) (q (ReplayFast.packedGroup 6 0x11a45ac856b21da1a5407c8ec880170bf40058199031e172c21380f909c23b0c233816f0402011402e836113a62104421882720ce206c2998c4a86c332d462693a704ff426c299420183462b5c56c83611035011610089d3108621343d88781008a415a100cc9d08d612e465a419984fe068c23d841f01f2172416084e111ae3b0c2728661106e0664a6c86a9047219fc26a929308ba080223dc0f90b92139434a94f7122509fe36a85b3085607c42e680f90b920b0427084ef11b6235c27293af0cc21c1405794f708fe1d8ca72850d1075068e0d185650ad632d2138c27115b2129c2b18ad484e315942b784a7195d05360b9814d024646e20d1cad70aba2b62005c2fd00162452022c1350646326a005c1a304e2109c39a85c500de07c407c84e11c1a148c3248ec314b211e423d800b1a861bfc3358751273e08e4022808d022234d41a0872704fe0c0c5ff408d8b8a03e427084790c420232022c0452201245698185c503e203e42728e0d0d2a53dc14186490cd6244e8768add194212e465c45238b96109c07c84e11d8638342a6437d894e347a046c0d301f2381c046418f884e1cd42d9818f0a45068e2138d530e3e1c0c0d1837c8ceb19d4041418d81f2044a0c3c0f90b924bfc4258187031a138411c84e508aa3f0a487d0ed266e1d2c0e294ec8927124ca3b47338886222a397c3a90b1a1b542ee925f0e661cbc1879406921b4e3433549098daa4f32450c6f31141241e64d83b7193120b620083e3071220b2482c5b30f051f263e49150808b011408642e995ea2c543718b10839f16dc068806704ea073a156c2ad05d1075e14683110471049604c81d7024909267a282491871240693584ef0c4123fe2d990dd10b6134a210c4210de60e8c47ec189287d043e7a68557021d23ee94988c5021d23e6937926a91c316dc47048f78b6e22da04dc09b012a00a247ac305188123ce4408ca905f630ba46ac8d522a1058e008816291df03ec0b882ea91db15fc475c0f904f115662e085970ab123a603e81e4800b00147f648e7a7720772188c311028e49ea471c63d047122f67b38ecb021913ce07d85c109e516e66b9888d0fca16e20cfc3a31179063e21380f90432063c0cf81990471238645b8eb689e73b242d584f302e10b0607c85c90581236e07c85c909ae0b06272828909c1040607b8d530b92359c272819f0332138411c8fc30202134c22e82c091af107c07c85c9043213940cf819909c208e414484d688c3118426945238b9207c407c82190b56148c8d5418f831e134a468c119027a00c2465c5c701f64f9a45bc5c101a207bc06b89c8839f35840e741ff83fe026445b48c7813e4912176c3cd061e0bb21fec3fd0859203e152880e918b03d401441ff9a96212c1e38187031a07fc043929291870c241c09484917b065c9c048b7909603e40c3818d010e043200cc01903c922be1549344901f1f4c40748ad8b1a23c2455c42128c1229604980288eb30a043ac48a38b8e228621090db22c647043ac402f813e00ba44ec14502aa00a244bc16f270d1ee63dc8e18836b09940da4881860a21e617e8c16854f0a9c94948758b024f92115c22904561fba365c4130d9521ce1f783ed15011fae34c8446872b1fac1ca487185fa21be17b8ac290d72b443718ad890d316fc91a486794fe0e3454247cd90ce0e1c3e64867955e0e3456f4863a8b252e2430c3ef1ad5215606e8df48e9b386434c874c90a70e0454348518702081a427c6b31f5121265448afb027e2b82422c84515560c14569484585fa211202fc3e900bd211617d8ab090770dfc3974835835627b2367c1190a1507b61828a9481c70c14557405d873a0c2c0f880e300ba0aa497b86cf03d91e862b2840d0dc63512314d0930a6518763d787b10f6e221c42188852586506c2ea453f9bb205e429f40f181ba0c4a075c7a1131a470438040b58612177a044c0f10c5203ac05a861d01120ef4064823d040249ea419c6c928e51d363df888f0e9920c61818ba881c707c402e839d01c646322efc4090bbd0d8e1f9925481c71cd41fb8e27054e108418581f12616091412180e304023c841be8362905f1db42cf482d8aca0072407c423101d20a683383e30e820074341837f29be2cca411c6831a650e661ce83988bbf0e2c2ef453f8dc614fa410c07d21bd207e1d091e29033327487b8bc490270fd4a86480f81ee4f3c6b3480d9a8e2c9a405c0950221201e2098dfa900b0e74989480399562fa43e8c40f1bf5039e07383d70fa1200627485d68f8f101422045d987c210143e385d3003a176497947f3a0ce14ca3f6d0af0a651fa61d690188fcf318c9d38b428fbf0c145cb47d587f60a94067863882bb0a94217414b82ba052c0834313883a07bc1fd82a5019e0c4c86147d1873a08fa3e3c3e10f8e228498d87af037e361a3e3d05707c222840e2931a8f870c0c5a047c1860a2cb23d3c6950f4b03ec99a47a38d2a227a3cfc17508161da23cec56900c11e6e6a782788f3305bc8c94091871602423cbc56f19651e5654c856f17811e461f783e916391e3e23c87868cd719ac2b7856b19591e262fa8b090ad22c3a3c3c5c125e11b2e2088a988bb306dc2ec46bf8afe09e223ec3fb08f915d636586be80e71bd403943298aea0ca201ec3a30079081e205820686570e3c1954289a2f6) (ReplayFast.packedGroup 6 0x24cc00381b3030a2f142ae94e91aca0a4c34686870dba1b8437182ff09ea0e520c2c3e30b06077c1118b1b177a07a43558713030a4a9c466834d056501ee118807b1075017602e8b5a80f721ac20288e704020ec403d855d296e1c02100c86b0b06077c378820091cf0c0c62542b38fde0acc1588d2a84030c0c10088b50ad24154624816f1bed23461d486f127361cc431284d709a24f24a7a486b90d621fe1188ca490d7236c2ad855d0ad2329c651939f075d20ee4188bbe9033544c3ecc4051082210c83187b10fb1117622e8028875f027c1d744ff89fe4caa3ecd0550426415c46894c68f372d7c9c58b5280f71574979818300f51d562c181de8da714cc367c4e924b5006604f83a50d9638342c0815501de0062365c58111e10b7e1fb84050ba61dac3aa884284e3018c3679076818f024c06342018ba6210c83385330f62236c59f898f07c64ff43ba81fb00c6029410b417b874a0fc4108821302de03740ee88e7012602641e682de81af418c9f99055042653943ec817b01ad07e604f80d30221001e0fc8007159e002c5dd8201192215944039069192a4ba46444201800e2b3c0fc800b17760bc464a841306f615bc2b58c8d205e323a0fcc0071916068e1828c0c811b22dc9414007801602340fc8a9907a22b7436592b315060fbc30e8d6d0402001c13881a2800f049c2f0890920ce001c56b4201a5662b742e9837b1a8a1e6c43541f987a21b4c95981f90aca15ac1008cb504e22d6a100c56b0ade0e9c95983f11076080447584430f7600b487b8906840315ac2b783a707e22064483830b005a419c6b8820090772d7c65c84a7196520662b7817521ee4ca43dd8695121a1b542d9878327ae2d5a0fcc3a70ba607e43cdc84310820e9c1f8841506160e649118b5e83f3174c421906907e207e42218b528da70f445e483f125662c6c3518bc30b661b4c4e985d3178a0ca43ca46d38d462f0c420884320c60e643c188190f422ef20fcd0690ba61b4c622887f1085035e01a8030811b211400580d7011a1e6c41d81f90bb210145af83e3039d07e646d83f703f11e6e5df8b1b17921db41f0890f0d660cca046c00b01ae235c04683f70f3620ee2b2856f0ad620ec2ec8b5b11d72d5c1db8b589077329c65183b719491e6e0fc85d90da61c040b7877483f32d5441d83992229023604681f916aa236c2b7879b04e1236e3bd88a091af2efc1828b988faf1ae49b3479b876e328a046c08d03f317640c740d78016035c6df81f90fae156c33581a30ad6329420288b50f351f5e2e9884320ce1f5c469d47711731a0c03347d79956104c403837b194d167629986ad0d7246dc62841f9977e2f245e183e30eda15ac0e7c1f929d1035e90983f903de002c39a8eb71b7e05240e7859d0cd6035c0d1459d8ba62104421906320ce20ec38087d7131a05bc03e90550b3a22862998c46907741a464b8837860a303a0e7c3f91d6e052439a921303de2efc41b8bbd0e021f5c4c686f300fa16740e748378b6e20b445b8bc480f701ec64b46d3963641a45a9437b89820dec97a45238d0649aa213c4e917810aee1818abc811b2b4c65282bb0119063e1818b3e811b2b4c6238ca511722d5203dc3031889002e0c3800b011a01ec6a38c8a80f7351c03781f115a62d5403d86a3194a16cc0c78c4701a6236a0c7cad30d4632941f7868b29d212cc138407b80de2d542138c4700f6063c652407b95a6186c03d8ca6884f2b4c29988830efe063c45c8ca4811b450c6a38187011a002c66886af1116419c2088ae10a66314c8528b630d46148c665410f90be3b2c14c408da286043a03dc42700f64e7c04686d30501063e39a81f10c92063a25ccc6f0972342a40dcb4516f62df429990af2a251d962b2856f21f6341237fcc5f117233a235fc8d30e9d144e41c9367015e144a34fc39d1141043e0c3810e8b9f158c2e7450d8aba158c681410f801614346a3810f00de2a22087c06f17021abc445888f20ce1fdc2998b4501a61a7c5be85650b9e13a45bc80f90b920b0487d8641021e138234fc06f0d3e173c2b5856f16f60edc5bc469f89d223b45bc467f8aba2a32314d0a51599082631486ae81fb16dc1b380fd0411172e2d984a70f0634122e2d0670f620fbc41c8d6d0e8202bc093868319851436005850d0ae610446a383ef020a1a543a5888b20ce1d0434185c901f2138433081f10bfe425456180d31202043a2b9cd4716011436005850d0822351c2b985cd020a1a54876855b127223aca8045738822148e2d9810511b61a5405783ef27b114360f88d4701f21724160810509c217fc33086a90cfe14344808f4d0d3e343c232861b0d7e344a286c1050a1a14cc34588831a561dfc0578d6f11fe343a286cd4718e512e6299909b117112ce324849385060ca6194857288ff15942ae8b0e88d715942b184a71611002e8a1818705fa002c64a8acf08d62d44852847b8606310a235c40707c2243c34a810488d32da42ae8b66883f0be460043618f62419c2494199a626210a02ec713004a3052005c1870015011611883f70e5d002e03782fd00162a0c0228b5b0aca066441685d316a6210c02e9067040314cc59f419980de01145ad856516be101c3b28292808b01bc259939f16a60e2402284270606245c59f86c30119011603784b316a610042e281f116be))) (q (q (ReplayFast.packedGroup 6 0x1b0c34188af09ae02cc2cd873122fe17e21a5c0790a66341404f8350868f173457e89390ade10f2129c40f0b9a36fc75f8afd12721cf497990691a2605bc3808cea845b0bf45f240d9800e0bf406c4161896605843b18dcc82b314cc58c40d98016001c12985cd01b206540ac8f470eaa160c3b1822d068e0d2c68786fd1a050d2e2b48d0906aa2de21a3c73d208613a468441958daa0edc27685770b661484141844d03e9056606c840f0b9a1d8c0ac8f9909d20654a808e0d01ba084c3dd87bf0f62223c35786bc832b1cf47d2857f1a1105669cf83f91d6e019c1ad81590c42169c14186f51bbd0366207939f0e6a1bc41ad8161068e3d1c1d48583095e0a141d780d9032a2dec674834b18d906562b48b7919ce0d2c63540d9a73e160c1d48f4702c20fdc06c86a10d360a043a88621048a48740ca88d081b3034c1538ec925de3854014847901b10d2e1f7840f03d60a74299887b06a2418c3f78fe504220d2c1ab83591ff10ebe37887350b824e7c97992f502de03742fb86250aa63b240ef8a590ea216a414082390e6227243174347868e058637887350b824e7c36a84ed0aee00ec32481610d3a117c6978082868f1cd41ad85c1273e0d1c06983af16f628c40f0950108de11c426f43af881e1cd41ad83af0d4621121d7ca890ad64bcc834816f0e022dba1a3c5c1068e2dec51883af18d90d1e2e083470d46230456183af83c21a2ca808d2b08de11c405784de868f2a241a38b4486b70fe447043558d564b1a1a8c87b1106418c3bf8211112e35b21a3c7ed0e9d0a3e34583ed0fd50a162c183ae84a701bc590825317d21abc3e2888b0d5613a42e58be284a717049cf869f173e49fc5eb8253050a160c7ab84e9075e2f82142ca9f1ec236741c584b31eaa2f8c394856b1eb1078620792f325ea174c03180df1086419c0f0422d88e2027c70684c301ea03bc22e41e1a12a085a0efc5c1259905662db88b700ce1cd4a2186d6818f0bf417b8bae800f002c0128bbb000e031c0ac8c8b07e6077c1cf8c8924ca4e2c3ae8c9483bf001c012815919160eac06383f300162eec64882f1073e325464481df09d232340d1c0d30185056601281a2818f00940038c43018e322c1d580790a66323444192b3005e1dfc4da8b50818f009423d407b850a1c9c147405d8ad21b4a012c0070016009402e807b07e20ea406381590826357c10d834708861eec42193f527e2174c0b780dd0ab607840f281130402024c05f822c868f1e6c5a98b5b03be13a400c8b5683bf1754a8b88dd10820d541ad878721763d520acc07b07e20ea46af8b1b0886210c2ea80d309d2030c5e040c780f60fc41d48bc91d7e2d7c10d80d31942110c20587bb04260374089407b875201ec063834702b208c40ef8c4a868f0ea4063815908260fbc1a3861d107235b4057812702f600bc8318c49108217921a3c3a9018e077c0ac420191e2027c093879903c9077e20983ef0d16425430e8d2b10f635b40579063024e05ea0accc5100f2425465988830b2629c447840c7818e08c475f8b58818f3afc59f8b5f00f21a2c1f6853316ae53a443d87670aba2d6a03dc3a9175201e42998bc111063afc2c988f10efe26d458d405d87a20096003800b00f60174063876d02b200946af81df07c60fdc2e68763069a08043978cb905bf0ccc111c6b30d72111a100c2230b42326a012c00b000e01ec02e80c70eda05646af81df07520d1c012879b05be2d6a012c3f70886222c3dd87fb20aa52e4012820085bf357c2d08b5883bf077c6af83f7106e0d3416f86ab0732157442185d504460acc65e434d860a2cba0efcd5f03be0fdc1d486ab0e2652e401284430f764154100c3550e9230620efc3e316be18cc96288a882b30174005800700f6031c3b683e307ee24cc5e481df1786056436a85dd06de497c1e6830f177a527c6f3891711ca4cdc34186790c461fe434a8681110e020c95386430dbe12fa0efc3e30752357c58d81df0e2615744728bc50446527a063c3f7177e031c65286d524be1684a6e40c787ee357c5aa80c7192e0e6442195130446329a063ccab1abe2d54157834729ba1aac9618695138605fc2b4938d19450176005800700f6235c1a68201106e001c005807b11ae0d3402e8351080a0ea445a9055042638640b780dd196a05cc0ac858d0daa058406381e286a3001c005807b11ae0d3402e88b520aa05bc723830518250176100805d106d0806380816f116a415202ecd5f080a080402e855d2959080637883510ad24e7c6af8405116a4154109816f01ba0804389802503f23042100cb5701a608021a8c583068e1014979829302de0d541a8939b2176400a1cac8b51c310d3646b8d5f16aa270c157834d194a056469686d50b423f3434f8ca71946325c2b1817e869b357c5aa89c307ee0abc1a68ca70aba544c0bf88430732325a1a6cd5f16aa270c15783a90b064e7c25786f1192e05fc2b48ca3246e0a049c642018b0618949cd84d708ea18820bfc40b0ba64bcc97a884302fe1ec410b80a51071077e1fb8185888a174a03dc00704620614003800b00f6080447381df0762544c42190670b3a51da0efc8e70b06077c0c786ab0606314419982b38d664b0a100ccab10fe236c450855d20ce178465341858016001c03d8bbf17522f243b6818504622f0a0c2c3e30016) (ReplayFast.packedGroup 6 0x2d3c1f18405088222d482a8757168517be299887b20c643dc1818b6f1c762e022a9c317005a17642a992e318e5154e3518225062e00b4299887b1106418c3bf87f71ada174c09381b912124b8c2f743b182c217dc1d885cb087b1f045a243b18e8a0c5c01685d9045a1a8c09389090aa631b420e830b073a53542994161862e00b41d882250bee058459082ab86062c620b0c2250bee173435182ab1106058423d42ab8e8a089418b802d0efe1fdc6b6843d05550ec697183b08bf329f454b8aa510e61a2c03c94e9154215742538aa28bef0c5c0ad802c8bbf2a5c03c8551154108b61f7822c8b97032429942918a6601e444187f70e9e274c5f98291164d16a627485d4876308941d8444388862bf22d3c55115151686580847902e200ec3c3938d108254042e9459d8b9a24e48348ceb100e33ba273c4e719d233bc3a7878f1081139e0ba90f720c621043a78d0f09ce4ca22c4cbd717d22f8c206856b21da139e34a84790b82041c273457f971e4e2c5b845538aa61d3c2bc85d906062d222bccce91a1e05d499490690d2a4e34a8045539082210c83187b121ee154c18187e68aa71bfc5b743df832a2f92155c74f17c62ecc5928bf70ba60f7c28587a706a903b6202840b15d9015e02b8028815b0aac07680c10159026e04d8115022e03cc11c42ed81e60bb22a8c0fb1c1914862c493d48a17101c48744f5a492210a25fc77b0e7512be152847c874b173449c855d0aca0df21a2c3eb20ed0cde07b842303e20a941fb88d901a643544a2423d854a0fdc99c4225862e087c01640a38c0217f4382402d8016001c0a683a501460f441d3852d044a105418592b3047a13ec1a284f5066e103c37b86ed095e174c2b183f108c200b41cc82f715161bec540446188d62a4a11ec23d07e21184016873d073219fa230c8df152611fc0f0423d955229f433d8aa2844b12fc11284f508c208f42b184a716124e2c57744f59552137e53e87c509d2129c55044bf9b7e089611295130aba210423088870d5e2aa2257c8411086418c91187b10422084c46f8a93030205f42854225844a2a8a230c40f0ba64bcc4208183110e1abc57b43078b6603d4077823908c200a200fc01f1cf1028e0a680070fa20e940058007029a0c1c974830b074e0fc429689d31082210c6b88887095e028c3578b2a81470c2c1d392f7082a0fc40f792832616028c19b44af93a6210c83384ab0a662ee2255c55113a50c1e1d2800b000e05341d383d113a6210c83388410fc215941f884ab0e7a2f7c0bc8533177221645958d71060e177c5d344ab8aca1cf45fb861b093f4acc595447b8a662eca226cff304e1110e576938b16010e960a6800700160e9422182fd0a5a173454f88c1089a2a240f085631272129c57c444d953e103c29685cd1b7e24e4979873d02de060c580870115d9110e17e8565214a1f444e98b211086211c30d83ef0f62419c40e8be303f61d04057868327de2e7c226845917c213a4042866f09550e960a680070016031c3e8887086fb0c0c563423d95261d34543422595e24e2c587419597ae1e845f44185883634da0a6c0070016036400c814d032a06146af83a5211e106c1e283f101a6030c7698683044a35c41a7888b09d24b1c68f422597261bf45c2418587e24acc06983d1044a0e9c0c2823d0e661aba11ecb130a7615bc1be4225951e2e4c39e835b0ade43ec5c241958016001c06c8019029a065495983a5081e0bdc4d58b4b03c2156c1008c7709d21f147cc875d19090656005800701b200640a6819505ee26ac56486a303c231f42b784a718ed07763f685d2832b4acc0bdc2f71695053695982f7176a0fc459383a70886222c35783d117f5032683385e0817b045408980930471006606c8195029a001c17885a11e8e11d400c83a5017a103c0bd80c903ba1a642f093290f6205bc4da857883bb0bec61e417b82a21f142f084e920ce14cc5a34151969e01e45c440c99e8e4bd42e980dd1082210c0ef90630f6208e44da817a817b3d1c0a892c1017a032411e8597012607720cac14d01b2001c95983f105e20654112847b0f121a642f087c5258e4ca424f84e916061aac545449f8ad615bc5c1839902ea33c223dc40f05e20e9c95983f11c1a037410987bb0f7e419c447853300b6247c22194c2844b0bc40ca92b3081e526c97980dd02de3b2434a849f044a2a4c46f81e0844b41a41128b770d4633f2116c61d20ed053606c8007001608b40a6445f89d22cac3278b24845b160c1788f470b42006422f822d08eb034c08b82a708df0264452422d8d5e1cf444587f30459117e5fb8bf10ad211762748f8e888b0f148be42b7856e07920a6c0d9000e002c0a6443d824e24220a6c2f125660e9c1d8873d0d5e222c8338533032a0fc40a6844314fa15ac59243b195522cac351819517ed07d62e187350b6607d415e84b30c7a113407a823922190ebe1f792f525e6174c858827086b72e2c2b58a8e86b30fbc32c43578b6e019c068928e86ab184c2b4856f154508b65d985691761053654b856b1765036606c8007001608b417e814c84a70c0c5a5414d881e28e41298b7d03c2156c1a383a9069631bc06982a706aa342c9a4896f0daa053488b90d686ab103c51c81e10ab60d1c1d4834b18de034c1f786ab0ad21abc6828d130c82027c1a8873f0e82)) (q (ReplayFast.packedGroup 6 0x1fb4a8985e517a216045e643b7830e0aaa1a5c40507ba00741c6834a873300943e14395804a2eac17f8b9a86a34b1c076434b86062cb2014c3a328e2107447e802886630c241c0914086170ccc35988c885bf257ca8942c38806101c5af42b3970237645b742539bb2416c2f542318bd6327417a8c6483db14cc5a241958aba28520c7c2fd031d06462b7856315f903ce07d810c813b0c1c272406d83e613c428e4025804a0c5c079809c804b01b418b80f3001600941e89439175d0096036831701e6002c5dc806d062e03cc0a6800b004a038c1188bb301d7157439e406d81c63afc18b80f300da027617b802480db0c5c0798025081e038c0a6852d058601b4380816f25e603ac17e809c81d71d74075406d85860c5c0798025081e038c1d4814d0a5a064403685630aba094c1f182310ab606cc2e682b318ea2d244d281ed0329094e18b80f3029a01b4161819101c614b404ec23104a501b61618191062e03cc012840f01c60ea42e9809d00da0be4605409d908621041858b4518e602741cc419186160c5c07183a901e6053429683f10bba0b7c2e99513056606445a442df882a0fc418588411086488c1cc8b4e85870b0c18b80f3004a053407182df066208c42ae852d04a60e546314331881e4bcc0c182fd18bd0b7e8b680e285870c5c079814d004a038c118840f0a5a0b0c16f8330834f069c67442c38a5a0b0c15943318e7a31a2176c87b1106418c3bf821104e3418c0f58213045609c2079c0e3046203ca0d3c40b2716060c0d38d0e85bf4e2c0c182b325e503ce0798ebf01c50b0e2ae938b18c50ace640855d1909094e636855d18dd08a6a6b8c72844f2e4c43a8b8881af101406b8229041503ce10f80f3044e2ecc10f80e3257e2ebc58c88cb1772101c19986ab07b1089e07980e3044e4afc21e4227919603cc168831701c606cc1f78253044a089c16f8c80844f156c20286ab0e2615a411394b910860dfc13385d483db1b6c0f642678d721acc9b3874b06a2027c63d425387de232c07982d101c64afc639899d18da1874116835903f604f409780ec844f0fbc3d8906726ea41da112c40507de07ac2e993fd25e6210c3d88db30fb209c20b0c68b29d103ce0ee8161043e038c07992bf06062f8a079c21f02c2156c071855d0ad24afc11280f306062f82112c30317c903ce071809f273e1e9423880f326850586071822502c24afc181881b0b962e02112c161256e0c0c971881a83db027c72c8351255106568b0924d089a35ca0b0c19511960c5c07183eb036607b484a830310f6220c6878a3120c61dfc0b041ed81c60ea42ad855d0ad203ec84a830320ce073c1a584131a25073e2e085e109c211c46844195a57e038a0b0d3f504e24fc2079c4c70c6205c2076d3f500624fc2071c161062e00b40738161062e00b494d85cd0bee1d8c0b08317005a0fdc15280d3015a0b2c31c868f01c621642db9283056611f43028227009a03cc2ca939f02be099c31040e382c20c5c01683f7054a034c16586830bee0084112819501da038c2218317005a058415283f701a618e41658021273e168431040e381c6073c1c38de6839f29fc55d83e1258a51da0cac1ed153d00860b08317005a00840a4c735084a41e41fb80d302920f4c281414987ee0a9406980ad047a0b2c31c82ed005100860b08317005a056c2e68763263e008418b802d02c20fdc15280d305961a0c0a485d9039e36fc0ca856f21f64a5a0e7c14902c20c5c01683f7054a034c165868f0d060b1431c80ad004217340ad8763039e16dc941847d05660b0c21b41cf8bb206542b58305166d06561f194e88293058418b802d07ee0a9406982c5004217340ad8763029236fc36a83b70ab61d9487d8909066201320a4c161062e00b41fb82a501a60b2c347823d0042056c2ce939f0cea0654941814909cd06562ce83b70ad615e2010c317005a056c11280210aca0654295882d07c6073c5ef4021862e00b40b0815b07ee0a9411280d305961a0c01084fb1b7e094c2958305294e2e72129c253164213a41a7402182c20c5c01683f7054a034c165868f0c7202b42e6815b0ec600841ef85b7250611f430282b3086f089c026859501e64e7c0af867504cf1cb4133854087bf08941828b170d462e8a010c161062e00b41fb82a501a60b2c3478683047a056c11283df17c64e7c2b586a3097e19d459086c30b1211f401043b7a0d2174c21b8b6e87632a942b18aa0874b11fc29d42b3815a3aec068822701e6202a148c0ad0135094e5f18be1076e2f920b0c06f0bee08940b082530bf221cc1488317005a0b441598ac91586229c20288b51032386482a8213075e0df4560816f04e2158c380861d068f129c63d42b38d160c0c03c94e915fa2be425383a484a705842fb8225062e00b42ef825305232a241818a8084a70c5c016825305224b8c56642918606232c5804253845a049c48485cb15862b1c19986ab056505862fb8317005a05841488253068e17bc5a28b4b116a538a1a3c5d90d460d1c6378c6d0aca274c36a906910860ec462f43478a66220c3fb89d3068e174a129c8070882094c5be4441900e176411684b918de049c36a80791bf23412148c2250bee05841488bb5175e2c644e9861b105a210c5d98bad0daa0ec61ce85c482c317dc18b802d02c20ec42a985ef168a) (q (ReplayFast.packedGroup 6 0x1a5414d827981f648e202ecb6700ba2d92114c16b0096030a104c85d1645081609f819483630eac0178593013e4ab40f2811d036107b620992f50a6e493204bc3e5046e025a0f1c2df18e9069e2e1858308e251d41424193a84221ea064c0c9105503068318d4f1c190296203801c812f0e0ca29400f80c6003a045cbc31056001a031c86d077e240c0a1820501a2356494988fb012e0d5a007c0c1030e003c03180a5032616cc06e80fb01160c1c14180c700da0314114818f0cae09e2060c187001e018c05280c1032700941ef819318a65124636419381ba03ec0c9944905ee32920c9cccb000e0d64908418f8826103c65540ef800e503c652408b81de03d4183808b08b2162c27890c0814b018c5a2800f01f6069a031c063001e029406e840504261eec83187f901f60d8428f8025083d035ea248bc2818f062418840a990562dc2031c00f01f6063a014c88b0f76210c0c985d2801f078c007802901522d140f685c703ea1394637856300c631aa054c1e3018e035c007802904120fac05485c709ca23fc057827f03f502a62ad80a900f209e6651828f1a1108260f180c7001e00a410485c703ea13945be856300c62de2104cb5504122e020f1c0c701ae003c0f181dd0ba6210c3d88025133a314c62385172a0a103c01a92f525e6001606f80048233174c39e811883c7031c0078b45034f0bdc5aa4063813e11642c58062818f078c0d3800f0052031c46581ed8b9a1d8c23184a718de158c63540c783c6069c06b800f0052232c2ad82d1004a17343b1846304f2158c14481ed013e116406341ed87d60a0c0f68d09045a14cc30e883903af00d409681d710f509e625382788513129c12d42799a26341408c85a884b7158c684938b19cd07b66648563057a333208cc84120c64fd442187b107d60d14a7880b10231078e01481a70ba6210c83387b1004a16cc3888839015e49b426b41198232075e83181eb01db104c11580ec834f035c0078029004a2d8c5a288cb07ca2e04299868b00f2172c223887b16f22df434a888721f60acc0d384e281af003c0148187164203065d7825b09d2129c5f040a9813e116487d8e1b0986030414486e703c5003e05480a5001e00a40c7830303ae035c0f684a703ea31da0f6c4e905fa1754326800681af075c2ad85630b8e139406b809f08b2018a0ebc55b03ae07b413c826785fa31320f6c1d705060bf415e8c4c83af156c2b180d7013e116426190fb08e6030411c84f103c5035e17e8c4881530b44052800f00521734054830311961d8c23180d7190a129c19984e918ed035e2ad8303004a158c0eb8347094e035c2028c61288a0ccc1d1826683af129c62a40c783ae43ea054c3030f8102960c380c7076e0c0c052818711960c2c5dc40a5830e0e52007c029015207b427d800e80c7386c9a584c8801f06cc9fe87750ba6018c42187b10606003c1a59057298e0bf409d812d014a263c27f41ed8152061c06341418e6a0312054c1410151078e9f084730115075e26181a788e6075a0a0c5d3108621343c08443097d003e03180250f86264c82b94c7006a04640a080a5001d02a601480a9030e0c0c35988cb299e2ee2054c5d7109a1e0442187b10b66061c01288cb072a0aac1ee9057298e02bc269824f1e8a0c7c472802b86062ee2014c0290732061c01580a916f631b4a4a8c6d03c6342c0128ccb0a2e02bc0d341e39c1a01e468141a78ac6115468140a9805615a42ae8057004a02a43db8885034e383484a8c6a834f14cc63740a98cb6503c7068ccc80af2de47068b7c80570094220802b14622dec0f08ca48057174c42190670f6200940f6940f212a314a014c39907b2061c01280ad005200ac5f18ccb16f6232c68784130152340c04f8e0d1a16069c1d1947d00ae1ebc0e7d063110e064e2d193f480af145ca8280af024e078c0c9818900ad02a62b184e91a16224c877402b80520e640c380250ad2157401580a91196073c70694491999073e32d8d050f62073a054cbe10aa22f92015c55d0ad22de42a88b7c80530b441cc8187004a00a422085d31082210c83187b10152332c5188c6d0a2e5414058812d005502a61cc8025030e11042e988430f622104831802905a2503c62989e1068a53c4097813d005703b44658672805302b41cc818712162dec59081eb0ba62104831888711962e0420984c127e24fd46b9837b0d2e018c36d8b7d09d60acc0be8815005202a43bc802b0a0d035e1f085eb01ae1fe2136c38104d90e6623e83d9073212e41819449060a301a25cc4b9004a0c0c62b855d0ad231647068c54897f009423f44b987c210143b592f30ba60dfc0b788430f62476483b447f86060c14600439988fa0e641818b490aba15a45a58e0d168d0e661a5839888fb061c18187de818f031c418441f883e001a221c51f06950f661ec855b0ba6210c3d89067088611f4a07853318d911f62ad85d31086419c012844d8a66314a221c55b07b207b62e9884320ce07b2220cb2107bf2f2ca248be287b3156c1ec83df080a0d2c3b5866d0ba50f7e1ec81870ab60f7c2e988430f62503c21bcbb305fe2e8a1efc187164a0f7ca8985e5164e160459143df830e210c833815887b3156c1ec8405004a0e649fe85d325e6210c03187b120ae531c08c8035014a0c0c4c984fe87b3061c0128bcf1756) (ReplayFast.packedGroup 6 0x2c7484783d101a60f1406185dd08be2c8a022c00f0a22006600790a5001e011400c805707d2046c5be8141034e2dec06c8b788237034c16f811b16f6174c411926a80af006402281871642003c5c0841307d2034c0978b550d5e1cf43e2888f023613a43df865300ad04be07d8111013e2de427482db21dd00660228187164200645b1800f01a60524003804d081e171c08d92f525e603740b7818309c22dbc1cd90e30619046e2b1855d16f243ec5bd4019808a17343b18018819710140f583dd294a17541698843109a1dbc833878126a60c6498d40458196046c02282fd06990116022812f05fa05ac5af412f87ba003c09780fb03f213a41118b88825f529406e88ce8237046c0c382fd1635046e007880f0235032e097800f019605840a6816b87c6088c16b40cb825e032c0b0c2fd000d04f606991d68197003c2e680e725361d8c09e800f01ce4a6c0b080fb007e032c274816b07c6088a0b5c2270b2e2e4a09ec00f253604f48db869501f64b220b0c00f07ee1014296872f0afe22d4a89855d1c32210c1828828829b4a6c5b6413d860a2cf2097c00f007a046e1828b1681b313a43ce4045a536003a00cc00f214a2e0406991d716aa2d8c06c801901d601145bd41198c0206d2036c5b300d9041e202818e8197032c11e40198a5a006207ec3f501f902fe07a81de81770fcc1cf40b9800e324a01dc2af007500860d98020805b0c5c016404d862e053201fc0bf054d005e8d98016800702ec00180b8807b203c005401389260312007c119001e041c009803b0b1a0eac026803f05060314012803d09d2046c2ea8f650cda316201ec3ef004a31ec62a89a30c3a08b401e81fb006a04b444587bb06a1046e2b1845c8233061c01d80251756003c0838013075616342538283176200f442181d9018a2ed201ec5b30f62419c430803d0f09041e009858d001e363c01d804d05062d1c06284e91696158c7c7404d8756013205ec5330696046201fc41b0eba00fa01dc00f0756004c01d804d8b16027c45681e5028e116487d84c300fe08e201ec24f0a2500ee00780130076106c1d5858d0eba0134368811a807702f4012803b07d60c0403c8c1f03ae30da01dc00f017a004c6c78025020e0f940978301167a0c4414785630d162cbc59c8447082e143c01e8695077e00ec8b5412f971214cc0b085cb10f6073c5c2410786022cc205ec00f0026061c01283ab0b1a017405e809f045e22b40f28147020e0acc9c4882122a9041e0838114817b0c0403c8ba080c30c1c05e402f90f64d9a009c00f2566004c0c3802f17662d240128c5707d2003c030855b025e32041788c7d041e158c0f1412f80c2156c00783ab005e004c0c38bb3004a315c1f484130c3a08b4100883918ea02bc2748249063e3d92030c00f0756004c0c3802f176626940f085d302fe312c4208c6324ca50843ae8c80805f077400981b1025e5124007813d05e2004c0d8812f0756061c0128347169601840ca84e9024e00bc5a3413d801e004c0d8812f075651245a7882b10f6221c35792c302d62cfa04dc09b102104be0128b41004a264c007803107723172018c6ab06b20fbc11686af0c3a4fc49fa812f027a00c441c418b87ce062a0d8c1b103bb4acc00741b18026003c0c3802517562c6409f83e703d220ac0ca887b176a221c0cb82f1175a2ee4184840d0d5e1fbc3a582851751062e09f819e80bb489c76581e68097027c15b88f08027003c959804b002606c402e83e5001e0eac178818b03ba00bc093827f068907761f280791a36075e3458533045a0a3c0eb8d2a83172e3c147868b16b2111c0b5c8110d2a026e1df82788097077400981b100ba003c01283ab05e2065c04d802f118e049c0b7818b02d6012ca2481fd0a6621ec831822883fb2ddc1908b3c813715a42e58864802706c402e83e5001e061c0fe81e9002611ec43d888705e2065c5fb8bdb0d5e0c242068bc30fde0a143a54013830e003c0d8805d03ba15a4104809f075600bc0128289031605ac009809b061507f60c381b100ba07740078b250ad20eac0cb8b230d962c7c09392b107062c5a0d8c1fd00ba0f940ee800f030e00940d894490ab6083c1ab80791a2d0d5e2b1853310f6418c0e78e1910ca4ba467841b18ab60eac1a38b8b0ac614cc5c1887b013e06c4017906303ca05bc0c4816b009608a49748b8e868f0eac2ad85690aba20ac5c2887b013e06c4017906303ca05bc0c4816b00964ba45c98229a9a6037422a420f813e0eac0d8802f03ca049c0b7818902d6012c83b87af20c61fd410741fd801e0ee40c3805d03ba14cc441877f10f6221c345800f0756156c01281fd17e62fdc2b186af1bb208245e18bdb013e00bc20b881103ca4ab402c83c3031219a406141fd845215a40fe8209015e030a114cb270aba2c9202ec1dd001e061c0128229068e0bc402e82f1075614cc03c888320ce1dfc1a28127005e1784432405d87da2db402e868b051e111c3d38006868f00940c3800f03ba08a423483ab07720d1c66d8cdf0a660d2e0e7887a868f156c2b4855d19aa338c209820084532f3c1d585690aba2f345e8802f118e062c114419f89ea174a0cbc5830756067c0cb86f90e2e34fc20a8571013e026447e934d0a350c463698b3486170c04159c2f717310aae5b68a0103c10a261d59380850b))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc00481d881af232c002800f151a2a0c05980d6811b5124551406d801e00940028a8928922bec0028025119602cc4378ad2801f450c068806d001e02340ef811e83c710140a9826083bf0d243f180db086d003e8a180d100da003c08fc5b701a2001404681ef062e232c2e38067023e134c341928310b651dc0ee88ab110a1bc43c08230801f034403682df0b6e00140468aa30f6a003a0ecc3dd154609b457840db87ba0e3c2b289d32506036c1498843024e0ecc3ee9067064e1d0411a945e801f003c3f1837c811b076421f81d90de2170c0028317011a07762db80d103de019c08f84d31d6e216ca57408d83b216dc39a808c83b303440ec806d8b8e02cc03641d9804a00142e68939062e174c42190670b6e03440f78067023e1a0ca758eb683af432400741cfa14a003a08fc4d3023e14720dac00f152d06c645c826082970d7c0a58312834f2dec5be95071641009695b8025036600b495981a70016001c0d88b1d0fa20bc45b441b185e206c45e889f303c21a8c2b78cdb094e33520d8c7d10c36274c5e788430f62419c41c93670a6602bc3418bab09b242a20d3c0252566069c0d88d4705e21d7459385c725d617c42a58b728363009495981b3005a04cc3ae82f103624ddc3e788d51dd106c6178875d004a376c3db88850f5e418ca24813307d2069c84a92eb0362067c87b856f19f2129c67941b197e602cc5da41a79a8e00944e9802525660d0c3ae85651086419c29981a716362cfc834947f16a5069e421906710821f843ae83430fa20564a3f8b17163e05e405a402586c600920ccc451151d00966a3875d0b8e17c436d92eb05e2069c959800f004a06645428abf153622cc57383ef081e0784299855d05d9069e0078a9915a22b6455e87b90a650666007802503322a5c3c88a9d14fa0a7418484090a6607a443e4199801e0bdc5648a8115823864a34948c832b1ec428b418f87ce0c5c11a94052a3205fea019504829f21243a9809d826604e45bd406d91fe01b404e401d8286002c1ee838f06861594161801c829b0e3c2018292828701ac0028143001605340a78d4715c1053e00281430016053454288cb020a2bac34a84070666189c3a5414d866e00920a1d143007701ac0f880051a8e03e42e4810509c2198416f803b15122bec4808ac311fe1a2c698403b85be04142e480f909c2198434a852d000a050c6b394d9007623242538b0e8077359c0b78d47151a00ec0a4c5b30201050e16f8005009a100c00c88c901762c3c23085d2828315942e9884d0f0220bc401413d868604f42b285d3109a1e041a188070c3e2c8209ecb810fc62caa075c005150203ac56340ef800a2a6420180ee82370bfc55d40ef85be14b40028a7d154602ec2e984a7076103ae00280bb03b2129c56240d7800a0bd4540404d95ba2324541403b95122a4c1988a8680330bf45414005801e006400283f3075610cc1e283c707fe034c16282cb00760134a14811301ba4814109404d801e012e06981168077003c00283f3075610cc1e380d305961a0c0d183b90a1e49dc00c803b17e22f04a8e86ae807713a400c800f000a0fcc1d58433078e034c16586830a1e4d9c44187f7058a11d400a92710b9e013201ac5b307e60eac21983c501b20f1c06982c508ea00540a7402f8756164c24c804b01850016007813d01d6035c00c800f007600bc01a80050baa03bc20780d302361eec83387d68237027c08d40ef800e51246524035805e03ac06b8019007600142ea85d30a1a0134274864b1a0500161f781e91082210c83187b101de35b441c840f006a08ac1088005042500be00780d301d6006406b90fb05060314059926b0d0600bc6848d13195629042b181e0805f163401781410baa174c12d84e91a0900be01783a300a9050620988411086418c44382132586037434a94510dce218202ac41320c6221c02a8213258620fc42a40eb801e04f400780d7080a034c075809f116a046e3fa821281d7046c06b801903660bf400380eb289217542748cac8237003c06980d7016643ec08d84e902d60bf4659411b803206cc17e811a825f001ca248cb882371754075c8430f62415c420906320aa419c20283e1017643a4075850104e103ae20280bb044902ce2e380d30b6649ac0368d610d1e0c1c05984e50d420a0448083cf2271035e007813d001e07fc00c80d701d62f8c00783df009a0ea40cc951281d7006400781ff01ae0fbc06983d321f649ac2598be10d062f943a085630d9d035e00780eb003207fc17e80d7000d03ae00780d303fe43ec935868328ee220c3fb85d505fa109a06cc3f70bb903561828ba281770f9c4218e351099015e17e8bca807b1aec7d640198032003c1f9803d0c32033c10180d5021a050c022c03f118900f60078019007a0c5c1d583f324ee0ee4022805707d202ec17d8b3c81771a64223868301a63b4a02bcb2b0f22034c3578ed3263a222a022c00f00320fcc1d5843307920ee401e804501762d4c5af83e901a6030c7698b570d0603643a08b5910f6221c2598dd916b500f60228007001e006405d83f307560ee421983c5007a2d845bb804d0bba03ac5b8403d80320114003803d001e00641f983ab08660f1c1e2803f01a611d416582c5022e044c00d86832852037444e804d217e0cfc3dd86c324b100f6007803d07e6) (ReplayFast.packedGroup 6 0x210c42687b10f02376c30f834916f5001e0008d470032001c000800b00ca009400085c90012006400384110016083407c81050582138434a86610e961aa444788910e721fdc3c0874f0c3e2dec0d38e1b0aca20045bc4019805a009400384110002002c0f88009000a00ec08286950e96222c833882b00aa232400c405595fa12cc57d4007800e00b66a38000800f0094000800b000e0d2401680090002002c2e480f9020a0b0406f84e124d6386c33094d904320ffc02a8b931afa344a02ac001001600241a18150805b00246878453171d00960358000800f001400380090ae60002003c009000a000400580071526512458785b3080602ec0128b1308d6174a012c00100160fa418b800909da1e0c2bb87fb262217cc21640078002002c004800703ae00ec2a184571625001e000800b0012073c58782df162603f458082f50c5100060028001004a001c54c802d1636376c3d888430e9e174c5e184a70f2900b60008009004a001454c800725662efc3b6882f071e1ffc3fb874f178602343ca8292804b0004002802d004a015402d80570956032a02bc00100ae016c02a802501be01942558b2680af0004002802d2566032402b40cb81be2f42064c05b00aa009420880c187d2019c0a686830aca53a202dc055004a0004002802d00b603045e786a3163903061a48b2500cb376c03287ae80b74acc02d8bcf179615ac1f180a9917253a202dd2b308220d240d88be280ab00940008005005a015426f800500024acc17e8a9e80ab001454d8411154601b44158d5b154a21ec1aa888700b500960008005005a00245ea8aa906922fdc06f8bfb0686127c0a04001800200940548413000e032406080df00a9032620980a91bf6001c1a483e9196a17843d890671bb61d0445c8b58815300140648a830152037c56c80bd00522af483388f881930014959816b15a5030606f8413000e37ec5ad92b301a2329c87d83dd071e32bc2b780a48153001c0028ad7040a062ca078ad90cd61d9c3d740258002001c002800915ba0fa41a48cb9004a2d7c099819f094e1e5a012c0090002001c0028add069232e4959810719560e3c149856f011a32ca000c0c10152000434c80250459015640385d907de376c09987af0f6e464c0cf888502ea15bc2418cf300aa3412012c73d03724ca2000c005005a009406f84fb07de103c0f58005019200a400090671b660ebc241856315c503260fb80050f8a13a40cc4025800a00b40128ae5116600c2012c005001251240008b0b0d321f1439e828f02d64ca4274855b158e2bec0b7802501a60fcc28a40a981820324002802d100e02a406580d716d21f1419484e916c9035e0f792b309660bf466640cb8152032c06b8b6681974acc06583e301ae332a054c807081e0fa4054814d01be1a6414784470a462d2a0a6c3e903de4acc0688067096643ec34194e904c215bc68240a986920fa440380cb17161a643e2873d0bc24ca4274855b20ce05bc0ba8b83117602a2064c005005a0322077c0df151d032600280ef019200040a68a8f0f8a0ca42748a8a829b00140f792b309660bf457e411fa0ce49b403340ef800a2a1417e92b315c1032600283e90002032c54680c9151d032e00292b300ce1a0c3a090671af6178406540eb81be2e4a060c005005a03bc08f87d103ee103c0028009018203ac15584a70ade3362075c3ef0012376c09987af0f6e067c83188850ade084c24180dd05060af468f40c18d461f44207800901d6299c66f81e11bb61e2406087ae823f00140048aeb11be51240f08b0f08d6129c5898b0906d612ca077c40f000a00b407787d10012047c5b68b930692037c5c7411f801207bc95980670d060534130811f0966344a0a6c00905fa334208fc0090692098468740ef800a002454992b305fa2c0202ac3a100a903ae0048ce31a460e940c540df896607cc1eb83070579035e2b5873c8197173449c873c811b034487d408b811a2a6a036caa305be2a6a020c00700122d7c1a18adc804b4e345814003800e2b4c1a48ca48003201c16f83e9081e07ac3578699051e1f1439e888b111a223c4439329088e13a429b85350a62419c6d9818102fa07b434486850d6a1fc439f80df09961de436282170f161e4c282880909fa000c227865505ba09543b78001063a0c6c020400991960022007c56b16cd0026007800902c1003e00480070016009439a8005005a2f2c57087d1199a171c37881f519961a8c5b188f725060772004c8cb228601b400780091afa100c2ec8ddb0f6e221404580b3106101b68a1806d0012003c6ed87b7110a0d0c0128533016607d4637406d801e00246ed87b7110a4d9c34183490f5e418c099834307ce06cc18b802507be342c29990f7033e31b4674855b2a023d3422d85ec801f450c465800f001201b406b80cb016607d40bd8b5a8197035c1c783dd06922c945ac8b8b080a032ca4e84e901ba38345c140d78fc615940a68b1a80db0094007806d22862c82036c00f004a01b44658b5480db002400780250fa20d245be81f516f500268a1800500da003c00480d714fa2a94a2481f51545035e007800511960064a24864d0ba617542ad8005116a13a482a8e2b02de037406b81f50331035e58593e51605002603682df01ae003c46580ef0c9a174c2028005060622d407590550166)) (q (ReplayFast.packedGroup 6 0x2f32014c6830d1600b45d540198042006400580070002507c00386a307de07a4001800105a208b430e8131025220e400e80af108221ec2e985330ade315c87d8c54804300640058007000a000c00088b31536104c1f78031283e0bb42998abe8033002c00380050006002457586a319be003c42189d301be338a007c0070006000400487b120ce20e42999367015e11b462e400b800e0014001800b07de00640078bcb06661acc285401980060014003800b15c205ac54d400f800e001400180010bb2104c4038ccd01be1544a80837a801700246688aeb0bb22f52003c007000600645b1800b1a8e2c72005c00700060014542800916da201c5b480df001e002a00cc00700060c14598400b800e0024001804116d9000e0058003003215942b78021094e037c6ed83e70012347c6c1861d1a0a351c5f64021801600646ed87b1000600140008021005215442f0802706a900a600080090aa217d2010cddb0aca51241f38005001217341d28d830c3a24e46a38bf28033002c0018019094e037c0028001005200842b184e900f20d3c1998ac90d0600b40c84021800a00a40008b0500420ec40b580bd15f2507c5624029801253e200cc00b289200140008009161e006458580fb0aa23b24581869509d201e4464834f158e00ac57d4019800a00240059449161e000c00380010042022c11680bd02d62124a0f8ac68017000c005856f0ad6159400380190052037c5c2402981be001c59c90fb01a60c045a54019800a001c0008019005100ae341802c8017000c0038005001600ac545856301dd00ae002800714fe43ec06983011501002e002800700022a34005802986b6159433f40218aca050a00cc5511705002e2b485a68007000400580550052000c0f483e70ba6210442187b11bb6145ca0780af0032103418490ed0fde1a5414d844900b500660028009153a00ec0138af2800700a402a800b000e0004001802b00321e84010802700990086003880c8033001c6a38b1e80070014005802900aa015c2068021070a01ac00084230f42019407b8221000e0fa42e988430032419c2d984ed0aee000c39f406b800e0a4c5904065800e0a4c5be4021800e00845444057800e2dbc203802180420a4a02ac00b00aa015c032800720d2201c0208b7280cb015c2098005000e000454385d321da4bd41f488410c661a5406e820b15120a6c91c405783d6000416883e7033e174c09d812d1082210c00e819480ab002c0028007001201541f3818b033e174c0998843161e015c2d98783162501560048a9320d22dda005c00105a200a400581e907ce174c42088430f62376c28b9505281e02bc09d812d003a01546a3805b800a2a8c2d9815329d1015600082d103d20f9c42088430f62145ca82813b025a00746ed80050012015401d86110a322bf202ac519153d007683180ec8017002c00e8d47000e0004026c3e929d2174c341884320ce0564016c0d3214d00ae00280070002002453e803b004e2a3a00ec00100160074014400b8056037c0168029000a001c0058b7c805b00b401585b3000204040038009027900b60148005000e00b2015c029000a002c01585d28083104c1bd40298052010402a80050012013402bc005000200242e9814310862aa43d890670c9a145c9b39095160202bc34190a71599010601483e7008204cc0cf4055a5f2376a026c0df16250106002800903162c3a014c007001200a407583e9001200140038a9313a6210c83387410a661a0c9358b4e805b002c544402b800e00645444029800e00245c78349000a2a4a010c38f10a5002e1ee8007014a0e3c4334007800e008400590a508fe4acc0058007004200ac01492b30016001c01085d31086419c852844c80574acc00580070042332c2b590a5035e02a2014c56f011a3322012c6a51381002e0058007004a101c0608028804b0024003800b08560e3c01485cd0ec600ac0f784b3004900ae0448903262a3dca012c009000e0094005802b01b62fea015c009005500a600583dd000e0e3c0008029266e1a5412e800b0052001c1c783dd266e1a542158021001206cc00085cd0ec600b421180f7043221b44818f73023a0efc0b48165035900b600380290016187c3ff87f70e9e1fec833802517e6036c23d40298016002401490a506063202014c349000d0096003800b0b6e03440f1401d8742174ca10884080174acc00381ef001615942b780d1003a43ec2598d04803b001c00581b30002173400e893880170fa405440078002001400580070b6e03440f7821f01f635845528ec908ee13ca003c00702d6002c959800515fa037c00280e315c2000457d8d5b003b1544a80400b800e16dc00280e3256600040a1800b15362a7c129806d153a0c0c0a581b48017001c0b58007000a038c9598ae107d2047c0144007800a4acc0048b01000e2c4c00583031599002e00085b703de05743ea81db09e5001e004800501c62bac9598b0107ba00040a18aa904da2bdc45a83031c5603c456640038d86367a000c0011a8e00940168041000e000400581f1000612cc00e8ca71b062d6a00ec00b00120d0c00e8b548007001c01681b30082000400581050d2a0fa431d8002805b00b401280070002002c0048005020a2b4c34a804c8083000400381f1001201ac5af8005008232f4259812e8033) (ReplayFast.packedGroup 6 0x1ba435986bb20a1005e141863c800f00fc06981a30096024c04c846f006a18043078315008a001c2cb92cf02be005a003c03f009611bc01a84f70e6e034c1e981a3000e01142d58093062a0494307860900c6120427085e701f600841f9832d0865011623784f701260c5430080990b32134c232814704821b3429240358346034c01a8621262e011201ac04b0132068c00380d300c617f406184d3058e119406291d7006a0082061c04b0132001c2fe824d0126068c0698063007e166c06180d9107e23bc01083f3058a0f341e38433024b074409240d9807e012c04c859b0186166406980070bfa093403184e101f600841f982c5075637aa061c4790ab2197c70a404581a60f4c480862101a6089426a400781a6045c01f80d3022603d407d804507ee0f4c0318187013e026423780c314923d1c341819101b24a3426988570b361a5490f94ab03a606248ed9355067e0afc36182230836055400381451f3608a41138daf204d08a605b81691222015a113c48f0a8d088e111842881b300fc069811301ea026452480d8832300fc23780d302260f4c26d81910b6613c426982c71ae9064601f80d3022603d404f846f1e8e03ec022846701861a0c04c8a4907ee018c0c384b109a6166ca55816f0312476c19f86c304060ee40aa8007028a13ac0c8887b0e750646413853c800f029c0cf8007032105560c0817d02d6020c1f787ea828b157c05b8057039e001e1f78006808b00fc0aa814508de011408840c381a6135493580c3044b47ac854422387ee0dbc140830f07524c92110c09321c9086625e804908c9085e2d691ae842705dc245420f878e50ac322400180020ba2104c00123890816000944a840700044794201800223d20ffc00119fd07f600093fa83f700048cd41f9800252220fbc00128dd07d6000935683e7000450e41f180022a9a0f6c001135d079e0008aca83c7000462741e180022f1a0efc00115b507760008c9e83b300045ba41d7800233120e7c00119e906d60008cec8363000468041af800234620d6c00117e9069e0008b0c833f000467d4199800234320cac001196d06460008d24831f0004641418b800234720c0c00117f105f60008b9082f70004688416b8002349a0b4c00117dd05960008b2882c300045ee415980022f4a0a9c00117cd05460008afe829b000468341498002316a0a1c00115d105060008cdc827b0004670413b8002333a098c00119c904be0008b10825b000457a411f80022c5208ec0011521041e0008b068203000463340fd80022eda07bc00118e103c60008c7e81df00044c040ed80022ae2075c001187d038e0008c2281c3000460b40db8002302206bc0011749032e0008c2a8193000461740c180022d3205ec00116fd02ee0008b94816f00045c340b380022482054c00116d5029e0008b8c814b0004620408d80022cea045c001186902260008b5c8107000465d4079800232a2036c0011a2901ae0008bfc80cb000465f405b8002321a02bc0011a4101560008a4e809b000466b4041800232c201dc00118f100ae39b8739010500a62c692ac8043000400c8b7f195200840158001005100ae0008ccf005633b418480b31a1a4fec957402b807e1084237804a8043000400c802117ce32a45bf8ccf07ce345434c86af051e111c4458c710d06419c415926b1a1900a663882f3185d008610f80010032499c6768b7f199e07a48a180011952344468a860d03fe31c200cc00100421d0c015801916d633845e98cc527f6081a00cc00100561d0c0109489003200a4020929b0075010600083e317222ca41368b748013060c83187e1001100ee000914f00760e041818c66807700041818031176d00a600080210e8600ac014803b00020abc8a79489008200c417e947880830004a248bdd17ea0e041848431124a1634361818e8057000400c874300560c0c17e8c5b253602e2015c001003200843a18e3b005200ac01dc2fd16b900ae0008e3b238a5224015803b071a21e201dc2af00630f8c88994e50efa091c3fc87fb0d0a1ec46b6813b063a1fbc05380b70f1a0bf4151402b800251240598bf48053000418182fd189d00868a1801980021d0c00c8305184500660008743030e466c0148019288a0c0c01580fb0062008496187490d2a00ec86183bb27f6218a01dc00118ce1b8c641403180022fe45fe825317b900ae000919b004e008417e874919761b8c64f4029800200a417e8b5d01f6233c1818b4c805300041d1919b07c65114181802901f6107401588f500020ff41c688cf181100ae0008bfd176e1d2c34a90c280530004440402780022ff43578bc68043000469388511a0100660008b91172a2ca44618b74801f16bc89d400b8002316c4158c7e801342fca16835c800f4e4c39f400580020382001c0fb0b8202fc47181128003000400280e28003002c6a3800700120fbc00786bf0016000c00081050d2a142c66585b301be040466687a11981003e004800b000e0014001800102862b84573833309d21544571400980160014001800100122bac00c8027001e0cbc6714019800600240038001001617343b1800919a203dc0028d670b92138400c8ce30c22037c2a885490be61e243f4401980120014575882d0c36331c0a48cde8017001c00180010016008400c86a3179e00a41a784e9094e))) (q (q (ReplayFast.packedGroup 6 0x346c055877719b102ae68f81c11612024405b8d1b01fe342402b8179015600c20bcc3f907c6158402b85b1020a05e41c49059024e072c3d687fd281503fe68f81c11612024405b856100ae16c407f8367001a2fc409381050a72102c6bb838b186d02460e08b091a3e015c0e78d090ec2081466c83a701222fc40bb8c37086a04140d593ea840b015c3b08ddb0f6620944198ea51a35073e1f781c11612347c0e78c7b001e2fc4a7180230fc61eec1bf931319b1073e02b85af0d1636e49b3813510f6346c831858729c644ec5f841c18e86015a0d4c1c103523bf42548efe8353128c24e8f02827f0e2c6604121a1c60de41ba807f024206a207cc0f907260e4409d40f981920e3c07140c1818204740a1813f034d03061028229015102de94b8b79016e08fc59181cf252e2de405b823f164603e45c280c1171209c45459253020a376444590671056085a138d29716f202dc11f8b2301f22e143bb821790d22e0a060d29716f202dc07c8b8501822a2c3bb8217170508fe07c8b85016e08fc082938b171216f41388591253909c694b8b79016e083407c8b85047e04149c58b890ebe20d211fd29716f202dc3b083a1047e2a2c94b8b79086a3dcc5b28391166908fe05b85911c5202da0e7c09116c903e62fd80b68183161405b403180620c145d040318506101401881cf04e20bf4a5c83030b3e03e41bf823f18aa1b1c0608c7a847f48ac11f8b6484e31fe483194e3170a48ac63b82ff1865073e545922b06062b12018c405060607ac14181cf158a034c1e982fd15aa41ec5718031071a2aca0e7c1cf0f76538c19241cf880a2ab41f187b120ee06dc1c9837f20ce4d9c2028d7d06061ab499481cf2626307a0e7c57b18f5041613f8ce707c6003c5ec827915de073c67981050045073e13f8ce7001e09e40e7857d04e221dc67b427f86d2073a13cc743039d09c6577810517b22bbc20383e3004610b499b8cf30bd21fe2136ce1902d1053e104842b07d20c5c1368195105622143c0814e84db09b40ef842b062e35640098018829f053c216426d83c208246be87e30112020c19586f9072e0652133d40f213612b2130c28f03a109760698113017a03ec17c808884b7102c0f587ef053650ba12ac42502ae0ab2127c747036904ce04d876127b5026e409881f049e026c36d8133011a036c05283ef1a8e1a2c3a08a0b01ad04ce1d0813301364174034810f06e2359c82e81330742026c034825d0e1e098412786db04b60952130c05d0c7e3cfa12ed01f052e0a2c74e8ecb1fa1096e82e809b02660e84034810f06e210ec31f870f1e7e489c7714255849a07c2127c6f3013508c63458148826704cc3e9841706fe478c074809b0db64174379823104a6093c06b830101f9094e052830100b5093e6b9888b282a021411ec301011908c60548159029208f4098413386fe478c20b80e901361b6c82e86f3045e351c118824d072202a40a481310d1604ca126c11d03ce047c11eca0b212908c60ac80d7072207c201ec03d1f31064e7b082731ea5026e1d0809a821b24fc050409b821a026a099c19326cd048e07e932900b50436118823d083a03a482e8811077a0f041e183f306ea0ddc17288bd015a048c08687c9045e09240998301029104ce1c88f3f1dbe08dc099808484930c040f3410d851a23f4237810c8247044c11c8123048f16bc2d2424184820a1c14a8fe88483406c1458fce847b107493c423185c6477a117c0db01da02349fc80e2829f038405c838d00f102760a7809d16c508b609d81990ada06d2115d449023a15b40ec409983be02640ca4229826a0502113cd47043e080a112c1331b71088e0a1838d01d9074634c92c72652492c167888a839b1d8c2e3869e838f3c5c7cf81bf1ed9070e8ae823308c9068e3e68f1315c106860d181a10f5622620e0ce671cd6126c737407b80f64e220d1c1a1034612742428ea883473a8c2489028801b0fd40064191808a0c1418080f68313021c391415f82be03dc17e81e2830f0fc42ed415f85ee0c0c03c415585f60bdc06d41478e325332082c393184d003e0078105043e0102082cd47020904e6181803a820b0bf40a640f996ae48ac624400f8b7e03e442585af001e041427086470cc253ea060c0c100de0212060c0c102721f7c17e839d060a2ffca1087af10f635b441c90e926ce049c05786c30d060d044de84d4827304e40c78603176904e618294bf1805030693380c104ce0bf462281e31bb22ad444540c1a4660c1406d4085827203040a380c10afa02140aa8b490eee2d2a0aac5870181051e2c88a80810b021421e41399c520302042cb41010a2c6406080918ec21852042c08515021d0c0604085818202143e08a33168902160af8b4f01821f045a28761169605dc8a48b2d168e159c042815501221ea40e68147169204e42758b41086a14fc5a1414792560302048c0c10ec21f840488b410d22051a048c0c10ec22cb41f883a7086a20445a18b3f0dc602420aac391071605520afc7c1168a03042de875b25722d0c2f8841b0db60ed469b8b4082ab2d0421a8b42828f4f6c5a14145a6f623a41374125874e001206cc5fd0c0d03164b58e7103823b5200fc0c5003e071c0e28e60818b39cc79381c31dad030e3ae8004813307742b680b8808b032418180da807f0ea401040358dca) (ReplayFast.packedGroup 6 0x73497540138186022410f8165026a076400980a9257e04740ba84171a6e1d7405d938b26520b340be40138186022410f8165082e02d40d78085026a076495b80bb27a64e2c345809710f605f4256811d0026029a04bc13503b20c240618089043e059420581f9082e02d40d7808501660e140ba83b521ee096c3dd87bd0fb61dbc3f282a1053e0d74328808d070a0c2411b809704ae0c9c072813702561412061c0b5025e021205ac007023a0fcc09a822702ca041405a815b074e02240e492d1017502d609a8007023a089c05480c3011202340ec8165020a43dc94080b48187053c06180ba829f04d40ec821f02ca102c003811d020a105c0548385061243dc3de87e506ba09449bc4135826a04cc044413584360bdc042412f85e6023208cc227020a06cc08c812f01e2035409a8db90d061a2c07e80d31f7e050606b82fb03c104be11381b301be07fa08cc227020a06cc0ff8175023204d406f819e823305d41138105036607fc6dc86830d160404069844b07a6046432480f0823336e434581010d06034c32290a9241e1b0c0f983f71f7e091416581dd055209840d885c3023209943ac410583b205d40b240f181e204740d39449028503c606080f1020a075c0548d6f0f5e089c83190f702b10416060822b01e3029c0cf81411b720c241c281050d061a2c11a90a901e1047e7c18f77030a3e42000c369025e041c000812d023e4e2c0f8411f8832172408f821c8003086c1b481e71a8e07c4083800102660a3c0ef400186d2041c3a28d4703e24acc000824c823f0da4113811f0356079c09982f703bd047e1f982272a1a06aa07fc87101fe2b4a08dc11b0af6041e08d811f020e054418181e6823f046c94d80ed05f6077a08dc1c11602047c08d8acd05fa053c56e411b8382046c58041c389a6358488d811683830da408f414f8b5e034c07d81110b7617446b084e10aae1394352814e837f0eec8cf41bd849203b202ac05509a904fe0b1813f184a0e1460e413f9e2604fa0d6d1bf01e100a67f2826900fa522c01481e481ab03541b481ac81ab03545f141b982020e1c06d41b781ee04040c780fd040e02120d7c3ef07da02120b5c16b00d60194767811e835304240c7400d894200320d2c66f0019068e251800c83431274006419d893600320c5c48f00190616244800c82ff1214006417989520032082c3e702fd02de08280b6803310ac00c414b8b6a052a015c02b06a50466307811882d318c410c416787260e3c1c48c1a82c71f340d18ab0829f034c1e989008037006c0b1414d802a5022084cdff021104e60ac81f11afa059205ec13b036a066449380bc824f08b40a84109a5c60422086c14f017104261788202820f1d7403740ff90e20aea062c5af038501c6038810c803f007c07f80c4802b005400d80a0816f40743599012814702dc051401f803e226c0dc81bd1cc9015e02b83050ee5041635d86b12029040e2788487235503fe0db81bf037639b205bc6bb0e1102ae7c986bb1f4d028e4278f90813b00340d4883d1cb5026e0ed877123d502463b1808b840601de94d819080df061400240578366027202ac9bd0591013607c822302a100ee0518102804704ec0bd824f00d9003e26281a1001b008c007814d0b5e00343058d08801b008c007814d001a02dc3018ab517c2222c08486af1945003e0078761007501060b38ee88077246c007c041001e05a403781050076041c00680b70eba015c87b938b091a1eec0c58905035d0106007816900de0414205803b020e05d402a800d016e01dc02b826100821da420b804c80ef003c0b4806f020a102c01d8107001a02dc20d82ef03165424026cd37009901be00680b7001e05a401d810700aa026c020840f04c2015c03790f90316542421a804c80df003405b8055001e05a404d804104c2022a01dd26500ee1d8400680b71b1601bc082803b0316425443d88871bb2022e3ae805680ef1d743b0800d016e00ec84a887b0d1634ac0b483ef00de041402b82b1041500ee003803a80df1d84003803b001a02dc3ae8057212a21ec44386af01360102006d2b30046053400692a51a050036011800f17c205342db860b25da00342098d051206049c0378cc90d92142403b8af880631adc7d6402385fa008c1828c10804700c411d802280630964181800f00622ec406982fd23ae2f02018c0230c060c0c01180b7006248ac2d88ac5220616440114031811606cc01180b70b62003c881857d0e5200c40d98105035614e44ef408b80464af405b40238046001c09c4023820e0f8c00781690116062c0558022811703fc0d784ed0116015c04887030b861c7c14185770a9e137415e40ff8122022c02b871f020e0a0c195804d0e0226340ce81a50cc60c0c01d808707a64802048c00f020e024405b810508020e2419187f920c622540d7826d01be062a048c107020a0e241f1940b0ff6419c469408b844e041c0b480ff0122022a07fc169080e0f8c07f862b085903fe08380ab8726022a048c39307c6008c0c581b3041a0f8c3e380310209003604880b7015600346df8cd8801b015c04880b7001a097c5f8400d83822c2468f800d0fc63422006c1c11612347c0bb8057012202dc1f485b106ce0034093810508160e141848e1927661eec3de87dd0fca30dc193827706b902ae0e08b091a3e)) (q (ReplayFast.packedGroup 6 0x46f407480510036001432e91bd2a2a15d400f800080a310d438688b0809b0034010922d082e092c0c380210cba09bc026807d0c6e011c00d822f0492007c08c8f1a803f1c94393801e809b008432e826f002248b4006815b01a61bba006c04700a201340068f73008e01440268069040619943b14051840601060c8801581ce4a6c011400d801a00541ce8077004500560069145004100360c88203008e0eb401082630e561c9c00684af01a643ec020400d808e008432e86770c62062400a800c808f011c07d80472a060082023c0210cba011c1108114808f011c0998134808f008432e8135008e0eac3928144808f499409a4039844e03f40808183031d00de01b8303037100de1138303036d008601b80210c2e00e41e88039006e008430b8187082e41740288007008e089c1d3843b0e4a014c05090e722de1bac039800103fe0292029c0370042185c01c83a7030e0f1402883f708761c6419f870d0e4a105c1e3905d000e014c11380952196155400081ff014a066c07282cb0132021c009817312920bec04181e100ca03040ca40a5838e1acc7884099a56600e602880370042185c04c80e70405008602890a5014a02cc0108763032600e2059c0a504360142052c099014a02cc393800481670294028809907e600dc84880d3041d029604c8187074e051c21d409980a2008c94d8202812303ac180818e80f700843b1406f882a417c1cf40518132064401b921b044e055403d926500a21a0c35680910602078c0f3806f026604640914051832201ec93280a500d20264113805107aa042416a81ff03564d2c79d405182aa004c11380af0602016c07e81e303ce04cc08c805080f7055405280990026064401b921b0e4e1d7403d80b51f9e02bc316934b0d260c0433e92d503c501ee01b921b00f61a0c35c809104e63fc203dc155015e0c0413981e31fea105c316807a815f089c06b80ed01c1029604c80130322089c0aa94990e4a1d74057828701b6035c07080a507de0ae43d18446815f004c01b921b0166027c0718d7f044e02ec05780d701db02943d1891081c700dc90d80b58d723d12059c037243602cc341809104f63cf2059c155002600dc90d8227016618b49a586930cfa4b547a281e100ca1acc48840b3802602ec7f180ed038a36e2057c1550176038204cc03700ce16dc068862d01b219dc25e84d2807300840098227008a029401c945501ad01ee06c934b04ea0ab2028c7a32651012e11381590262072405c4039844e035c07780e104c2029201bc07b006e1c9c0924037806e012c0af4037913e1a9c113803901ae01ec04c80a50f464b0c44590670e4e01449b38013102e00da028c0510121026611386830c5a035c04c80a50f464b0c445906726ce004c2578e25006e4d2c33e92d4813318b438a809905b2487c0ab87210d820a4204cc0d904ea095203dc07b01320db408b409980f618b401c8099008a1a0c05980131a5602bc079820281673894154842e813300e421d809907e6001c848821b256603b41e2871900260cf40714099807202ca03dc03900a2024404c807b0167036c17b80e10166204204cc03900a202d4048c68b2152036a03dced3015e033c695801280a3045c0698f40807300e413e809100f600e413e82fb06024acc39287190e1a089c009809100a21c2c9f681dd03c2078c98980070f7643dc0ef4051a80a488402891e3000e086c2938098824f1da408ed2b300250416113806b0ed204c2071c22701ae032c3cf80e280ab089c02a40c780260664133813a81370544082817a80c3031c030405582b20cac06a4037a14a0642011c191006e04d4011830502a1008e01b8763026a07d4113805503de049c101830502ba1f540da81530046090c0ba8f29035617049cf88ef02e246a438e87a501360472093c4af040501563b1813503ea089c7b9811904060eb478d80fb035600940698055273e188201bc13501da089c06b80cb019200dc05241078d0606b2011c22702a601b40da8175026a041c09d8127004616e43b486db072e004a09ac0070321041e1138106825f44fc08fc049023d04ae11381fa817f03741f381e9061245043718dd906ca222c12882e120ce0b9c84a81e2802f16bc2dd80bf0466005c11c411f809e045a08ed01f201e0614808411182de4f3c1ae80dd2905041e0fb81fb02a504160cc87770275030620982128083030402040e59e6203943ae875b01210396082810701ca1d8c20b81330d723cdc85080fb054a034c405833881cb041c0828d9501ca428407d81710b7613bc06985d102d20442083c10703360392083c75d0eb6080a082c62d01cb1ae479b40c382ce04fa05dc27b050e3f1205ac0911f6502ce07d81be81533a0c0ce8e88814f02a405381a1033a3a6a054d00b1d2e068c80940a79d2a05e4806408d9e660684796403b9d96486c01d9218801b3e047d2800d1d1d021608f80851ef605fc7c34085833a062c7ba4021810a008471d86f30746228a010c6f3010a04243328020810b38ec04240899bb604f2042c089010a1d1407c8106810b089c0428013021202340a9820902710236046809785fa0432046c15100f204ec4bc817a810b004c0848227010a054403c817b02a63b3c3dd9067212a201407b408587de082421687fb100a057a009c23d010a004c12e808c8113) (q (ReplayFast.packedGroup 6 0x53f40ea85fd0a8a23bc017800d229602740028de10e520e8400a805700010016a7e812107960012017c031001e1524a7e802e8063074c8b78043031a074c0388549010900be00681aa805b00b404681a302f23caa00bc11f08c9005600a8016800703d4001400b8016001402784650c0217f429784f8805b39dc73a819d1cf5001612380048057182c0024029a25a0012013c91b000900966eb80048047161c00240218afa001200dc5bb000900663b08004802f178c00240158b620012009c5af000900362c880048003004c05180050b7616bc00a84d11baa0004085929d002e44b425d84948003001400a8dd5022a03ec000800c802b00142d7868300b200646b084d3022e00142dd8049003644b407a929d018a12ec00a401b8cc200aa00cc005099a006c010801900ea005c00a402180261334010401b8026133400e801b00434644007401d9c520012000c01d0001007e00a8075003100762fd8004802b00141418e29002a434c00c810b0039000e00282830b7616bc07d8003056900767e18dd6803712d400cc0050b5e134c085912c802b00142d785bb002a44b40858335096e070a00ac0050b7601d4258808f096d004e00285bb253a1c94532400d81a603fa005cdd5000900262c78004800f030c0b14005800a002c004800703664acc006821b01e1003606f801280170014005801500da008c1138153214a003200ac00b004600241138097001604ac0118009000a001c0d98227002a01540a58138802b002c1f180070402008c004800521a203e43e540138016002400282270032004c2158023040200341f183fb019e0bf4086908921a205b2009c0190016002400280070366006c009817b00da026c0bb800d0392052c03c40138036006400580070366089c099801500261ebc831888702d6354496380828027006c4098013026600640048007003a05dc044401d801600240038ddb0095006e0058019000a001c0d98227004607fc0fb82110f7e223c00d801d258e4ca49c5869524ae020a00ec00b0012001c082811c8037006400581f7044e001c0d981ff0046002409381d68033002c0048005000e089c035818102b21ddc3a380d502c2006410d81528033089c004800b000a001c0d9812b27ee04e2005c00506c6022a004c0090016080a00ac40f08260192005c3a72566004c00280d30012001c1139091022641741e283ff01ba04640a0800507ee481410a400982b60102002c00500121a0c01a86950016019c00c88cb000e089c08c868b0245002600a800b01f6001c0d980050012006c068801900460e9ca3e92c9045e1a9408a937b221d006e8eb800a8013002c07d8113002a002c068800900324fb40114019800a04cc03d803c8013006406c800b01f6001c002800905d602dc271808101f204cc137400981a200240668019099a133c00580ad01f6001c0d990a1232a18d40818521029a14a2004c00b0012001c0d980c7026603c200cc00501550056465800b82be002c113801503c21a2c00c8065023a0fb434581eb000e42546958db910f602c4094801c8033001c20d875d217234dc00982250171005617b800b801203dc95981e3044e03f420781ed0026074402d822701fa001c00587bb1aa206a2005c1af0026001c3d8906710724e940839366801310ac0c84007800e42940de8063000f002400a8135002604cc0cb83b9000e002c03282f700b5002e00383b90266089c0058027111203f2005c39f07b60ef48fc8007026610541d1800b03c64254345887b088e418c44386951ae6489401786db01ba01bc41f84e280170a3c963888b20ce018400540158012089c0f8811b001a105409983a103be0a3c84881e6801b004c1f7800500f63eb401886b1088d00260068009023600043a280228013004c00f802100120ee40038417257e20441df8091002a032c1808100802b094c1138dd91116223c83387bf212a03f401c8149017e42fa004c021003e089c009802300120054022803702a606d40bd80f70816060c84a868b10f6006c83191a9042a0374353939c8013007c01184250026089c00c81fd0011008600f8013044e0dfc1d583a9004600642128009827606d4064817b017a0c242c68009060206da004c22702a6102c152800910f64d9c87486830d86034c85489bd0e0d007e00f83ab007d007e00382030042001493283b9003e043c42f829907e2423c04f809300760f148d98496803f09ac7f292bb005217f40f283f1211e1c6c222401b800a0092006c0050212008c00683ab0b06001c00d801f25a60084012c85f0532027ca5981a5200e09ec80d402181b60bdc070401f8026006c0848023000e160c1d58005257e017400f810f048203640a2401f85a202bc0a280fb0049006e08480230756001c2c18005044e1a2c07e810103ee006c20b92bf102208c41df830901b601741c1885f0b0609448d481450cce04449cd401b800e078c0038154801b0424011822703f2004c0f8811b025a0fbc0fb801b03ce0fcc069800d003e111c961868311160b2c322829b00be061c0a1401f8d2a1a6445f81de80370fbc11381f10d160bdc22382cd03bd00361f7811b044e07c40848023001a1a0c22386950d32495c0ef400d81a6042401183f3005a191485d843921224da436c4005808e008432e800d009a105409983a121ca) (ReplayFast.packedGroup 3 0xe80010e521cac00480210046000c7cc8fad033a05e47c084b11d1d000e00087290e5600247cc8fad03163e32000c0010e4a009a000c0090006002c00680050002001c016400b80060024010801e800f029c0dd80a91d0d000e0048023002600ac08f928d002e04bc00380350bfe000c014400780120084006883f00160f3c1e4867106e6001a005c021004600240078011251a0a0c005400f8042008c004801309023f0c30485fd004a00cc25240078012008c8f5800d1c060f041e7833b001e001c6d0400f8032009a002c0230062003c2a4854d29b245a403f883f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31871 : (runProg 6 (evenMask 217) (s31871,get4 s31871 0) p31871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h46 h47 h56 h62 h64 h72 h80 h84 h102 h103 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u72 Z2060 72) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s31871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7612,(R u1 Z3 1)⟩,⟨Z715,Z4465,Z715,Z715⟩,⟨(R u29 Z1554 29),(R Z5314 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6512,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z4906,Z997,Z997⟩,⟨Z1815,Z5493,Z1815,Z1815⟩,⟨(R Z2731 u101 101),(R (R Z6782 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z342 103),Z4139,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5011,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2152,Z5701,Z2152,Z2152⟩,⟨Z3043,(R Z7257 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z530,(R Z4293 u84 84),Z530,Z530⟩,⟨Z1414,Z5147,Z1414,Z1414⟩,⟨Z2277,Z6194,Z2277,Z2277⟩,⟨Z3339,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R Z7726 u64 64),(R u65 Z28 65)⟩,⟨Z776,Z4495,Z776,Z776⟩,⟨(R u93 Z1592 93),(R Z5345 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6573,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4058 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1051 29),Z4927,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1833,Z5531,Z1833,Z1833⟩,⟨(R u103 Z2830 103),(R Z6840 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4169,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5062,Z1322,Z1322⟩,⟨Z2183,Z5782,Z2183,Z2183⟩,⟨(R u124 Z3093 124),Z7310,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z556,Z4327,Z556,Z556⟩,⟨(R u124 Z1446 124),(R Z5198 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3418,(R (R Z7471 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z61,Z3758,(R Z7795 u64 64),Z61⟩,⟨Z908,Z4549,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5411 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,(R Z6614 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4077,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1139,Z4954,Z1139,Z1139⟩,⟨(R Z1865 u104 104),Z5587,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2942,Z7054,Z2942,Z2942⟩⟩,⟨⟨Z483,Z4206,Z483,Z483⟩,⟨Z1357,Z5089,Z1357,Z1357⟩,⟨(R Z2215 u47 47),(R Z6026 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z579,Z4376,Z579,Z579⟩,⟨(R u93 Z1487 93),Z5225,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6332 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3467,Z7494,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,Z4654,Z962,Z962⟩,⟨(R u102 Z1756 102),Z5444,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2613 113),Z6748,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z317,Z4118,Z317,Z317⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5638,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z3016,(R (R Z7193 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z505,Z4250,Z505,Z505⟩,⟨Z1384,Z5115,Z1384,Z1384⟩,⟨Z2246,Z6106,Z2246,Z2246⟩,⟨(R u124 Z3309 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4425,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1503 29),Z5258,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2484 u80 80),(R Z6398 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3572,Z7546,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7626 u64 64),(R u1 Z12 1)⟩,⟨(R Z721 u80 80),Z4471,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5322 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6540 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3881,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1001 24),Z4910,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1821,Z5509,Z1821,Z1821⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4144,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1255 29),Z5020,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u46 46),Z5716,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3081 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z541,(R Z4310 u84 84),Z541,Z541⟩,⟨Z1419,Z5156,Z1419,Z1419⟩,⟨(R u124 Z2282 124),Z6238,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3357,(R (R Z7458 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7735,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4512,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,(R Z5357 u84 84),Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z6580,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4062,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),Z4936,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R Z2835 u120 120),Z6850,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z460,Z4187,Z460,Z460⟩,⟨Z1329,Z5068,Z1329,Z1329⟩,⟨Z2187,(R (R Z5970 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3097 124),(R Z7352 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z560,Z4343,Z560,Z560⟩,⟨(R u124 Z1455 124),Z5208,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2324 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3432,(R (R Z7475 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7808 u104 104),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),Z4564,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5421,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6630,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4082,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1144 u88 88),Z4960,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1870 u104 104),Z5598,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 Z2965 62),Z7084,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,Z4212,Z491,Z491⟩,⟨Z1362,Z5095,Z1362,Z1362⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7405 u16 16) u80 80),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4380,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1491 93),Z5234,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6344 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3493,(R Z7500 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),Z4670,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1787 u39 39),Z5453,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z6755,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4123,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1196 u88 88),Z4986,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2047 56),Z5656,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3026 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z509,(R Z4262 u84 84),Z509,Z509⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨Z2253,Z6118,Z2253,Z2253⟩,⟨Z3319,(R (R Z7438 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4430,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5267,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2490 49),(R Z6418 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3581,Z7552,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7704 u64 64),(R u65 Z19 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4486,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1568 29),(R Z5330 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3886,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1005,Z4916,Z1005,Z1005⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨(R u102 Z2779 102),(R Z6805 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4148,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1292 93),Z5042,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z5738,Z2170,Z2170⟩,⟨(R u124 Z3085 124),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z545,Z4314,Z545,Z545⟩,⟨Z1427,Z5178,Z1427,Z1427⟩,⟨(R u124 Z2287 124),(R Z6262 u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3375,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R (R Z7747 u64 64) u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4525,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,(R Z5375 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2551 113),Z6594,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z264,Z4068,Z264,Z264⟩,⟨(R u24 Z1098 24),(R Z4941 u84 84),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1848,Z5546,Z1848,Z1848⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6877 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z470,Z4194,Z470,Z470⟩,⟨Z1347,(R Z5075 u84 84),Z1347,Z1347⟩,⟨Z2193,Z5980,Z2193,Z2193⟩,⟨(R u124 Z3102 124),(R Z7370 u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z564,Z4350,Z564,Z564⟩,⟨(R u29 Z1471 29),Z5212,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R (R Z7481 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,Z7833,(R u65 Z69 65)⟩,⟨Z936,Z4571,Z936,Z936⟩,⟨(R Z1734 u38 38),Z5430,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2590 49),Z6656,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4095,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1148,Z4967,Z1148,Z1148⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5607,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R u124 Z2986 124),Z7089,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z497,Z4226,Z497,Z497⟩,⟨Z1368,Z5102,Z1368,Z1368⟩,⟨Z2237,(R Z6070 u104 104),Z2237,Z2237⟩,⟨Z3258,(R (R Z7409 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨(R u93 Z1495 93),Z5241,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6350,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3500,(R Z7521 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z4676,Z988,Z988⟩,⟨(R u103 Z1796 103),Z5459,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2652 u60 60),(R (R Z6764 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4128 u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1200,Z4995,Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z5665,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3031 124),Z7216,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z513,(R Z4270 u84 84),Z513,Z513⟩,⟨Z1406,Z5131,Z1406,Z1406⟩,⟨(R Z2266 u60 60),Z6146,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3324,(R (R Z7442 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4443,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5276,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z6428,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3591,(R Z7580 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7717 u64 64),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),Z4491,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5339 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4052,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1009,Z4923,Z1009,Z1009⟩,⟨Z1829,Z5522,Z1829,Z1829⟩,⟨(R u56 Z2796 56),Z6832,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z5058,Z1311,Z1311⟩,⟨Z2177,Z5769,Z2177,Z2177⟩,⟨(R u124 Z3089 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z550,Z4322,Z550,Z550⟩,⟨Z1440,(R Z5194 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7769 u104 104),(R u1 Z42 1)⟩,⟨Z904,Z4529,Z904,Z904⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5397 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6604 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4072,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1108 24),(R Z4947 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1858,Z5571,Z1858,Z1858⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6944 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z475,Z4200,Z475,Z475⟩,⟨Z1353,(R Z5082 u84 84),Z1353,Z1353⟩,⟨Z2209,(R Z6000 u104 104),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7382 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z569,Z4367,Z569,Z569⟩,⟨(R (R u29 Z1483 29) u61 61),Z5221,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨Z945,Z4588,Z945,Z945⟩,⟨(R u102 Z1749 102),Z5437,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2603 113),Z6676,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4100,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1155 24),Z4973,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5616,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z2997 u126 126),Z7181,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z501,Z4232,Z501,Z501⟩,⟨Z1376,Z5108,Z1376,Z1376⟩,⟨Z2241,Z6086,Z2241,Z2241⟩,⟨Z3263,(R (R Z7416 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z606,Z4418,Z606,Z606⟩,⟨(R u93 Z1499 93),Z5248,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,Z6378,Z2467,Z2467⟩,⟨Z3517,(R Z7530 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4707,Z993,Z993⟩,⟨(R u103 Z1808 103),Z5468,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),Z6772,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4134,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u24 Z1206 24),Z5002,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2133,Z5687,Z2133,Z2133⟩,⟨(R u124 Z3035 124),(R Z7247 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,(R Z4288 u84 84),Z522,Z522⟩,⟨Z1410,Z5138,Z1410,Z1410⟩,⟨Z2272,(R (R Z6173 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3329,(R (R Z7446 u16 16) u80 80),Z3329,Z3329⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4448,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),Z5298,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2504 49),Z6494,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3614,Z7586,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7616,(R u1 Z4 1)⟩,⟨(R Z718 u80 80),Z4466,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5315 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6534,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z998,Z4907,Z998,Z998⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨Z2734,(R (R Z6783 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z343,Z4140,Z343,Z343⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5014,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2156,Z5710,Z2156,Z2156⟩,⟨Z3044,(R Z7266 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z531,(R Z4294 u84 84),Z531,Z531⟩,⟨Z1415,Z5150,Z1415,Z1415⟩,⟨(R u124 Z2278 124),(R Z6204 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3351,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R Z7731 u64 64),(R u65 Z30 65)⟩,⟨Z830,Z4496,Z830,Z830⟩,⟨(R u93 Z1593 93),(R Z5347 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6574,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,(R Z4059 u84 84),Z194,Z194⟩,⟨Z1065,Z4930,Z1065,Z1065⟩,⟨Z1834,Z5532,Z1834,Z1834⟩,⟨Z2831,Z6842,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4171,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5063,Z1323,Z1323⟩,⟨Z2184,Z5842,Z2184,Z2184⟩,⟨(R u124 Z3094 124),Z7311,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z557,Z4329,Z557,Z557⟩,⟨(R u124 Z1449 124),(R Z5201 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2320 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,(R (R Z7472 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R (R Z7802 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z926,Z4551,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z6616 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z281,Z4078,Z281,Z281⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨(R Z1866 u104 104),Z5588,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2946,(R (R Z7068 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z486,Z4207,Z486,Z486⟩,⟨Z1358,Z5090,Z1358,Z1358⟩,⟨Z2217,Z6034,Z2217,Z2217⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z580,Z4377,Z580,Z580⟩,⟨(R u93 Z1488 93),Z5228,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3488,Z7495,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z4655,Z979,Z979⟩,⟨(R u102 Z1757 102),Z5447,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2614 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4119,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1187,Z4981,Z1187,Z1187⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5642,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z3018,(R (R Z7195 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z506,Z4251,Z506,Z506⟩,⟨Z1385,Z5116,Z1385,Z1385⟩,⟨Z2247,(R (R Z6110 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7435 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z615,Z4426,Z615,Z615⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5261,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6406,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3574,Z7547,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R Z7689 u104 104),(R u1 Z14 1)⟩,⟨Z722,Z4472,Z722,Z722⟩,⟨(R u29 Z1565 29),(R Z5326 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6542,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3882,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1002 24),Z4911,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6790 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u72 Z380 72),Z4145,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1281 93),Z5036,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2161 u46 46),Z5732,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3082 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z542,(R Z4311 u84 84),Z542,Z542⟩,⟨Z1421,Z5172,Z1421,Z1421⟩,⟨Z2283,Z6242,Z2283,Z2283⟩,⟨Z3359,(R (R Z7459 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7740 u64 64),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4513,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R Z5358 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6586,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4063,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z4938 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1844,Z5541,Z1844,Z1844⟩,⟨(R u56 Z2843 56),(R Z6855 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z462,Z4188,Z462,Z462⟩,⟨Z1330,Z5072,Z1330,Z1330⟩,⟨Z2188,(R (R Z5972 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3098 124),(R Z7354 u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z561,Z4345,Z561,Z561⟩,⟨(R u124 Z1458 124),Z5209,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z6313 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3433,(R (R Z7477 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R (R Z7816 u64 64) u104 104),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4567,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5424,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6632,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4083,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1145 u88 88),Z4961,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5601,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2970 u60 60),Z7085,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z492,Z4213,Z492,Z492⟩,⟨Z1363,Z5096,Z1363,Z1363⟩,⟨Z2230,Z6058,Z2230,Z2230⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7406 u16 16) u80 80),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4384,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1492 93),Z5236,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3495,Z7515,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z984 u84 84),Z4671,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1788 u39 39),Z5454,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,(R Z6756 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z328 72),Z4124,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1197 u88 88),Z4990,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z5657,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3028 124),Z7202,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z510,(R Z4264 u84 84),Z510,Z510⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨Z2255,Z6130,Z2255,Z2255⟩,⟨Z3320,(R (R Z7439 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4431,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5270,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),(R Z6420 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3582,Z7553,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7706 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4487,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1569 29),(R Z5333 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6554,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3923,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1006 24),Z4920,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1826,Z5516,Z1826,Z1826⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6817 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4151,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1293 93),Z5046,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z5742,Z2171,Z2171⟩,⟨(R u124 Z3086 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z546,Z4317,Z546,Z546⟩,⟨Z1430,Z5182,Z1430,Z1430⟩,⟨(R u124 Z2288 124),(R Z6264 u104 104),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3380,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,(R Z7753 u64 64),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4526,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5376 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z6597 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4069,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1099 24),(R Z4942 u84 84),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1852,Z5550,Z1852,Z1852⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6882 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z471,Z4197,Z471,Z471⟩,⟨Z1348,(R Z5076 u84 84),Z1348,Z1348⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R u124 Z3104 124),(R Z7371 u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z565,Z4351,Z565,Z565⟩,⟨(R u29 Z1473 29),Z5215,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3454,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R Z7847 u64 64),(R u65 Z70 65)⟩,⟨Z941,Z4572,Z941,Z941⟩,⟨(R Z1735 u38 38),Z5432,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2591 49),Z6658,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4096,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u24 Z1151 24),Z4968,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5610,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u124 Z2987 124),Z7092,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z498,Z4227,Z498,Z498⟩,⟨Z1369,Z5103,Z1369,Z1369⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨Z3259,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z600,Z4400,Z600,Z600⟩,⟨(R u93 Z1496 93),Z5242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6358,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3501,Z7524,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z990 24),Z4690,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z1798 103),Z5463,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2662 124),Z6768,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4130,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u24 Z1202 24),Z4996,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2121 109),Z5666,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3032 124),Z7224,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z516,(R Z4274 u84 84),Z516,Z516⟩,⟨Z1407,Z5132,Z1407,Z1407⟩,⟨Z2269,Z6154,Z2269,Z2269⟩,⟨Z3326,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4445,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5292,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z6434,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3595,Z7582,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z7718,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4492,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5340 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z6566 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z180 72),Z4054,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1042,Z4924,Z1042,Z1042⟩,⟨Z1830,Z5525,Z1830,Z1830⟩,⟨(R u103 Z2827 103),Z6833,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z429,Z4164,Z429,Z429⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨Z2179,Z5773,Z2179,Z2179⟩,⟨(R u124 Z3090 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z551,Z4324,Z551,Z551⟩,⟨Z1442,(R Z5195 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3408,(R (R Z7468 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7770 u104 104),(R u1 Z43 1)⟩,⟨Z905,Z4531,Z905,Z905⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5398 u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6606 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4074,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u24 Z1111 24),(R Z4951 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1859,Z5572,Z1859,Z1859⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6949,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z476,Z4202,Z476,Z476⟩,⟨Z1354,(R Z5083 u84 84),Z1354,Z1354⟩,⟨(R Z2210 u47 47),Z6008,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7391 u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,Z4370,Z573,Z573⟩,⟨(R u93 Z1484 93),Z5222,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6326 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3462,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z957,Z4650,Z957,Z957⟩,⟨(R u102 Z1750 102),Z5438,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2604 113),Z6704,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4103,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1158 24),Z4974,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2021 103),Z5632,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2999,(R (R Z7188 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z502,Z4234,Z502,Z502⟩,⟨Z1380,Z5109,Z1380,Z1380⟩,⟨Z2242,Z6088,Z2242,Z2242⟩,⟨(R u124 Z3296 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z611,Z4419,Z611,Z611⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨Z2473,Z6386,Z2473,Z2473⟩,⟨Z3563,Z7532,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z994 24),Z4708,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1809 103),Z5472,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),Z6773,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4135,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5005,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2136,Z5688,Z2136,Z2136⟩,⟨Z3037,Z7248,Z3037,Z3037⟩⟩,⟨⟨Z524,(R Z4290 u84 84),Z524,Z524⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨Z2273,(R (R Z6174 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3331,(R (R Z7447 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4450,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z5302,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R Z6504 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,(R Z7587 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R Z7617 u64 64),(R u1 Z7 1)⟩,⟨(R Z719 u80 80),Z4467,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5317 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z999,Z4908,Z999,Z999⟩,⟨Z1819,Z5498,Z1819,Z1819⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4142,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5015,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2157 u46 46),Z5711,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3051,Z7280,Z3051,Z3051⟩⟩,⟨⟨Z536,(R Z4295 u84 84),Z536,Z536⟩,⟨Z1416,Z5151,Z1416,Z1416⟩,⟨Z2279,(R (R Z6233 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3352,(R (R Z7454 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7733 u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4510,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5352 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6576,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4060 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z4931,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5535,Z1835,Z1835⟩,⟨(R u103 Z2832 103),(R Z6847 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z455,Z4172,Z455,Z455⟩,⟨Z1327,Z5066,Z1327,Z1327⟩,⟨Z2185,Z5846,Z2185,Z2185⟩,⟨(R u124 Z3095 124),Z7314,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z558,Z4341,Z558,Z558⟩,⟨Z1451,(R Z5203 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7803 u104 104),(R u65 Z63 65)⟩,⟨Z927,Z4562,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6620 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4079,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1142 u88 88),Z4956,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1867 u104 104),Z5593,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 Z2953 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z488,Z4208,Z488,Z488⟩,⟨Z1359,Z5091,Z1359,Z1359⟩,⟨Z2219,(R (R Z6042 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3211,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z581,Z4378,Z581,Z581⟩,⟨(R u93 Z1489 93),Z5229,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z4656,Z980,Z980⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨(R u113 Z2615 113),Z6753,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4120,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1193,Z4984,Z1193,Z1193⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5646,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R Z3020 u60 60),(R (R Z7199 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z507,(R Z4254 u84 84),Z507,Z507⟩,⟨Z1386,Z5117,Z1386,Z1386⟩,⟨Z2249,(R (R Z6112 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3317,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u80 80),Z4427,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),Z5262,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6410,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3575,Z7550,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,Z7691,(R u1 Z16 1)⟩,⟨Z724,Z4475,Z724,Z724⟩,⟨(R u29 Z1566 29),(R Z5327 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6544,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z165,Z3883,Z165,Z165⟩,⟨Z1003,Z4914,Z1003,Z1003⟩,⟨Z1823,Z5511,Z1823,Z1823⟩,⟨(R u62 Z2752 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4146,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5037,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨(R u124 Z3083 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z543,(R Z4312 u84 84),Z543,Z543⟩,⟨Z1424,Z5173,Z1424,Z1424⟩,⟨(R u124 Z2284 124),Z6254,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3372,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z7741 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4515,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5363 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4066,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1083 93),(R Z4939 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,Z5544,Z1846,Z1846⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6857 u104 104),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z465,(R Z4190 u84 84),Z465,Z465⟩,⟨Z1345,(R Z5073 u84 84),Z1345,Z1345⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R u124 Z3100 124),Z7356,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z562,Z4347,Z562,Z562⟩,⟨(R Z1460 u84 84),Z5210,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2356 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R Z7826 u64 64),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4568,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6640,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4084,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1146,Z4965,Z1146,Z1146⟩,⟨(R u102 Z1969 102),Z5602,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z2975 124),Z7086,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z495,Z4215,Z495,Z495⟩,⟨Z1364,Z5097,Z1364,Z1364⟩,⟨Z2235,Z6062,Z2235,Z2235⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7407 u16 16) u80 80),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z589,Z4394,Z589,Z589⟩,⟨(R u93 Z1493 93),Z5237,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2435,Z2435⟩,⟨Z3496,Z7516,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3850,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z985 u84 84),Z4672,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5457,Z1789,Z1789⟩,⟨Z2628,Z6757,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z329 72),(R Z4126 u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1198 u88 88),Z4991,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z5658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),Z7208,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z511,(R Z4266 u84 84),Z511,Z511⟩,⟨Z1396,Z5126,Z1396,Z1396⟩,⟨Z2257,(R Z6138 u104 104),Z2257,Z2257⟩,⟨Z3321,(R (R Z7440 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4432,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5271,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2493 49),Z6422,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3585,Z7555,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7708 u104 104),(R u65 Z21 65)⟩,⟨(R Z750 u47 47),Z4488,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1580 93),(R Z5334 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6558,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z174 72),Z4050,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1007 24),(R Z4921 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1827,Z5520,Z1827,Z1827⟩,⟨Z2787,Z6829,Z2787,Z2787⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4152,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),Z5050,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,Z5746,Z2175,Z2175⟩,⟨(R u124 Z3087 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z547,Z4318,Z547,Z547⟩,⟨(R Z1437 u60 60),Z5186,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2290,Z6266,Z2290,Z2290⟩,⟨Z3382,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7762 u64 64),(R u1 Z40 1)⟩,⟨Z883,Z4527,Z883,Z883⟩,⟨(R Z1654 u88 88),(R Z5377 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R Z6598 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4070,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1105,(R Z4945 u84 84),Z1105,Z1105⟩,⟨Z1853,Z5566,Z1853,Z1853⟩,⟨(R u56 Z2852 56),(R (R Z6917 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z472,Z4198,Z472,Z472⟩,⟨Z1349,(R Z5078 u84 84),Z1349,Z1349⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7376 u64 64) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z567,Z4352,Z567,Z567⟩,⟨(R u29 Z1475 29),Z5216,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3456,(R (R Z7484 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,Z4586,Z943,Z943⟩,⟨Z1736,Z5433,Z1736,Z1736⟩,⟨Z2600,Z6660,Z2600,Z2600⟩⟩,⟨⟨Z290,Z4098,Z290,Z290⟩,⟨(R u24 Z1152 24),Z4969,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5611,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u124 Z2988 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z499,Z4230,Z499,Z499⟩,⟨Z1370,Z5104,Z1370,Z1370⟩,⟨Z2239,Z6078,Z2239,Z2239⟩,⟨Z3260,(R (R Z7412 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z601,Z4402,Z601,Z601⟩,⟨(R u93 Z1497 93),Z5246,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6362,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3505,Z7527,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,Z4691,Z991,Z991⟩,⟨Z1799,Z5466,Z1799,Z1799⟩,⟨(R u124 Z2668 124),Z6769,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4131,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u24 Z1203 24),Z4997,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),Z5667,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3033 124),Z7241,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z518,(R Z4286 u84 84),Z518,Z518⟩,⟨Z1408,Z5133,Z1408,Z1408⟩,⟨Z2270,Z6156,Z2270,Z2270⟩,⟨Z3327,(R (R Z7444 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4446,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5293,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2500 49),Z6436,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3596,Z7583,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,Z7719,(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4493,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5341 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6570 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z4055,Z182,Z182⟩,⟨(R u29 Z1044 29),Z4925,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨Z2828,(R Z6838 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z5060,Z1317,Z1317⟩,⟨Z2180,Z5774,Z2180,Z2180⟩,⟨(R u124 Z3091 124),Z7307,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z554,Z4325,Z554,Z554⟩,⟨(R u124 Z1443 124),(R Z5196 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,(R (R Z7469 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7781 u64 64),(R u1 Z44 1)⟩,⟨Z906,Z4532,Z906,Z906⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5402 u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6608 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4075,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1114,Z4952,Z1114,Z1114⟩,⟨Z1860,Z5576,Z1860,Z1860⟩,⟨(R u113 Z2921 113),Z6953,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,Z4203,Z477,Z477⟩,⟨Z1355,(R Z5087 u84 84),Z1355,Z1355⟩,⟨(R Z2211 u47 47),Z6016,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z574,Z4372,Z574,Z574⟩,⟨(R u93 Z1485 93),Z5223,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3463,Z7490,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z959,Z4651,Z959,Z959⟩,⟨(R u102 Z1751 102),Z5442,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2605 113),(R Z6710 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨Z1160,Z4978,Z1160,Z1160⟩,⟨(R u103 Z2022 103),Z5633,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3011,(R (R Z7189 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z503,Z4235,Z503,Z503⟩,⟨Z1381,Z5110,Z1381,Z1381⟩,⟨Z2243,Z6094,Z2243,Z2243⟩,⟨(R u124 Z3297 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4422,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u104 104),Z6390,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3564,Z7533,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z995 24),Z4904,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1810 103),Z5488,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2714 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4136,Z340,Z340⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5006,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2150,Z5692,Z2150,Z2150⟩,⟨Z3038,(R Z7249 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z525,(R Z4291 u84 84),Z525,Z525⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨(R u124 Z2274 124),(R (R Z6176 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3333,(R (R Z7448 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z696 u46 46),Z4451,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1552 u126 126),Z5306,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2506 113),Z6506,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R Z7596 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,Z7618,(R u1 Z11 1)⟩,⟨(R Z720 u80 80),Z4468,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5320 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z6538 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3880,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1000 24),Z4909,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨(R u62 Z2743 62),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4143,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨(R Z2158 u46 46),Z5712,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3080 124),(R Z7291 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z539,(R Z4296 u84 84),Z539,Z539⟩,⟨Z1418,Z5152,Z1418,Z1418⟩,⟨(R u124 Z2280 124),(R (R Z6234 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3353,(R (R Z7455 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7734,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4511,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5353 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4061,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z4932,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5536,Z1836,Z1836⟩,⟨(R u103 Z2833 103),(R Z6848 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z459,Z4186,Z459,Z459⟩,⟨Z1328,Z5067,Z1328,Z1328⟩,⟨Z2186,Z5856,Z2186,Z2186⟩,⟨(R u124 Z3096 124),Z7346,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z559,Z4342,Z559,Z559⟩,⟨(R u124 Z1452 124),(R Z5207 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3430,(R (R Z7474 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R Z7804 u104 104),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4563,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6624 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4080,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1143 u88 88),Z4959,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1869 u104 104),Z5597,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u62 Z2964 62),Z7082,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z489,Z4211,Z489,Z489⟩,⟨Z1360,Z5092,Z1360,Z1360⟩,⟨Z2223,Z6046,Z2223,Z2223⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7404 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4379,Z585,Z585⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3491,Z7498,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3845,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z981,Z4669,Z981,Z981⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6754,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4122,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1195 u88 88),Z4985,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5653,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z3023 u60 60),(R (R Z7200 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z508,(R Z4258 u84 84),Z508,Z508⟩,⟨Z1388,Z5120,Z1388,Z1388⟩,⟨Z2251,Z6114,Z2251,Z2251⟩,⟨Z3318,(R (R Z7437 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z617 u80 80),Z4428,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1506 29),Z5263,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6414,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3578,(R Z7551 u64 64),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7696 u64 64),(R u1 Z18 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4476,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1567 29),(R Z5328 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6546,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3885,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1004,Z4915,Z1004,Z1004⟩,⟨Z1824,Z5514,Z1824,Z1824⟩,⟨(R u102 Z2770 102),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4147,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1287 93),Z5041,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,Z5737,Z2166,Z2166⟩,⟨(R u124 Z3084 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z544,Z4313,Z544,Z544⟩,⟨Z1425,Z5177,Z1425,Z1425⟩,⟨(R u124 Z2285 124),Z6258,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3373,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R Z7742 u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R Z5368 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2550 113),Z6593,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z4067,Z247,Z247⟩,⟨Z1095,(R Z4940 u84 84),Z1095,Z1095⟩,⟨Z1847,Z5545,Z1847,Z1847⟩,⟨(R u56 Z2846 56),(R Z6868 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z466,(R Z4191 u84 84),Z466,Z466⟩,⟨Z1346,(R Z5074 u84 84),Z1346,Z1346⟩,⟨Z2191,Z5978,Z2191,Z2191⟩,⟨(R u124 Z3101 124),(R Z7361 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z563,Z4349,Z563,Z563⟩,⟨(R u29 Z1468 29),Z5211,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3451,(R (R Z7480 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R Z7831 u64 64),(R u65 Z68 65)⟩,⟨Z934,Z4569,Z934,Z934⟩,⟨(R Z1733 u38 38),Z5426,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2589 49),Z6645,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4094,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1147 u88 88),Z4966,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1970 102),Z5603,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 Z2976 124),Z7088,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,Z4216,Z496,Z496⟩,⟨Z1365,Z5101,Z1365,Z1365⟩,⟨Z2236,Z6066,Z2236,Z2236⟩,⟨Z3242,(R (R Z7408 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z593,Z4395,Z593,Z593⟩,⟨(R u93 Z1494 93),Z5240,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3498,Z7517,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),Z4675,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1791 u39 39),Z5458,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2647 56),Z6758,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4127 u84 84),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1199 u88 88),Z4992,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z5662,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3030 124),Z7212,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z512,(R Z4268 u84 84),Z512,Z512⟩,⟨Z1400,Z5127,Z1400,Z1400⟩,⟨Z2260,Z6142,Z2260,Z2260⟩,⟨Z3323,(R (R Z7441 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4442,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5272,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2494 49),Z6426,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3589,(R Z7560 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R (R Z7711 u64 64) u104 104),(R u65 Z22 65)⟩,⟨Z767,Z4490,Z767,Z767⟩,⟨(R u93 Z1581 93),(R Z5335 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6561,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z4051,Z176,Z176⟩,⟨(R u24 Z1008 24),Z4922,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨(R u56 Z2789 56),(R Z6831 u104 104),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4162,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1307,(R Z5057 u84 84),Z1307,Z1307⟩,⟨Z2176,Z5768,Z2176,Z2176⟩,⟨(R u124 Z3088 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z548,Z4320,Z548,Z548⟩,⟨(R Z1439 u60 60),(R Z5193 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6270,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3384,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7767 u64 64),(R u1 Z41 1)⟩,⟨Z894,Z4528,Z894,Z894⟩,⟨(R Z1655 u80 80),(R Z5381 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6602 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4071,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1107 24),(R Z4946 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1854,Z5567,Z1854,Z1854⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6932 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z473,Z4199,Z473,Z473⟩,⟨Z1352,(R Z5081 u84 84),Z1352,Z1352⟩,⟨Z2199,Z5996,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7378,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z568,Z4366,Z568,Z568⟩,⟨(R u29 Z1478 29),Z5217,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6322 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3458,(R (R Z7486 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨Z944,Z4587,Z944,Z944⟩,⟨(R Z1737 u38 38),Z5436,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2602 113),Z6673,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4099,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1154 24),Z4972,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5612,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2992,Z7177,Z2992,Z2992⟩⟩,⟨⟨Z500,Z4231,Z500,Z500⟩,⟨Z1374,Z5105,Z1374,Z1374⟩,⟨Z2240,Z6080,Z2240,Z2240⟩,⟨Z3261,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z605,Z4403,Z605,Z605⟩,⟨(R u93 Z1498 93),Z5247,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6374,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3506,Z7529,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z4706,Z992,Z992⟩,⟨Z1800,Z5467,Z1800,Z1800⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6771 u104 104),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4132,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5001,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2128 109),Z5671,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3034 124),Z7245,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z519,(R Z4287 u84 84),Z519,Z519⟩,⟨Z1409,Z5137,Z1409,Z1409⟩,⟨(R u124 Z2271 124),Z6164,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3328,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z671,Z4447,Z671,Z671⟩,⟨(R u93 Z1531 93),Z5297,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R Z6446 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3613,Z7585,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7722 u64 64),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z4494,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5342 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6572 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z185 72),Z4056,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 Z1050 29),Z4926,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1832,Z5527,Z1832,Z1832⟩,⟨(R u103 Z2829 103),Z6839,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4168,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5061,Z1321,Z1321⟩,⟨Z2182,Z5778,Z2182,Z2182⟩,⟨(R u124 Z3092 124),Z7309,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z555,Z4326,Z555,Z555⟩,⟨Z1445,(R Z5197 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R (R Z7470 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7790 u64 64),(R u1 Z45 1)⟩,⟨Z907,Z4535,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6612 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4076,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1128,Z4953,Z1128,Z1128⟩,⟨Z1864,Z5580,Z1864,Z1864⟩,⟨(R u113 Z2927 113),Z7039,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,Z4204,Z478,Z478⟩,⟨Z1356,Z5088,Z1356,Z1356⟩,⟨(R Z2212 u47 47),Z6024,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7400 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z575,Z4374,Z575,Z575⟩,⟨(R u93 Z1486 93),Z5224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,Z7491,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z4652,Z960,Z960⟩,⟨(R u102 Z1755 102),Z5443,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2612 113),(R Z6712 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z4117,Z314,Z314⟩,⟨Z1161,Z4979,Z1161,Z1161⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5637,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z3012,(R (R Z7191 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z504,Z4236,Z504,Z504⟩,⟨Z1383,Z5114,Z1383,Z1383⟩,⟨Z2244,(R Z6098 u64 64),Z2244,Z2244⟩,⟨Z3300,(R (R Z7421 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R Z613 u80 80),Z4424,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1502 29),Z5257,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6396,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3566,(R Z7538 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z996 24),(R Z4905 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1811,Z5489,Z1811,Z1811⟩,⟨(R u113 Z2720 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4138,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1212 24),Z5007,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨Z3042,Z7251,Z3042,Z3042⟩⟩,⟨⟨Z529,(R Z4292 u84 84),Z529,Z529⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R u124 Z2276 124),Z6182,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3337,(R (R Z7451 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z714,Z4452,Z714,Z714⟩,⟨Z1553,(R Z5313 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6510,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R (R Z7611 u64 64) u104 104),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31871 ok31871)
