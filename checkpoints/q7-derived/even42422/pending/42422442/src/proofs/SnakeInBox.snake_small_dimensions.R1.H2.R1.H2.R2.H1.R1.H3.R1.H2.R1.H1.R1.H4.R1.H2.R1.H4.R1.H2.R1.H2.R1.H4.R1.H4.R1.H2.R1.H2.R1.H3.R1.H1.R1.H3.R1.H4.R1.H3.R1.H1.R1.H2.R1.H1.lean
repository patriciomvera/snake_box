import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s36110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 8707754990291166740488) (lf 57349)) (node (lf 125906229436549) (lf 98960543318068) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 819740899323330588) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 954875276826345536) (lf 942147) (lf 942147))) (node (node (lf 4899020807) (lf 3539277) (lf 114361021661204) (lf 4899020807)) (node (lf 130304007577771) (lf 8456241187) (lf 130304007577771) (lf 130304007577771)) (node (lf 7181295691) (lf 86869874835486) (lf 7181295691) (lf 7181295691)) (node (lf 1908965) (lf 138005084799003) (lf 1908965) (lf 1908965))) (node (node (lf 149534722326536) (lf 3416479) (lf 96768029818916) (lf 149534722326536)) (node (lf 93091568025198314593337364) (lf 123158389571680) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 918828890439909420) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896979) (lf 1130537656955863062) (lf 7986896979) (lf 7986896979))) (node (node (lf 5973155861) (lf 85770363232284) (lf 891820484265033796) (lf 5973155861)) (node (lf 1007679) (lf 954863182198259728) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 98961281515572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007731) (lf 1130531063107223622) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1597579) (lf 3375405) (lf 6789041407241773760524) (lf 1597579)) (node (lf 11879637157) (lf 1135006070465912884) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 900805695837372444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 117656200593472) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3440987) (lf 1062963871201722388) (lf 1155085)) (node (lf 1433647) (lf 112163272900684) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 8265096195010743402526) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 74772696489992) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704425477) (lf 85766403489808) (lf 1098992669294493732) (lf 5704425477)) (node (lf 9002839869819446395028) (lf 85770362912784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 7822230230848925761582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101522781667380) (lf 138000521805862) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10478020865789331144716) (lf 963859941058854942) (lf 9003074065242245660740) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 1008916274136809488) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 9298077846437966217268) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 138004682096728) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 1062926485121859596) (lf 10000343173)) (node (lf 12416589961) (lf 1008906383028650038) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 774706001621647390) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1008916276150272072) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3342691) (lf 828759098526203926) (lf 112711552835723)) (node (lf 131403384971431) (lf 117653516173347) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 810742495222071340) (lf 43435743043599) (lf 43435743043599)) (node (lf 1067481769849749676) (lf 1130537656284774412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087519248516) (lf 116559171977232) (lf 114361558761528) (lf 954862087519248516)) (node (lf 93696104730988573316399126) (lf 94562295316496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1135002771931004974) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 16845766744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546511) (lf 954870334929666092) (lf 135253889826904) (lf 10671546511)) (node (lf 1135011022027194524) (lf 1135023662652096528) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980353229) (lf 954863182198341686) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 6789068426640514777096) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 114358739468302) (lf 4764852231)) (node (lf 15772000427) (lf 5235040320) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 8264952079822667284510) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 1008923970718318670) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789811215) (lf 3539313) (lf 114359276339222) (lf 43432789811215)) (node (lf 7717969971) (lf 1135023667417153620) (lf 7717969971) (lf 7717969971)) (node (lf 7718232147) (lf 900814488306450476) (lf 7718232147) (lf 7718232147)) (node (lf 69826438291535) (lf 137998642118676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782210711) (lf 819744752848519196) (lf 1108015262517346412) (lf 118209782210711)) (node (lf 3825655861) (lf 963865983540641808) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 8265096203806836424750) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 1130512371275055172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400995) (lf 954858789453594670) (lf 9076897092324469669996) (lf 1400995)) (node (lf 1441187619047702584) (lf 9297933718055750565916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 1008906378532208694) (lf 14967038111) (lf 14967038111)) (node (lf 3391763) (lf 8707610875103090622472) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 1062963870396416008) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 918833290969448500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 900805692213428252) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 112158642372672) (lf 1990885) (lf 1990885))) (node (node (lf 13490004103) (lf 3490127) (lf 7305739396888977145876) (lf 13490004103)) (node (lf 130304007577765) (lf 918844288233209928) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 8265042151815214858270) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 1130484879457419272) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3539325) (lf 1098975077108449316) (lf 10134659219)) (node (lf 99517816152213) (lf 711654505045000208) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 1135001672419491884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 138000521789476) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933637652) (lf 819744752982736926) (lf 9076689904751377694788) (lf 1261056277933637652)) (node (lf 1548467) (lf 100064014286864) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1135006070465888308) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1130538759688732742) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3359023) (lf 792723703766220812) (lf 1089541)) (node (lf 12416589991) (lf 107214464335924) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848834) (lf 9298077833243826683932) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 918844280381472840) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932939) (lf 3318163) (lf 1062930883168370708) (lf 42333143932939)) (node (lf 61026049777679) (lf 963882476215304259) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 963857190132301854) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 1130531058946473992) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980840616371454885892) (lf 98966985670672) (lf 936849888703348774) (lf 83418980840616371454885892)) (node (lf 31339772796967) (lf 819741997224149008) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 819750793988456494) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 138002669289510) (lf 16443662549) (lf 16443662549))) (node (node (lf 85837127663780156267462668) (lf 89620801896478) (lf 1062963874557165638) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 954875276826345488) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1008905279020580916) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 1130534364192292972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 936830095883141134) (lf 11074117765)) (node (lf 1044936280432230564) (lf 1135007169977540662) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745223) (lf 9297933719155262193694) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 1135019264605536332) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3309929) (lf 1107982275423682582) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 123151745400899) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920480632667160590) (lf 7822230229749414133804) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 138002669092878) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 117653516083216) (lf 114362498285638) (lf 5838659603)) (node (lf 135801968418967) (lf 954857684640038928) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 7896107279136445759534) (lf 122609976533143) (lf 122609976533143)) (node (lf 65428660084791) (lf 138005085290612) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14966579343) (lf 94568939765804) (lf 1108013065641574504) (lf 14966579343)) (node (lf 4362592287) (lf 117656200593424) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 100064014368822) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 8781316786604770230280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 1062927584633487374) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 116561319460928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 7379517371482252951582) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 138546921832526) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 3277173) (lf 1098992668354969622) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 1008923977362178134) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 963864884029161516) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 1130538756333289492) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386419851410) (lf 107212853215260) (lf 936857586492817464) (lf 963870386419851410)) (node (lf 12416639157) (lf 819754091852234768) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 1008901982499110958) (lf 5973385289) (lf 5973385289)) (node (lf 16577896633) (lf 107762542116932) (lf 16577896633) (lf 16577896633))) (node (node (lf 55528894341157) (lf 1008913530592428078) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028280) (lf 783712102304301084) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 954863185017077814) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 7305739390291907379208) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1044909887320686600) (lf 1335429)) (node (lf 11745419399) (lf 954862087988478004) (lf 11745419399) (lf 11745419399)) (node (lf 117111478853765) (lf 963856087936139292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 138546787237952) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3539285) (lf 8781478922788425629716) (lf 1006739467)) (node (lf 130304812884133) (lf 963880284506996808) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 7822338308443889827870) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 138000521560072) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161207443) (lf 3441023) (lf 936856485638996004) (lf 14161207443)) (node (lf 134702591025317) (lf 819740897712504848) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 8265105209906579554348) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 1130512369127571492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 107212987432990) (lf 1071971073677705284) (lf 253979)) (node (lf 1564843) (lf 116553870213136) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 7822320306140008218676) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 127557308735592) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 114361021595660) (lf 4630585349)) (node (lf 15637880999) (lf 900827140072210486) (lf 15637880999) (lf 15637880999)) (node (lf 118210990497927) (lf 1134992876326469660) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 963880277192065096) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143965709) (lf 3473761) (lf 9076861015148939018260) (lf 42333143965709)) (node (lf 97318524510375) (lf 1008918479804039244) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 783720897457799212) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1130538755527983112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626117) (lf 10939269136) (lf 8707745999584586399782) (lf 99516339626117)) (node (lf 65424633258023) (lf 86866653331472) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 8264961095818015064110) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549861) (lf 1130537658029604902) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684861581) (lf 810742495423397932) (lf 1071965570348023878) (lf 12684861581)) (node (lf 8389107757) (lf 112158642372624) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 954862085505450036) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1108015258960576620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 675618015336906766) (lf 13221798021)) (node (lf 1044936280432214152) (lf 107214598553654) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933166948361) (lf 7527055295275178770462) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 8265105227498765598796) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707914) (lf 3162479) (lf 828744800714293270) (lf 918828892453707914)) (node (lf 8781505959783715618958) (lf 10939777102) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329734856) (lf 810742499382820908) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523735143) (lf 1130494775867523092) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838921751) (lf 138549404860432) (lf 127557308907624) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 94566456066064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 7896125293534955274286) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 65427854778423) (lf 138002669436984) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 15033680028) (lf 810743594935025710) (lf 1108016364176457838) (lf 15033680028)) (node (lf 8523341879) (lf 7379409283991684235292) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 900819989488533558) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 7305586267904576503816) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 6789077440436839301140) (lf 10134610055)) (node (lf 59926403964941) (lf 117660831105088) (lf 59926403964941) (lf 59926403964941)) (node (lf 936859236700815496) (lf 819742002056183838) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781927) (lf 1008922873220038740) (lf 16577781927) (lf 16577781927))) (node (node (lf 86871016292486) (lf 3252619) (lf 9076861016248450646038) (lf 86871016292486)) (node (lf 8929043885775664726162) (lf 117656200593443) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 900814488709169196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131407344877742) (lf 1130504671606538262) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675913) (lf 954852741669879836) (lf 1062963873617641528) (lf 1543675913)) (node (lf 516157) (lf 954862082686615568) (lf 516157) (lf 516157)) (node (lf 761939) (lf 7527091336166825705524) (lf 761939) (lf 761939)) (node (lf 2007273) (lf 1130533261996294212) (lf 2007273) (lf 2007273))) (node (node (lf 88255274414894044026257412) (lf 95668451393582) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 810733699129049116) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 918844280247222336) (lf 15101321425) (lf 15101321425)) (node (lf 3375389) (lf 7305793433487435923464) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1107960283043397640) (lf 1335431)) (node (lf 15503515783) (lf 1008905283517022260) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 7527172387765978988572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1135023662652096576) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3539287) (lf 936857584076898324) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 109959619084355) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153036) (lf 954849988058923038) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315742797) (lf 891797947497889800) (lf 7315742797) (lf 7315742797))) (node (node (lf 5704425491) (lf 13086867491) (lf 114360215863332) (lf 5704425491)) (node (lf 134702322458773) (lf 85767141687312) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1135001672554086444) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300533) (lf 1130533259848810532) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302683) (lf 89620801503262) (lf 1062957271447437380) (lf 1302683)) (node (lf 2056363) (lf 8456241168) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 900818889976905780) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 138004682899566) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 114358605250572) (lf 2483200005)) (node (lf 15637815461) (lf 100060793167926) (lf 15637815461) (lf 15637815461)) (node (lf 963880284776317062) (lf 9298122869240100470812) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 954873080621727816) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 9002749780780306956310) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 112163273293900) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 8264925065921484406828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 138002669076492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810733704834072708) (lf 112161125400592) (lf 1062940778773020710) (lf 810733704834072708)) (node (lf 93694038668630720082395158) (lf 86869874556944) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 95662746632238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 138001058758712) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551816850382935736334) (lf 918828892922937388) (lf 127557308317784) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 138546787237904) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 1135006070600597556) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 936825697433911304) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 1071953477867782158) (lf 2617319431)) (node (lf 7181017131) (lf 112161125400640) (lf 7181017131) (lf 7181017131)) (node (lf 12101532535098123534344) (lf 6715425577628246376478) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927751) (lf 963886874261880910) (lf 7449927751) (lf 7449927751))) (node (node (lf 43431850270731) (lf 3441009) (lf 882787996242837526) (lf 43431850270731)) (node (lf 1466419) (lf 1008922871206674499) (lf 1466419) (lf 1466419)) (node (lf 15034097864) (lf 7896026213243641315372) (lf 15034097864) (lf 15034097864)) (node (lf 8523735087) (lf 1130512368053829652) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532435) (lf 8456265744) (lf 135253890302070) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 900815587817930768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 963865983540903982) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 1130534360702631992) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 918829992434565166) (lf 1108015258624950360) (lf 303139)) (node (lf 12819292335) (lf 7527046286976412385308) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 9298077847537477845046) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 792723703497785352) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 792723704303091732) (lf 13355901063)) (node (lf 11068532857727317475340) (lf 123158389325888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 954849988058808350) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 137997836312584) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9346855575561) (lf 3187075) (lf 828759099465728036) (lf 9346855575561)) (node (lf 64325255864341) (lf 1135030262339436640) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 918828887218683948) (lf 64327403610181) (lf 64327403610181)) (node (lf 24696963176) (lf 137998776336406) (lf 24696963176) (lf 24696963176))) (node (node (lf 5972877321) (lf 963856087936163868) (lf 1044936275599753272) (lf 5972877321)) (node (lf 1007677) (lf 98964502642704) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 9297978767246163886132) (lf 778323) (lf 778323)) (node (lf 135256306679992) (lf 138002669551686) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12148056197) (lf 819754092724666420) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 810733703289798684) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 1008916274136809536) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 8707745983091911983112) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3473695) (lf 9002902895471056437256) (lf 548869)) (node (lf 8412526040113556504708) (lf 107214463828020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 7822239228152575868956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 963882476215304256) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 4899020805) (lf 3359055) (lf 96766956077076) (lf 4899020805)) (node (lf 130303739125925) (lf 10939777088) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 7527172388865490616350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908937) (lf 138005219033115) (lf 1908937) (lf 1908937))) (node (node (lf 1204243) (lf 3441021) (lf 1044931881579905060) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 138549404876924) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 954857684640317484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 1130538756467507222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5973155849) (lf 107212853723164) (lf 8560181070686570725444) (lf 5973155849)) (node (lf 417835) (lf 963870381587218448) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 954862082686713908) (lf 1827037) (lf 1827037)) (node (lf 1007723) (lf 1130533262130511942) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1335443) (lf 3391789) (lf 7231790286609372577804) (lf 1335443)) (node (lf 12416508069) (lf 1135014320561684532) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 918820091125661724) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1135030259721961536) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3473755) (lf 1071971070456479764) (lf 15944059559947)) (node (lf 25841409253391) (lf 954875282128011340) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 9298113863140357341214) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 85221278679048) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704687637) (lf 89620801110032) (lf 1107999868549251108) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 774706000279355408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 7896017207143898185774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 1130504672680280102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164980977407000588) (lf 1134996726899245086) (lf 9076861041537218084932) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 1135017065582231568) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 918833288486420532) (lf 8389402717) (lf 8389402717)) (node (lf 2072801) (lf 138005084799064) (lf 2072801) (lf 2072801)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 9076861010750892507148) (lf 11074084997)) (node (lf 15637881009) (lf 1008906378532118582) (lf 15637881009) (lf 15637881009)) (node (lf 48933166964805) (lf 7379472335485979164702) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 1135017065716875336) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3178857) (lf 891809493309505558) (lf 95118293049477)) (node (lf 105015105872015) (lf 117653516173379) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 7379508371979579588652) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930401964) (lf 1130493675953225742) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1237015) (lf 116553870237712) (lf 101166881636408) (lf 1237015)) (node (lf 101717107859607) (lf 900814488306286608) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 95665967857710) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 138004279984232) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 1008900885470511148) (lf 1062977069367787624) (lf 12819095703)) (node (lf 1564735) (lf 116556688949264) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 963870381587300406) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 936830095480487944) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 1044949472289554446) (lf 2617434119)) (node (lf 11745452171) (lf 13086867520) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 9297969747952281223198) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1135024762163740750) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 3424627) (lf 1044949472826425366) (lf 43433863553039)) (node (lf 7717937171) (lf 116559172321364) (lf 7717937171) (lf 7717937171)) (node (lf 5839151123) (lf 918828887084367916) (lf 5839151123) (lf 5839151123)) (node (lf 69826438094895) (lf 1130531059751780372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145159) (lf 819740898585133084) (lf 7305793459875714990136) (lf 118209782145159)) (node (lf 4362543159) (lf 1008901980485435408) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 954858786970566702) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 114362363895876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 963865988708352046) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 774704906270769180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1135007169977630774) (lf 1843297) (lf 1843297)) (node (lf 3424531) (lf 828759097586679816) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1071971069651173384) (lf 1106053)) (node (lf 10847144912192639614982) (lf 918833285130903604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 918820090991345692) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 116553870327872) (lf 1876163) (lf 1876163))) (node (node (lf 13490004101) (lf 3539279) (lf 936849887495389204) (lf 13490004101)) (node (lf 103915728511117) (lf 109956397858883) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053954476615417994) (lf 9298059819944828796958) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 1130485978969063432) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3359103) (lf 1107982276363206692) (lf 12013707411)) (node (lf 134702322573461) (lf 774704900767711248) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 94566456344620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 1130504672546062372) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056277933637640) (lf 819741998096760862) (lf 114362363347012) (lf 1261056277933637640)) (node (lf 1548459) (lf 109955995140112) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 98964502741044) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 13959364635) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3457327) (lf 936838891842076684) (lf 872488965)) (node (lf 11879637129) (lf 100066497396790) (lf 11879637129) (lf 11879637129)) (node (lf 98531217785703672605851654) (lf 918820094346887196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 9298077857433082495048) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582149) (lf 3375457) (lf 1071938082557329428) (lf 24740152582149)) (node (lf 11142112669538808283150) (lf 963882483530252364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323533) (lf 1134993975972691998) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1130533257969762312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 98960543219728) (lf 8707691956389057855526) (lf 99516339626131)) (node (lf 31339772698647) (lf 86865713807376) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 7379517380278345973806) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 137999850078246) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537312397) (lf 86869874860062) (lf 1071971073811923014) (lf 10537312397)) (node (lf 4094074909) (lf 963882476215304208) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1135006070466002996) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 1130537662727225452) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 666610816082149390) (lf 13221601413)) (node (lf 1044931881714614408) (lf 1135014320695902262) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166964745) (lf 774706005782396958) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 112158642389068) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774704907278172292) (lf 3342697) (lf 7231952421693516349462) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 123158389325902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879339945998) (lf 7896017206044386557996) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523735147) (lf 137998239465486) (lf 8523735147) (lf 8523735147))) (node (node (lf 3691241495) (lf 123156241842192) (lf 108863463030854) (lf 3691241495)) (node (lf 105015642742935) (lf 963864884028997648) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 9298059828740921819182) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 138005219508342) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8191210140077751713934) (lf 94566456254508) (lf 1099008065410072684) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 1135030259721961488) (lf 8523358271) (lf 8523358271)) (node (lf 6510338127) (lf 900819986267308086) (lf 6510338127) (lf 6510338127)) (node (lf 3178765) (lf 6124994647185017716744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1071934784022446094) (lf 10134560903)) (node (lf 1417261) (lf 117653516058659) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 7527091324072197799966) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 8265105231896812109908) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 3309941) (lf 1107999867609726998) (lf 96217938911371)) (node (lf 12282388627) (lf 1135024764781297750) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1008900880973955116) (lf 16309215443) (lf 16309215443)) (node (lf 131407344877742) (lf 1130493676490096662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870385950048390) (lf 918823944650850332) (lf 891813887195267128) (lf 963870385950048390)) (node (lf 12416639157) (lf 98960341893136) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 1135002772065714222) (lf 6510288969) (lf 6510288969)) (node (lf 2023657) (lf 107760394633284) (lf 2023657) (lf 2023657))) (node (node (lf 10773348927599370608674) (lf 1135002774548742190) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 175926223011896) (lf 7895990175650529263644) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556818524) (lf 963870384271835190) (lf 193520556818524) (lf 193520556818524)) (node (lf 3424537) (lf 936849886690082824) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1062924286098604040) (lf 1597573)) (node (lf 15503581351) (lf 954862082686738484) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 1008892084880932892) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 8456355904) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3359063) (lf 9002839851673342902292) (lf 5033287691)) (node (lf 130303739076749) (lf 1008916280780783688) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 7896125284738862252062) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 1130504670667014152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161436819) (lf 3473791) (lf 882795692824231972) (lf 14161436819)) (node (lf 134702591025301) (lf 85766202163216) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 9298122878036193493036) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 114360216412196) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 900806791725080606) (lf 1098992671441977412) (lf 221203)) (node (lf 2056383) (lf 117653516058640) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 7896107282434980642868) (lf 2056403) (lf 2056403)) (node (lf 16980549869) (lf 138004280246376) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 96766419206156) (lf 1409392645)) (node (lf 15637733513) (lf 918834390481076278) (lf 15637733513) (lf 15637733513)) (node (lf 127007083520135) (lf 85770363322396) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 1008916274136858696) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 3490145) (lf 792723704437309462) (lf 42334217707533)) (node (lf 97318524510351) (lf 1135019264605519939) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 7527055302971760164908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 138000521592844) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670533) (lf 4496818192) (lf 891803991590617126) (lf 117108525670533)) (node (lf 65424633258007) (lf 963857187447488528) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907527) (lf 819750798149206062) (lf 65427317907527) (lf 65427317907527)) (node (lf 16980549845) (lf 1130538757541249062) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832345229) (lf 819749701120606252) (lf 1098987168514900038) (lf 14832345229)) (node (lf 8389107741) (lf 116553870327824) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 8265105214304626065460) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1130538762238869612) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3506497) (lf 792723703900438542) (lf 1105927)) (node (lf 1400875) (lf 109962102112320) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7895990176750040891422) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 963882478899740748) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707908) (lf 3285391) (lf 8560117995003019984918) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 8456355907) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734856) (lf 819749694476828716) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449927759) (lf 138000521658388) (lf 7449927759) (lf 7449927759))) (node (node (lf 47832446984211) (lf 138546787147792) (lf 129756332163180) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 810743593928343568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 9298077843139431333934) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798732086116386390102) (lf 138001058037816) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15033680028) (lf 819750800632234030) (lf 1062977062656868440) (lf 15033680028)) (node (lf 4228243487) (lf 7526983236581629083676) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 918834384776822838) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 936831194992132104) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 936831195797438484) (lf 11208351879)) (node (lf 59926403915789) (lf 123151745286179) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 900806791725056030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 1135023662786642004) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 3277175) (lf 792724804888477732) (lf 95667109314694)) (node (lf 1482805) (lf 117658683949142) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7896107278036934131756) (lf 1744981) (lf 1744981)) (node (lf 7449976937) (lf 1130511268676403222) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825393685) (lf 954848888547205148) (lf 1071971072872398904) (lf 3825393685)) (node (lf 499763) (lf 963869282075574288) (lf 499763) (lf 499763)) (node (lf 761931) (lf 819754093462863924) (lf 761931) (lf 761931)) (node (lf 2007225) (lf 1130534361507938372) (lf 2007225) (lf 2007225))) (node (node (lf 12148121765) (lf 95665967882286) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 7527082315773431414812) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 109956397858880) (lf 15101321425) (lf 15101321425)) (node (lf 3391773) (lf 936856483759947784) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 8707908112678497615880) (lf 1597575)) (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 900805692616146972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 116556688949312) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3277145) (lf 891794095985967124) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 109964250038344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601103884) (lf 963857187447881758) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742765) (lf 1130512367248523272) (lf 7315742765) (lf 7315742765))) (node (node (lf 29139004465171) (lf 116561319460899) (lf 1044949473765949476) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 954848888546885648) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 810743594733699118) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329169461) (lf 1130534359360454692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 86866653634590) (lf 1098986069003272260) (lf 1269907)) (node (lf 2056347) (lf 918844280247222288) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 918833285265195060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529086) (lf 138005085552756) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 1044949472155336716) (lf 4630683653)) (node (lf 12416491657) (lf 954863187500105782) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 963856090620674076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 8265105225299742343240) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 6789149499130388987926) (lf 81000834017453136196747268)) (node (lf 105015240155279) (lf 116553870327843) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 9297942734051098345516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 85221547114508) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954848892909928580) (lf 112163272884240) (lf 8707908129171172032550) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 783720896249823248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 954858784151830574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 138001864065092) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777399830) (lf 94563235029036) (lf 129756331606104) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 8456355856) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 900819985864589366) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 936826796945555464) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 936849887092736014) (lf 4764803079)) (node (lf 7181033515) (lf 112155286855744) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 7379508364282998194206) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1008922871206674510) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226311) (lf 3457393) (lf 8707745990788493377558) (lf 25839664226311)) (node (lf 3691421747) (lf 1008922877850550356) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 8264961094718503436332) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449731119) (lf 114359142408212) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782145171) (lf 711654507528044572) (lf 129754184122456) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 918829986595848208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1008901980485697582) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 1130537659237564472) (lf 16577781975) (lf 16577781975))) (node (node (lf 319523) (lf 95668451000366) (lf 9003074085033454960744) (lf 319523)) (node (lf 12819292319) (lf 774704903049543708) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 918834387998048310) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 936838891573641224) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 936838892378947604) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 138549404860480) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5302231115) (lf 963857187447767070) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 137998641618964) (lf 15638257865) (lf 15638257865))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 882802294994272292) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 1135030264486920288) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 7822338316140471222316) (lf 48933972254741) (lf 48933972254741)) (node (lf 24696946792) (lf 1130531059885998102) (lf 24696946792) (lf 24696946792))) (node (node (lf 5973155863) (lf 1134996726765027356) (lf 1071957873766629432) (lf 5973155863)) (node (lf 516147) (lf 100059853537296) (lf 516147) (lf 516147)) (node (lf 778315) (lf 819754096684089396) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 108857557303323) (lf 2056315) (lf 2056315))) (node (node (lf 15369412773) (lf 878301994975412276) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 819740898383806492) (lf 1663171) (lf 1663171)) (node (lf 1843409) (lf 1135017065582231616) (lf 1843409) (lf 1843409)) (node (lf 3522845) (lf 936857583271591944) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548871) (lf 3490079) (lf 114358336815112) (lf 548871)) (node (lf 1368103) (lf 900818886352863267) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9297978754052024352796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1008918473160097856) (lf 1892581) (lf 1892581))) (node (node (lf 4899086345) (lf 3408207) (lf 1071953478270435348) (lf 4899086345)) (node (lf 130303739125901) (lf 8456265792) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 900806792127774750) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1130480481410842632) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3473789) (lf 1062946280089419812) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 138546921832515) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 963864884029276204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1130494776941264932) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038683465875464) (lf 783715955963707422) (lf 8781541999571487998020) (lf 1261038683465875464)) (node (lf 94905178124558540946620442) (lf 1008906378532012048) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 963869282075672628) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 1130534361642156102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3457325) (lf 936830095748923404) (lf 1597587)) (node (lf 11208532105) (lf 98966986276916) (lf 11208532105) (lf 11208532105)) (node (lf 47834058006599) (lf 7822338307344378200092) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 123153758814272) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740152582155) (lf 3490139) (lf 1098992668220751892) (lf 24740152582155)) (node (lf 61026049810471) (lf 954875276826345539) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 954849990877544478) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 74775045799944) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004465157) (lf 94568939094032) (lf 1071946878650351652) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 783713199668314128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 8264952088618760306734) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936101521842143284) (lf 1130511269750145062) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10478164998020038606868) (lf 1134993975838007326) (lf 114362497564742) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 109959619084304) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 954862082686828596) (lf 6510321693) (lf 6510321693)) (node (lf 2064608) (lf 138005219033176) (lf 2064608) (lf 2064608)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 5534689832924518449166) (lf 13221568645)) (node (lf 15637815433) (lf 1008913531129298998) (lf 15637815433) (lf 15637815433)) (node (lf 57729259987013) (lf 7527046288075924013086) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 954875276826361932) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3211625) (lf 114361021677590) (lf 112710479093893)) (node (lf 131404458746023) (lf 117660831105102) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879339946054) (lf 7527082324569524437036) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298226494919463764140) (lf 138000521609230) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563219) (lf 116561319460880) (lf 1071957878195994680) (lf 2080563219)) (node (lf 135802102669463) (lf 918828887084204048) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 7527172397661583638574) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 138004548419692) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14966579351) (lf 1008913530458210348) (lf 1071984268622545000) (lf 14966579351)) (node (lf 4362592311) (lf 1008923970718318608) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 1008906378532094006) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 666607517547266056) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 1071971070053826574) (lf 4764917767)) (node (lf 15772016811) (lf 116559171977280) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 810734802801426462) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 117656200593486) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794827) (lf 3178869) (lf 1062963871335940118) (lf 43432789794827)) (node (lf 12282405043) (lf 116556688949315) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 94563235004460) (lf 14430150867) (lf 14430150867)) (node (lf 110621361574202983892762670) (lf 1130533258775068692) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 819742003734659206) (lf 89620667170844) (lf 936856486981173304) (lf 819742003734659206)) (node (lf 4362543157) (lf 1135002771930857488) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 8265105211006091182126) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023669) (lf 138002669535300) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 6641611578635998052380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 100064014483510) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522835) (lf 114361021562888) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1098992667415445512) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 98961281417251) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 85767141982236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 117653516173376) (lf 1876131) (lf 1876131))) (node (node (lf 109960357789828) (lf 3391829) (lf 828743701202665492) (lf 109960357789828)) (node (lf 130304007577741) (lf 109964249645128) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 900806795349000222) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1130493675550572552) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3383707) (lf 936849888569131044) (lf 14161191059)) (node (lf 103916265447573) (lf 783712100156669968) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 7896161321232462676012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 1130511269615927332) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056277933621256) (lf 89620801388574) (lf 1044949475913433156) (lf 1261056277933621256)) (node (lf 2056381) (lf 112155286831120) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 7527172400960118521908) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 13959913560) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 6789149493632830849036) (lf 1409359877)) (node (lf 15637815463) (lf 100060054945846) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821732469624815622) (lf 954848888547295260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 918844283602698312) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626565) (lf 3408225) (lf 1098959680724205588) (lf 42332338626565)) (node (lf 11142328850567594852390) (lf 1008918477656555596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 6641611587432091074604) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 1130534357481406472) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525670547) (lf 100066497314832) (lf 7305793449980110340134) (lf 117108525670547)) (node (lf 65424767508519) (lf 900806791724777488) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 819750794927980590) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 1130533259983028262) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684861589) (lf 107212987940894) (lf 1107999870830952518) (lf 12684861589)) (node (lf 8389107765) (lf 1008918473160097808) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 98964502855732) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 1108015258624950299) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 6789077437138304417806) (lf 11074183301)) (node (lf 1044936279761125512) (lf 100066497904694) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 783713200876404766) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 9298113888429124780108) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3391851) (lf 7305739397988488773654) (lf 918820095354028164)) (node (lf 8781442908838841073806) (lf 138549404860494) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879339913230) (lf 8264952087519248678956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 1130485979774369812) (lf 7449960527) (lf 7449960527))) (node (node (lf 5838725143) (lf 123151745310736) (lf 1107994371796418630) (lf 5838725143)) (node (lf 135802505322647) (lf 1008900880973791248) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951430) (lf 900815591442022446) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162423) (lf 1130511270958104632) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15100797085) (lf 107213927465004) (lf 1108015264664830060) (lf 15100797085)) (node (lf 4228309039) (lf 123153758814224) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 8265042165009354391606) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 792716006916276232) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 9076861011850404134926) (lf 11208302727)) (node (lf 24741897609229) (lf 117658683621440) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 819741998834958366) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 9298122900026426048596) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3162487) (lf 1062931982679998486) (lf 96217938911367)) (node (lf 16308953267) (lf 1135024762163740739) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1135001672419377196) (lf 14430134419) (lf 14430134419)) (node (lf 16040935598) (lf 1130494776001740822) (lf 16040935598) (lf 16040935598))) (node (node (lf 963870386419851398) (lf 89620667285532) (lf 114361558040632) (lf 963870386419851398)) (node (lf 1515703) (lf 918833285130780688) (lf 1515703) (lf 1515703)) (node (lf 12691792317210438565960) (lf 819754092523339828) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023609) (lf 138001863344196) (lf 2023609) (lf 2023609))) (node (node (lf 10773348923200854310916) (lf 1135002771931029550) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 9297942725255005323292) (lf 1597507) (lf 1597507)) (node (lf 193520556818520) (lf 1008906380545622070) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490073) (lf 828737104132898824) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1071931485487562760) (lf 1138823)) (node (lf 12282290311) (lf 954870335466537012) (lf 12282290311) (lf 12282290311)) (node (lf 125908377247941) (lf 1134992876326354972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 963886874261880896) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3424599) (lf 936856484565254164) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1135017065582231619) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052438445024641036) (lf 9298077834343338311710) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 882790748243132424) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 936857585150640164) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 900805692213133328) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 963864886713696300) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415221) (lf 138002669273124) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221195) (lf 918823944785068062) (lf 1107999870696734788) (lf 221195)) (node (lf 1466539) (lf 123151745286160) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 8265042163909842763828) (lf 1728667) (lf 1728667)) (node (lf 139104664527037) (lf 129756331991148) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 936849886958518284) (lf 2483134469)) (node (lf 12416589989) (lf 918834384642531382) (lf 12416589989) (lf 12416589989)) (node (lf 127008023044231) (lf 9298113862040845713436) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 1135017065582280776) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3514795) (lf 6789140491931134230550) (lf 42334217805837)) (node (lf 131403519221931) (lf 112161125810252) (lf 131403519221931) (lf 131403519221931)) (node (lf 8117504253868195217548) (lf 783720898397323308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 1130504670935449612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136348821) (lf 109964249595920) (lf 114360350081062) (lf 117110136348821)) (node (lf 65425170161703) (lf 1008893184392282128) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 900815587818078254) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 101166881374235) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414155484147122316) (lf 94568939257900) (lf 1107994367903858758) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 117653516173328) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 963869284760207412) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1130537662861443182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 936838891976294414) (lf 1006706695)) (node (lf 3154485291) (lf 109955995164736) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 9297942726354516951070) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 1008918475173527628) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3375473) (lf 9076626829067826954262) (lf 1171471)) (node (lf 11879702701) (lf 13087260750) (lf 11879702701) (lf 11879702701)) (node (lf 14027423944) (lf 7527091331768779194412) (lf 14027423944) (lf 14027423944)) (node (lf 7449927727) (lf 1130504671472320532) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 8456003600) (lf 130855843790958) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 819750793317302288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 918829989951537198) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13798700558169410289718) (lf 1130531062167699512) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1835166) (lf 95668450885678) (lf 1071986461069115480) (lf 1835166)) (node (lf 8523341871) (lf 7895918118056491204636) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 7822338321638029361206) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 675614716802023432) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3539273) (lf 675621313871790100) (lf 13355835527)) (node (lf 11068316684945203691532) (lf 123156241842240) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249747592) (lf 918821190502973470) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 1008923972731666518) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95668115988618) (lf 3342711) (lf 6789149506826970382372) (lf 95668115988618)) (node (lf 31339638464533) (lf 117656200593475) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610195) (lf 9298059827641410191404) (lf 64327403610195) (lf 64327403610195)) (node (lf 202317522370664) (lf 1130512368188047382) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 5972877333) (lf 954870333855924252) (lf 1098992670636671032) (lf 5972877333)) (node (lf 499755) (lf 1008905279020367888) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 7896026217641687826484) (lf 1007709) (lf 1007709)) (node (lf 16443580601) (lf 1130538759554515012) (lf 16443580601) (lf 16443580601))) (node (node (lf 11611185285) (lf 107214061682734) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 810733700068573212) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 954873077803057216) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 882780299661443080) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 9003074032256896827400) (lf 1204363)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8265042150715703230492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1008923970718318656) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3359067) (lf 114359142121492) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 112155421147171) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1134993975838097438) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 114359612276744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3557007381) (lf 13087260707) (lf 1062963872275464228) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 963856087935844368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 7527082325669036064814) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936101522781798484) (lf 1130537657895387172) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269899) (lf 107212987547678) (lf 1107993268392230980) (lf 1269899)) (node (lf 9224227824150015983770) (lf 109956397858832) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 7822338320538517733428) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 138004279394392) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1071971069919608844) (lf 4630814725)) (node (lf 15637880997) (lf 954863182198366262) (lf 15637880997) (lf 15637880997)) (node (lf 8486466154191170060422) (lf 1134992876461064220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 9298122893429356281928) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049483) (lf 3260771) (lf 7305658333195195957270) (lf 95118293049483)) (node (lf 131403519221903) (lf 116553870327875) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 783720901618548780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 76974069055500) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087519248530) (lf 5234778128) (lf 9076861025044543668262) (lf 954862087519248530)) (node (lf 93696104703966975552176150) (lf 810742494416699408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 963865983540789294) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 138001998282822) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 107213927071788) (lf 130855843250264) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 963886874261880848) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 918834384642506806) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 5534689829625983565832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 828740402667782158) (lf 1543626759)) (node (lf 11745468587) (lf 5235015715) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 7527082316872943042590) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 1135023662652096590) (lf 7986798663) (lf 7986798663))) (node (node (lf 43431850270727) (lf 3482023) (lf 936857584211116054) (lf 43431850270727)) (node (lf 7717953587) (lf 1135023665269669972) (lf 7717953587) (lf 7717953587)) (node (lf 1728595) (lf 9297978762848117375020) (lf 1728595) (lf 1728595)) (node (lf 69826438324271) (lf 138002669142036) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488007) (lf 783715955829489692) (lf 130853695766616) (lf 100615985488007)) (node (lf 1515577) (lf 95662746484752) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1135002771931119662) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 1130538758749208632) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 95662746656814) (lf 9076861061328427384936) (lf 1351843)) (node (lf 12819226783) (lf 7895981168451274506268) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 954863182198456374) (lf 15101321431) (lf 15101321431)) (node (lf 3490065) (lf 8707601867903835865096) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3457357) (lf 936839991890591764) (lf 1122313)) (node (lf 11068532865973856010252) (lf 138546787147840) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7181279307) (lf 1008893184392560670) (lf 7181279307) (lf 7181279307)) (node (lf 1908967) (lf 137999849668635) (lf 1908967) (lf 1908967))) (node (node (lf 149534722342924) (lf 3375485) (lf 891809494249029668) (lf 149534722342924)) (node (lf 93089501971846011145191444) (lf 123156242088032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 7896125292435443646508) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 1130533258909286422) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825377289) (lf 1135014318951071772) (lf 9076861034940148318264) (lf 3825377289)) (node (lf 516139) (lf 918834384642424848) (lf 516139) (lf 516139)) (node (lf 778267) (lf 900818886352961588) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 108862053744710) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 98960341893155) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 7379517370382741323804) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 109959619084352) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 891787498916200456) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 548883) (lf 3522847) (lf 1044949471886901256) (lf 548883)) (node (lf 10847144912193109418018) (lf 900818886352986164) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 819740902544556060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1135019264605519936) (lf 1925349) (lf 1925349))) (node (node (lf 9740205138888510980100) (lf 3457359) (lf 7231952420594004721684) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 13087260736) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 7822320294045380313118) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133265261412394) (lf 1130481580922486792) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 1071953479344177188) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 138551552360572) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 1008900880974069804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 96768030367780) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056275651919880) (lf 810737553727979550) (lf 9002902928456405270596) (lf 1261056275651919880)) (node (lf 1564861) (lf 1135007169977434128) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1008905279020466228) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1130537660177088582) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 936831195260567564) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 98964502765620) (lf 15637733541) (lf 15637733541)) (node (lf 56630151012359) (lf 7896125283639350624284) (lf 56630151012359) (lf 56630151012359)) (node (lf 7047258181) (lf 138546921832512) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626571) (lf 3539291) (lf 1107999867475509268) (lf 42332338626571)) (node (lf 34637770711055) (lf 954875284275494988) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 9298122870339612098590) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 137997836812296) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801187861) (lf 95668450738192) (lf 9076861023945032040484) (lf 46732801187861)) (node (lf 1499191) (lf 810734797835190288) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 810743598894448686) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 1130512369261789222) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164998020038606860) (lf 1135014319085289502) (lf 1044949476047650886) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 112155421147152) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 963869282075787316) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1130533264412213352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 6789068429939049660430) (lf 10000375941)) (node (lf 828759099600830600) (lf 1135007172595253302) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 7895981169550786134046) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 963882476215320652) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3260777) (lf 96767090294806) (lf 112711552835717)) (node (lf 131403384938639) (lf 123156241842254) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 810742496161595436) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135037413527748780) (lf 1130511268139532302) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3691175955) (lf 117658683621392) (lf 114362364067908) (lf 3691175955)) (node (lf 100617327796375) (lf 94563234840592) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 900815588220796974) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 138004682637422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12819095695) (lf 1135001675037114412) (lf 1099005866386817128) (lf 12819095695)) (node (lf 4362592303) (lf 1135024762163740688) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1135007169977516086) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 8707529810309797806088) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 1107999867072856078) (lf 4765048839)) (node (lf 15771984011) (lf 116553870237760) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 819741997895434270) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 123153758814286) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3195253) (lf 1071971070590697494) (lf 43433863667727)) (node (lf 12148170899) (lf 116561319805012) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 954857684640202796) (lf 16309199059) (lf 16309199059)) (node (lf 16040935654) (lf 1130537656821645332) (lf 16040935654) (lf 16040935654))) (node (node (lf 963857191810515078) (lf 85766403784732) (lf 882806687940509752) (lf 963857191810515078)) (node (lf 1405158271937331252) (lf 95665967710224) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510288981) (lf 963865986225324078) (lf 6510288981) (lf 6510288981)) (node (lf 16577896681) (lf 107758045659163) (lf 16577896681) (lf 16577896681))) (node (node (lf 29140078338053) (lf 1008901980485607470) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028284) (lf 783712101364776988) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 9298113876334496874550) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178773) (lf 96766150770696) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1107999866670202888) (lf 1204357)) (node (lf 12282355879) (lf 98961281540148) (lf 12282355879) (lf 12282355879)) (node (lf 125908377215173) (lf 954848888547180572) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 123151745400896) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3424597) (lf 8560117993903508357140) (lf 1138699)) (node (lf 103915460010125) (lf 954873085252239432) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 918821190637289502) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1130494775062216712) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3408255) (lf 7305793448880598712356) (lf 12013723795)) (node (lf 101716973625493) (lf 810733698323546128) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 954857687458938924) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 891802896575283236) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 86865915412510) (lf 1062963874422947908) (lf 237595)) (node (lf 1564851) (lf 5235015696) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 900818886755680308) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 16846028888) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 828759097855115276) (lf 2483101701)) (node (lf 12416508041) (lf 900819985864613942) (lf 12416508041) (lf 12416508041)) (node (lf 127008023060679) (lf 963856087936253980) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 954873077803106376) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3440993) (lf 8707908119275567382548) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 1008918473160097859) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 6715398563727063498796) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1130537656016338952) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283283) (lf 100060054863888) (lf 882796792335859750) (lf 117110136283283)) (node (lf 65424767508503) (lf 918821190502694928) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 7896026214343152943150) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 1130534359494672422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14832345237) (lf 810742501865848876) (lf 1044943972181147718) (lf 14832345237)) (node (lf 4094009373) (lf 1135019264605519888) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 9298113875234985246772) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 1108015261108060268) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 936831195394785294) (lf 13221666949)) (node (lf 1044936280432230536) (lf 100064014393398) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333745221) (lf 7379481342685233922078) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 954875279644983372) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3195245) (lf 936849887629606934) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 138546787237955) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 9297969755648862617644) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449960495) (lf 1130493676355878932) (lf 7449960495) (lf 7449960495))) (node (node (lf 3691175943) (lf 123158389325840) (lf 13960085592) (lf 3691175943)) (node (lf 135801968320663) (lf 1135001672419213328) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 918829986730311726) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 1130512370469748792) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1294492) (lf 810743601377476654) (lf 1099009164921700462) (lf 1294492)) (node (lf 4228309023) (lf 138546921832464) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 9298059833138968330294) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 6789077433839769534472) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 792716007721582612) (lf 13355786375)) (node (lf 59926403964965) (lf 117653516083264) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044949476249747652) (lf 9297978755151535980574) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 963886876946251860) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 3211639) (lf 8707908120375079010326) (lf 783713206178758790)) (node (lf 16308920467) (lf 1135024766928781398) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 94566456229932) (lf 16309182611) (lf 16309182611)) (node (lf 16040902830) (lf 138000521674774) (lf 16040902830) (lf 16040902830))) (node (node (lf 7896026205551422750854) (lf 85767142006812) (lf 1044949475108126776) (lf 7896026205551422750854)) (node (lf 1515701) (lf 98961281417232) (lf 1515701) (lf 1515701)) (node (lf 778333) (lf 7379517383576880857140) (lf 778333) (lf 778333)) (node (lf 16577798329) (lf 1130531062973005892) (lf 16577798329) (lf 16577798329))) (node (node (lf 10773348927598900822020) (lf 1135014320159031342) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 783712105525526556) (lf 565315) (lf 565315)) (node (lf 193520556802136) (lf 1135007170112225334) (lf 193520556802136) (lf 193520556802136)) (node (lf 3522841) (lf 8781478916191355863048) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1098953083654438920) (lf 1204359)) (node (lf 15503646887) (lf 963869287243235380) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 85770363207708) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1008922871206674496) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3490135) (lf 882786896731209748) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 1135017070347386952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 918821193858514974) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501035) (lf 1130511267736879112) (lf 8389501035) (lf 8389501035))) (node (node (lf 1220629) (lf 3539327) (lf 891802892078989348) (lf 1220629)) (node (lf 134702859460757) (lf 918820090991050768) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 1008900882987483180) (lf 121510330671253) (lf 121510330671253)) (node (lf 64329148440629) (lf 137999715860516) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1286299) (lf 918841536971112478) (lf 1044942872669519940) (lf 1286299)) (node (lf 2056371) (lf 138546787123216) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 9298059832039456702516) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 130855843618926) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 936857583540027404) (lf 4630618117)) (node (lf 11879620745) (lf 100066497511478) (lf 11879620745) (lf 11879620745)) (node (lf 1035945575462789314) (lf 954848891365916700) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 109959619133512) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 936838892513165334) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 112158642372675) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 7895990184446622285868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 1130512367516958732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283269) (lf 112155286593552) (lf 1071971071664439334) (lf 117110136283269)) (node (lf 65424633159703) (lf 1134993975837704208) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 918829986595995694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547861) (lf 101166881923128) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 94562496806956) (lf 9076861042636729712710) (lf 1302559)) (node (lf 12685058205) (lf 123151745400848) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 1008905281033994292) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 1130538762373087342) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 114361021612046) (lf 1543577607)) (node (lf 3020251147) (lf 109964249595968) (lf 3020251147) (lf 3020251147)) (node (lf 12101460469257547055112) (lf 783713205037154334) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986864231) (lf 1135019264740130892) (lf 7986864231) (lf 7986864231))) (node (node (lf 25839664226315) (lf 3408241) (lf 936856484699471894) (lf 25839664226315)) (node (lf 11879694508) (lf 963886881576763476) (lf 11879694508) (lf 11879694508)) (node (lf 15034097868) (lf 819749695416352812) (lf 15034097868) (lf 15034097868)) (node (lf 8523735119) (lf 1130511268542185492) (lf 8523735119) (lf 8523735119))) (node (node (lf 100615985488019) (lf 10939777040) (lf 134154378674292) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 95661806960656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 954858784151945262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 1130533261190987832) (lf 16577880279) (lf 16577880279))) (node (node (lf 1835164) (lf 95662008434734) (lf 1099008059235991640) (lf 1835164)) (node (lf 8523341855) (lf 774704902110019612) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 7896125297933001785398) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 8707538817509052563464) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 9002686729286012026900) (lf 11208417415)) (node (lf 11068532865973856059428) (lf 123151745310784) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249731208) (lf 86866653610014) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 1135024762298269782) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988614) (lf 3449251) (lf 936839992964333604) (lf 95668115988614)) (node (lf 64325255864357) (lf 117660831432790) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 900814491930394668) (lf 64327135158341) (lf 64327135158341)) (node (lf 24696963180) (lf 138002669158422) (lf 24696963180) (lf 24696963180))) (node (node (lf 3825393673) (lf 963859940924637212) (lf 1107999869891428408) (lf 3825393673)) (node (lf 499739) (lf 1135006070465789968) (lf 499739) (lf 499739)) (node (lf 761883) (lf 8264961099116549947444) (lf 761883) (lf 761883)) (node (lf 1908921) (lf 114362498113606) (lf 1908921) (lf 1908921))) (node (node (lf 15369347237) (lf 819754099167117364) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 9297969746852769595420) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 963880277192015936) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 8560172030501967134728) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 9076861008551869251592) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1135006073083625524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 9298059818845317169180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1135024762163740736) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 1044949472692207636) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 112155421147203) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 86869874950174) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501029) (lf 138002669043720) (lf 8389501029) (lf 8389501029))) (node (node (lf 5704491029) (lf 89620666875920) (lf 1071971071530221604) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 1134992876326060048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 810743595673223214) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798452) (lf 1130538757407031332) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1286173) (lf 954852741804097566) (lf 8707908145663846449220) (lf 1286173)) (node (lf 1548349) (lf 954873077803057168) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 7896125296833490157620) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 138004547862616) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1107999866938638348) (lf 9463472261)) (node (lf 15637717129) (lf 963870386754863158) (lf 15637717129) (lf 15637717129)) (node (lf 1035945575395639430) (lf 6420241643651337650206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 963880279876485192) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093899) (lf 3309923) (lf 936839992024809494) (lf 112710479093899)) (node (lf 96218744414351) (lf 116561319460942) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 6715425585324827770924) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 137998105247756) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954862087049461892) (lf 5235040272) (lf 882806693846089784) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 819749693805658128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 1008901980485582894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664330421) (lf 16846028976) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572064459407374) (lf 954857684640227372) (lf 134154378182744) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 1008922871206674448) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 100060793143350) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 792714907404632072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 936857583674245134) (lf 2617368583)) (node (lf 11611234443) (lf 10939383872) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 810734799580200990) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 116556688949326) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3506545) (lf 891795195497594902) (lf 25840603766799)) (node (lf 3691405331) (lf 1135023662652096579) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 819749698637578284) (lf 5839167571) (lf 5839167571)) (node (lf 61030076637231) (lf 81372115566612) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118208171532423) (lf 810737553593761820) (lf 135251742343256) (lf 118208171532423)) (node (lf 35737953558581) (lf 954858784151683088) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 95665967972398) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 891820488761327684) (lf 16577650871) (lf 16577650871))) (node (node (lf 1368227) (lf 107214061289518) (lf 9076870070726705397868) (lf 1368227)) (node (lf 105015575691422) (lf 8264916049926136627228) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321375) (lf 963870381587415094) (lf 15101321375) (lf 15101321375)) (node (lf 3522833) (lf 7305658325498614562824) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1140924423) (lf 3490125) (lf 828759098391986196) (lf 1140924423)) (node (lf 97318390292621) (lf 138551552344128) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996939) (lf 1134993975837982750) (lf 5167996939) (lf 5167996939)) (node (lf 15638241481) (lf 138004682096667) (lf 15638241481) (lf 15638241481))) (node (node (lf 149534722342920) (lf 3391869) (lf 114361021792292) (lf 149534722342920)) (node (lf 93091568025198314593337380) (lf 123153758814275) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 9298077842039919706156) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 1130534358420930582) (lf 7852679251) (lf 7852679251))) (node (node (lf 5972860937) (lf 89620667678748) (lf 936857587298123844) (lf 5972860937)) (node (lf 516123) (lf 100060793061392) (lf 516123) (lf 516123)) (node (lf 680011) (lf 918833285130879028) (lf 680011) (lf 680011)) (node (lf 1040507) (lf 138001997561926) (lf 1040507) (lf 1040507))) (node (node (lf 125906229502117) (lf 98966985769012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 7527091322972686172188) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 112155421147200) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 8560181037701221892104) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p36110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1412453758a22166a10fc3db07ba087a9b9c3f70c92080c0958135004e02fc210537187b20d429b7c10902cd4db68b791730de645c29b5c0e30db641929b4d1bd23721bcc8dd5219855e1dfc90c5367861604e29b2c64124d507b60ec803504e607b29b1c109027d4d8609a831ea6bf0254067535da2a645543799150a6b719c410f535981e6097c04a829ca6af0fdc2d985b508414d562f0854ca6a70cec9a8c911107b23dc41e534f812a03329a6c4e70e214d2e38e88c511cf23ec4735349812a03c29a3c30702714d160f0825f004d4d0e196820aa683006430f533f8cc24cf61f8842aa6770fc4033842ca673203c474c8d311d14cde172839ca66b013c09d533383be19b430f5331a43a1f0a997d21d11854bb600b92eca65b3d6c17a8ee6911f23dc44752118efa4842995c045083d4ca630f87870e16166a993c1d9006a18a40f85325870a212c486884291ff23fc3dbc7b7115a17a2991c3a70f1910161f78404a04700d401e9022a64323e4430531f83b207b23c6c77d0f194c76035808c901b1df41d6878c8e0f1e1c38347cf8f9e203298dc28107391c1e383859aa6330bd4314803903dd4c5e313844f0cf14c56084813a81a70f7437640d181a200340695307a60e17a2989c5bb081212d2988c191079e052c0dd530f83220f4c07381bca5c30f1c970472d8e7a1cb430f530d87621aac3c8530b874e168c2e493098bd64c1e1f3849b916622d44294497892e15cc24d53058b3e15942f253038f0a16f43998796a60316b43529210a5ff14ec0a0c7b9100104f609e800f02811eb6027841a8f5700243d687aaa5fb1a3c245443f80f210fa97dc5eb0f3e4be690088aa8fd723dc3f5443f87f2152c337843ea5ef18ec20c52f58c5207b228ac50f0a2a166a979c7550bfa19e2978c1c125df059c976c01d01e14ae60ea85b9039d0016002800125714bae176839ca5d316ec25c52e78e761de2972c2e506a54b8e027813ea5c30e9c1f352df809e4b7628c813ea5b723e44614897832e225a96cc10902d54b5e2fd81d4a5ab0e8c8fb484191a62102969c4e50b354b4632084ad084123ae966867891a3230c47c88d08f631ec447552cf8a86166a966c80b11894b2e22d92b0a5931924028841ca58f22a442e52c583820594961c01d01dd202e47d880aa583070407a52bf88c24af633392b0a577042c1ce521b809a0c6409f48138382486a3dac7b51025027e0ce809ea573189c33c926f080d4ade469889aa56b026c07848978b360e340da47fd912e1ff221cc3f908714ace9488472a5630fe421d52a387f24a8a957c1f5004d4a6694c87fca55b131c955c7bb10054aa632186c0a43703c400e8164910f486c44352a78d121b9a952c65124e14a8e339843aa543077c10f529f8212059294ec25d05aa0b3a94dc19f03ad220e4419299921a22aa94bc133025a009a94ac5bb0a394a4e337929187f210fa947d27f0bd54a361fc8673087d4a2e0ef8673043d4a262da84cf09694a1e34a86f68f9f23c43e752738c4e49ca942c90d11051fa646987e8906f16d425a47bf8f7e20da941c8fb10b5224e4868892a5031fcc45647bb8f76221a411c901104549fe90788ac912f243447e4895916a225a3dcc7b9112949f644b88b5107d49ee42e88a9102149e634a86faa4ef1a0c23b5275906a23dc3fa52738c5a1bea938c0050002189c202867924df216c47d88c4a4db0f2c1ea8d34a4d71a2435f526992161bda933c83511ee240a932c25d0595498e30886170dcd498630286070dcd497e3fc89069217242c48688d4a4bb04dc20b8524a4b748c435389050dee236e3dd88daa4630ebc91852598efe175c36b8798a4af0d6c92ac39505a5494e0f081e30739493e3bf85d707961b5c92783e4a4a3097414d51f78efe47da927d1f30f3d47de36b91f6a49b121c2cd524b8f0a0ef435d8796a4431df4910524980e203c2911c3c52445491e3dd87db01f9491642687f392021fca921d1fd07c51f7642980fd0f7b1ef43ee524183e60ed414a4cf5874e0e8c67a523f860248f64268833920220ca91dc3fb07fa166a91cc4df0a7548de08b87130a3d48d603c843aa4671a9c13d52318b621a9c3c8522f85ca48a2916c3a7074a307a915c0e10bb2482a914c25d076a0e72913c18f0b620692912c117031147f6907884c8f831df41d886a70dee235446b87c10f6e220c47f87910ade47f2911c2db067548862d8878ea43f191420f521d91f22052377d1f307d11bb6376860f0ddd481663980f781c2481207ac0f5002a03da45cc91707c621563df8854905f1efc41747a98f5222e43015219a4321e7a90dc8dd12254866489882b91ba20aa90bc6db04aa1bdc15788d51053243441452158212009a909c4e50a3d484637b879111ae483e48088fea41b01a407852058efe4812905c19107920f9c0de92099096481e48687fca40b17640c886d707ae1e7c0de9203922a201645a8804a403243448551ff81420a6a8fec573099547ee1da8296a3f3180c46188f9117147de1e585d70f3e47d61f391f39216243442551f1878e47be1d2818f07ce02bc42981a70ff31ef43fc51ed831e02bc0d391eb81fa47a63f989010fad0fae2e585ea87d30fac1b883e8a3cf063c2d283a5034947960c885cf079206ea2f7c485096517b62f7856f0bd9478e1b183c507d1) (ReplayFast.packedGroup 6 0x107c88c90ff10c241ec0c082412219218620f8861216e01ac87f8525222a446422493f91e2a3c4c0208109278a188431286230c4e448488e91110a3204fc189830b062e44349ef9123069a0e74140868d0e6a1afa1a6c34d038605929e2c861216e042420f806b0a4a445488c844927f24b6e32993c525b64dea430c525222a446422493f902f621849ec910d0c4a448c3b49120a75319049eb486183b6194c1f8937b118623e440a88612752082a917c3d9245d503e9fd9110a7f343dc9c9841ea79f04249e753c583b60fc440a886104164f1421653cf869e05aa9e6c04126394eae24384b8a72708ac87f538d883e4d1e022932b80d20232978c00d01e54b4601d931724de4b7a7edd34311eb4cbc33c489b80d64bc220fcfdb0a4a107c22a9118911b140c3e3c8ad08572404446441f9fb64cac87b80590a4a4cac87b8655083e0fe4215852722323f6ca09907b279a42dc2a1854b0a9201e489188f5064e4a7c9a3911125a2231c46488d31152226c3e381c120aa4e349d881ab09e6075c2f1856ca68f14941f7862700624c5c46288c911f622a442d87c70382101c82a84f3281d4cae995822921fd4b7e1f786272725107e215852722323f6c2928677222a11d41f8865300b610b443488a911924a340bf912120f64dec98b862122220fdc027841ea5a3013c2928f151e2619e49cf86210c4a4474890851908424b449e7442ba23243fc7ed852526564fe421591230ca24d1c08493ab00f208a496c90f7064e076c02c820b103e212446592dea7574d1c292842b224619449fc932b22323f6c33b911508ea016c9d7852b10d22a44454836d11924b6498b8679251a002c8888621083e44829a3cfdb27564462215d3f9265643fc7ed8f151e260d14a09907b02124b640b480150016014c03c807700e2070c88a90f720aa10ac9c681ab268e4eb40655413a23205fc7ed5411a48a0f82a02c3f128094dd60d581d68a2f145c9ba53e383b60aa410453c787de101a9d9c1db041521ae0ed865527c51f260ed93f105524eca215c1db0a4a194c1f887c90f8e2124454886b11962074215820905424e7c88e86db223e19a49e3540fa7624e36815938d26b703e404352f380ee077c1a7935a91eb19540ed820b103e212446588f525e550360d58138a5bf4c5c33c91110c4a448418992dea80b14b421654038132166a9d3c07525211ede3db888ca51b18949bd52358d16166a88dc07b25191496a0185250882446c33383f9246a4e9c88d877522421dbc89186fd280a197c88c81db00c614bc19b875511e6234c40d820aa7ab151c9ea540b903e180c42488c0a46b48d485b540987f201e42a5843ca80b446ca01866707f21494220940521ed501e2dd851ea74f500c88d86670a4a11041fc93a700de10ea20fc519083d4e9e8868fdb28064e9ca0353ed80b2197c9f65407a806149422092bd2235501603d843aa5f7173497d48cf91f6233aa01d1150a4a446c88c844b1fb6091487f54018c62140439153ff8382059a9fed3ef20f54fee022808c908724344218384a7f342dc9e6d3cd1fb54fde340861ea7d712349ee4525a23614943bb93eaa7eb0ed419153f3819204ea9f5d10d265601ac9f590b6a65744349958fdaa7e31964261933ca7df0104046531b8d060232292d31b1fb6446c292846587f2199c232843aa7db4d0c37e88bb8eaa22ec40f53bf8ebe0d5a292d31b1fb6446c3bb93be8a4314842c28524a77f445411990f7221a44649df93df80ce4f7a9f5c17b22314fa63af855290cb0fdc20f47d38fa621929f3c5910b1a15329f2c03f01194f8e195820aa7af0fdc02593d6a7c30c34183839ca7bf4ebc9d1934383b64d0a9eec1ab01994f6e0d581cea7b30fc419b938b276a4e8e9d18868a7af12c420e44af895e128c2cd53d58a82166a9e9c2a101e54f460d5804701994f3e250859aa787016c9d7531ba786446a45dc84911e9217647d88bb0c051e5635e86c10f2a4c6a3d8c7b110b923b647c88eca78744640c193c284ff02540794097808e06ac04b827f01954f360bc9118a797076c02c93438cbe4d0a9e4c3ef0062101a9e3c6890dd54f16293832702d54f0e3bb910ca78315242cd53bf8ed6448a9dec7f30ffd4eee132839ca77300c49cb53b783b6197c19b820aa76b076c330820aa76721a49d18208a76306ac0239314a75f0fc432e852b08594eb6145827f07394eae0bf907aa753054421653a780f205dc85b53a5862604fa9d1c8a910394e8614684b1019d4e7e3118678a73b19a43b186170de14e6e33c9399a642230a9cbc3ef0c6213e4203532b830644622aac3f908be4caa2a9c5530b161552951c07b25454e5627285508e0b1c14322861ea72713ec203521f87ee487a9c8c04703564d3a9c7c33727014e36017802b20554e2e32e853508594e26023801d012e4d1c1ce538791521f1a1acc66f00de10f21abc357071e0d6298cc1d926314e060ed938091e30a84376481981d220643e9c8f10fa54e16007800b02c94e0e0058166a7031954031820a886f0fe421b48ef80ea10ea192c1f9026e0c86192838906411d4e3018753117623ec477416d874e0e841d18cce82d305b400b8168a6ff0f242e793068d8f042409c46c38d8e181c361537d899e16d425e482591ba2092413c857104d4dee3298678a6f319241015377869e)) (q (ReplayFast.packedGroup 6 0xa62a0fc635263e49ec9e3415382a65092232c06f08c9204632a88ea82a709048be8153102242c4122823723ba449c32a93190c5223aa0a9c44102a641b402f88112162476412291dd089219548db806f048208dc8be91272632202490e8209055244748ef4811902247629a3c32b04152046020815320da2044878806b02124d1c8db8061011a1104122822b046e477489e91270c524b6a9a3c06b28420232408c24102f645f20a9c24523ba4d1c8d18153089e47620a9d347234608dc893824523ba09048be8153008220429a3c237224e09148ee8629284609048be822b227a01a49a3844108be46dca0f80670416230c19593d321e2007496d54238caa50920a9c069011a091411591dd227a054c32a801d283e230c9e991b72843118c8e64153a39a5084821822b046e449c01a8629227a1954034808d08c646dc033942302a64b6c8784811a1624c6440892c710ae4762a13c01d027d50868e68069007e023404a80692842477c327844108c646dca1193d3284b08ac89e54239186507aa10c2bd01e5507e11b941da24e18a433c44bd8caa082225bc4b70b0e12f20a9c66100ce076c1f8921d26424f4c88a842d011e054c00453d38cc2019c90e93d30411506e1ed8354a8331d8c277870d022950160329404a82f17a43f288aca82b0b9418d541383560c82a07c2650c3d50262978754a7fb1cec39c8420a7e30d0c0b453ed8a3210829ecc60f0d794f3e39d851aa78b178c0ea53c3a4c61d8a9dac7f323cd4e6e035936ea72719ac948486b80c621aa9c6c5b30a394e2e3b6910aa713194c99e862727354de63138678a6e70c9c10553678b6a12ca9a6c8c50cf14cfe313820aa61f189433c530d8c624f1a980d1010a5e442a97ec04525ef18ec20e52f585ca0c7296fc04500de023287bc32b21ed4b461738114a59316ec962c51d0b2212d2952c519243d4a2e03784389e23121c04f4f0f9e1e3c442cd525787b2495a58ac1cd1629497690381baa4b7194c99e50f7a1ee492e9d19114a467190420e52318ce610f2911c66708791e5631f8794a44306749c451ed83ba4dca7edc77d260124363be925a92030ebc8f648fb808e4f1247cc6551fb51f2632c87c891ef01c4962481380e2204a479c44f2549238e1d892328a4b0fdc29248dd80ee4f3a469c4492519233619693ec8e0b0fdc38248c180ce4f6245fc3f1271522f60859366916b076497a48b38efa4c32454c5bb24b906960c781a4837306440dc41bd832206f20f5c1d903d507c60ec81f083df07640f741a7831e069a0d4c18f035106860c781a08347063c0d1440387de100a453c35f244506fe0c881be837706440dd420d83b60832216c3f1085908260ed8208840f076c103479b8efe1e6a3d0c77f0f411e763bf879c8f331dfc3cc48a58efa48c23c7c77d0f1d1e463be87908f3f1dfc3cf4857889e4b7a083c857020d201e42b88068ff7215c3fd47ef90ae1fba3efc8570fbd211645a8844911322d4459487f916a2222424c8b510fd1fb645a87ec8f6721243d944839152120a3d7c8a90f5d21a6454886890fb237443e487391ba21ca3edc8dd0fb51c0e47b87028fc323dc3f0487191ee21c241ac8f710691a1e48086868fcb24043f247e392021f8a3d3c9010f4d21ee480887a908f24344234839921a20e2451c8d311e51f3647d87cc801323e4004470391c61c0a343c8cd0d0d180e4608602914322fc301489f917a180a2c0c8a70b012276450858090ef228c2c04847913a1602422c8a50b011f9644f8580890721dc2414385908e0e123f1c8450709041e3f281068fc31f8c08347a78fc2041a004c7a700111ebe3d780088f671ecc00451238c2e1afa88fc66b086d446603093f0a22b019c9da435987f20d62888c44b278523be1fc88ee843f077c10f510d83ba4de2317c787269907b631781eca1ef019c99f50238072408a85bc3fb25f941ee2ec930e8f5b0fdc3d6505587ee4bda08ac19b02291c463c3871084d30784134448b87f6122a0dac1970369080e0ee820288370fdc20d442187ee1082349c7890d2510f61fc843c85e3078c17844f187fa13c20e5c19903951e5e3c28796a0570ecc910441d87ee107220cc3f70831232e337940890c301ec945485b87ee4b2240fc5c124951496254841c883f0e541c88352880f101c88a886100ce43dc0309055083e42dc0358525102620560b0820f01e9149620f8407222a21840309055113642da214c65307e24e6c214443b89ca1532203c41f2726149420f840708be444488c90f70caa4c5c46188f9102a10ec815910c8877149420f845f2222189c220865503b642dc21f9123065a3f6c103805f05424b0482a4407a1ee0fe420f90b700d610ec30a866b2232447c465910d0a4a19541fc841f216e01ac40f9055271a4444227931725a2231483d88fb0082042442d8407004d232e20f90b700d606049fe481f883e42dc292865503b601ac02f82a90412207c42488cb262e503a9d2c44f25a1448639987a4841719540ed88f504150a7e185839c85330a641c5829ea1ff117c95850b7883e42dc815c24121fd101e20f80410a4a189c1f7801d012a40ac01b8407272e13cc9d29120a7f319bc95850b7a23242dc0bd910ca7af01bc95852df80764b7a9e2c1ab02720074065511d8cd64ac278ac6890d793c4e0db81d490c3) (q (ReplayFast.packedGroup 6 0x4732a37c88f0a0d51b610d9370a8d71ebc450546987961e72a33c6890c7e1af2961c5d7258551961d6871b0f1d518e44a853aa8c31b647ed545f83e60b9c18d545d8bb20f5c961545b83e60c6aa2bc6d90f3d510e172831ea883163425c543f8c822192422c845120d50e63a1814306ad50d610a8350a86747f43c8527da4fa0cea9ffc6d723994f762c884b8a787212424953ad86764d469a8879ca6f311ec249490b92161bd285ec3ad217a1e3a1efc3df27594dd641e8800a61b191420e52dda4021e7a96bc7fb11214b0e36b879ea57f0ecc2d886950f214a960f9831ca4d313942a752678e260c7a90ac47b0995478608b8320a3bb1b648e651d980f24a7a8e6d2690f3d46de33493c2a3470f5c3ce917da40606f28b0c66f086d44f644384c4a24f1b8c3cf50f1823a069285ed267060141b63cf88870995410e1ca8296835302840d4501f89ba1f927efc74f0f393f2e7d98494905f20bc4454fb390fa1fda44ac89512293ec633793d6909321244834fad8916166a47dc90510fa1262408c04f24651f360a1874306a91f1610782c88f8701e421c45298fb6200a02bc0570a52019c0328fca8a53015c7ef80631fa1015e02b805900b642f216fc03d289e49ec9cb42a780e24852151c661041105be08582f082a7070403892c302dd025e03893fe80ab025c02a8153203e458415e80f5038250ca05cc075223902de280930c80ab02e40a9901f20da015405b91a300620a8c0439387119214a4153937923b90a9e0a9901f20da015405c80b7234600c41518087054e1f1494182de8a530a9c05c8153203e41b402a80b7234600c415180870f8a4a0c47d913d0caa477416fc153203e00c43ba91d9272e4782153c8fb227a0b7c15386610caa46dc8ee8079257d0a9e05c8153203e41b402a80b7234600c41518087270e23243e1921d0f8a202c47d913d0412458415091d9070a47741539438870b195498b42df9f6645f2153c0b7234618d4313912723ba08e48b042a3a39a17ec0a9901f20da03e4821937527b902e60a9901f016e510c8d140b7a3b202dc82182a301724772151c0b720864f7447d913d02a6407c22a82a322c247340d584a901a209ac1439127005e204445a42a3816e410c9ee804f0c4218a4312912723c20c6428c82030842032409e40b9a8ae473205bd3dd009e23ec89e906d02a6407c05b91dd0caa02e495291e10c4a476422a92d6817323ec89e8153203e02dc8ee865520da110491087c3243a01549d9938711920a8c05c917c854723ec89e865527ba013c19590f10cf204243148625224e478418c92dc817323ec89e8153203e41b405b91dd0caa48848b09387119250d433c40b7816e119c8e640b7a7ba47640a9901f287e46dc22588fb227a19841f8863b20da03e4048802b009e045c0ed80551f5a3ec420e848d24421f143e187cd0f56487499080b9016e082488a9405085a0ebc15182a705be14a43f08384a87f11748ec8153203e4af403c817921e150f642583e6a8730b5c11c826b263e449aa1ac629046a449a7d7c6491f5d1c2638482f091f723ec8b0541d8a924a429f5c64900a210829adc099216d477e42683e4a16309a41ce4fb3a1e2054c0bb901e91f708a48be8153287e407a04bc8fb012e41b247dd1cd286a3ecc8784097a882477485891270c5223ec04b904323be193c0a9901f25af215c910c02b00aa4d6a858d43521e2054c80f91df244244f402c88fb012e410c998906d21621f0c90e944123ba12f415092c0a44308848b050b1a86a43c40a9901f2162016402a913d20da054c80f91d9030645f41a18812a16350d487888fb02a6407c04b90430056021c07c91cd20da3ece0e092d69f5f014443248fba88247740a988fb203d025ea2091dd02a6407c04b88fb88aa476242bd387119219e204bd1cd2882477404b91270c52507442b91b702a6407ca1a90f111f64fac8d1943d008e06ac9d886c709e60bcca1493c691f718341fc8153203e3ecc03c91d902fe060c858917d008e06ac0848139004e073c18681c32441025e0a9901f287a45847d98faf050e06ac04b88fb062a0c24a1c839d21e2070c0e7543b855212f2a0ec857236e054c80f802f0062449c8d18649239a4fae22d852490af215c02393dda87642c242bc153203e016c8ef944123ba193c42b906d0f92446489e886911924584110941c90af02540a9901f10ae00c401691a321624f7425491cc90af02540a9901f10ae468c8e684a927ba50f242bc09523b251048ee862723be193ca2c8857080a4fac8585459a506231498b54578c76119c2925455809e4a92292c04b0a4921de43e8876a86f18eca1b544f85ee513aa29c0792579514631a8404a663196c01580f92661513e31981eea89b1214349544b85ca0d52a24c441283d511e0d580caa883054c80f8777288151160e0807126914cc6154808726620822a21c45123b150ee0a9943b203d51068be943f83064762a19d43321e150f6858943b82fe4762a1cc153203e05dc0b8917d061e42c295fd2bf239950de22e841ca86b054c80f943382f247623e5c0090f9602e2a18c06306564ecaa17c88f11394b3601e844503de4b349bd542d85ca0f641aa542b8c0a4ac2a12c03d0c6a509417a942990be1ed40f7415382a64582a12c4fb278d4f062a193c0a847010c04654218086) (ReplayFast.packedGroup 6 0x574617295cf841e0d4a3f6c7ed10a5336e1b18cdaab9b07cc19055cb876a04d42df81b505260c82ae4c2e7004d571e31f86370ef1562e2dd84092b16146a416d07b07a620b2a81c3b10b62540cac155c58b8606d2ae1c21101da0b323dec7bd10a509a6242848704d157060258476a81f494ca07839c9a630f1c69855bfab0656f692283e89a630f1469855bb85d20e72adcc0df037955deabb8322ab6f0e7492982610c3d56d6a839310ab67012c21055b1803a05aaad7c70b0c3d56b625584d6ab5711dc237806f252112ce20484b2ab5303842ec81bcab1316ecac455a782860612ad2c1350369568e1d3948aab431cecabf559f816651d2a26c2612899567681581170e261482acdc5d5037956661e481bcab2f228c44f55958776032414d559390aa0f9aac8c3db0739563e0aa85d50375563616a9250ab171644259558983ae561e1da8135019206d2a45c6a52915561609a957eab0716c4a57464b8816192aac0c1172aff1024290557d914a16c492f94ae843b187cab9821d06a555ee0fd861eaaf30b949525577872a0a72abac309053955ce3ac875d0c3d55c603e8100aadf079416c831ca8370b94a0d556183ca0942aa8c1f304a152de2e194b6a3bb0f548ee52fb8efe4bea19fc445067d4e8e33093a2a59b18d4966533180be4cc2aa2c44f267d4e262229388a3db013c8f64f698e763da2a5ac6452969515e1ea9456aa7b16fcaa8552b8b925512a1dc62529e5507e319952aa433175c90c51a38bb6468a878c3ab21e14a961da92a4a7430164a1d47e1807a507a3c1c04b2741041e0c981068f03064c3f047038f021c0a343c7830d0d1e9e0c987a689070fcc24154e1875e5382a9bc5db2ac13f7e1e88fdea8cb0ecca9e5451807a5142151c06705454ee62d49464816f11449dc403b807602da45fc065117d54ce321953686170c2ca9953ed8c8a4fb2a87c3f92a1d4bf623592fca46301ec918510d80a24432ab6c785032e0efc3cb86b50d5e166c275861eaad30f5c90392012ad155aea2e92f907d555a62ed956103761d0c0a18550aacf16842f55481a90209d2a70c5af29c14ffe2e693feaacb216c9d48294aac704cc0da4f6985ca04d47b4556187ae1e72933c3b30b621fcc90781a524ce40aaaafc5a9023e0ecc0d2555d841e4dc27efc5d31fbd556e1d183e0a96b10642e194b4865f176c903920103760cbc3ce55398b5e54e2aacd0e702f246f2aabd14f02f24312aaac66f0a8210f2aa9c5cd0bd1554609a954f8e76147a75fc5c90b4a17a275dcebf1d76166a97fd2ff03755536900879f0f3615f419888428a5306f429480feaa9717540a681baaa9315842f655478bd24be43ce55458ab248e23e2c3d90f89550e1e591dcaa8311ec2d38580aa7f126c2f55043876a0dbc0f99043254954f62d881a6aa77013c28b943eaa7302c40d3553780920a4c1015535894212b42cd433f8ca6189c9bd8031118a230c9419321278e1574a7c433d867e0dec19e553382161c2225ec05909794fb602793ecaa6300f431a93c6a86301ac96c53a3a80a4e8ca18552f8d1254b633586e6aa570bec0f7552980164ac2a93c5e30f495496204847691eb23d4104552384d622d2a90c4a70d793dde7bb8f6308863e323e4c0670f914c7e01e8635263d547e0399348a683006c9a0551d8246047c587551ba65e234aa8cc6270809545e22d9512aa2b4a3c3c85513894e216aa00c7b128015446020813a9f2b108c23941d383a63e52a87c19b033a077c03d8026aa1b00fc066550b8bb606f2a84c5b107661e42a83d20907c9541613b882510a1540e3fd89090f2154060cb8199039d53c6320804508d253c2a7fc45f017107460cb819903a13da61b5831e9ebf3d7c22584471ed13d7e7af84511ef953f633492a6a9f7013c36354f980b610b2a7bc1dd03be0922a7ac60f0d8153ce3288678a9e3129c20e54ef8c1e1b12a76c49108a61012a75c72b063d074e0cb81990bf6074aa74c3c907c9539e95894e588be1174125485790ae021aa71c7710f2d538605a81a6a9bf0ff41fc854ea9bb190431f851aa9b717843af81610aa153661e2833929af0f9441e884ea9ab1e24347859aa9a7169487854d182b2057c01354cf89ca1472a66c263059d532e1fb83fb096553262d09474a43309540719218a98f17242e68e20a98b11dc2388667252148661ea86e32431530e2d294aea9831694a5792810bd152fe2e594bd8b4a52bc94085eaa5334a642f654bb8bda03f4a5cc7df116d52de0da9455096d52d6322945510ca52ce06281b4a96316442c6855084fb4a642f4427984fa0dd413c54af875e02bc0d354ad89b212da422c77d108952ae345848aa953137c2ae8506a6b74d6c2cd54a7874651eaa52c6770ef1528e31f86bf05a3185c3a042cd85a20e4416654a1814212d2a4fc4df108d52761078356a9371d0c1a94845908a1e42a4cc6a928e5525e2d387e4a92b1b8c1575493a3e61e72a48c2cf04520b4aa37c4ed0229240ea378902a91f1b64a46c3d70bb61e7a417c2af105e132a933c11724cd522e2d68790a9131c2c2785487868601dc94f54858e1a05ba416c82d055d520e36d82ae905b2014416548187060bfaa3fc829055d51f632386430f2d51ee12a827a916716b445954798e3642f2a3bc37b060151d623d8498a8e70f2ca38c6d70bae)))) (q (q (ReplayFast.packedGroup 6 0xc740fd86c0ad9b176c1eb81baad970ee439f85bd0f2d0cbe1eb832eaa170f5ca855295810a03fa09bc417026e4a52b64c5bb0976164429156c796021b5c56556c59bc20d8c70756c388825142b60c3e52412588ab5fc58b03955af62178474ad77098c05f8f10ad73158c70e51e18e264782b4dd4d107ba17840e580ed01d6399cb4d8027025651bab38c5d901c259c2b5bc4e52d6b102494a564d804e576c131964cad670574a3656b18c7e1afab4dc2e7072e078c2468e672d36576a100c13104020c82b57c07705995a7e6e2969f1c495ab645c879ead5707840ef82caa6eb4dd419c517da91a0f5c2ed917caa3f0b3ca8f82caad5301a49a45631ac62588ab47c6430d7d598e10982ccac531d3c3d0561785ca1ce4395821ca7771e249dd55f989ca56ee2dd84090a3555be30786beaa0b05740ab8026a8270f3cad4433387a2176ca9b833303754b4e3c395baa42f011c0248320a0af16ec9694f379fca415c07c90309e6b0354b144e678b860edcafc42d986de0b62688c4ed0b35336e1db81312c2d32e666d8cea85b332e43d281d7076e171439a87970d2a075468882d905ca589c79a8e251cce0f1c07192169e6b48641ea8e611c1e58b42bed1f32d4d0b6665c8d1104aa075c3d283b70b8a1cd43cb86950f360b5ca0982d91c4a37b41d196a706c6212c4268f371e6a208cab7884285b309540eb87a5076e171439a87970d2a1e140cb877f2a0a5a3c1d196a71096213490088232d1a0b643f1857d28ad541612a87a503ae0edc2e287350f2e1a541c7831d03ca5a3c1d195052d4d34460eb81d519721e941db85c50e6a1e5c34a879b05ae345c67583d50db2598c17296271a22174c8e656639a2e1b6466d9662ad270b94b494cb98f3634fc6b48cb9074647dc6ad56a787460f9a9b0c73f26c15a9640096a38fd60622b50c713022e52a2b13c3db2c4d2ab65568ab1004d5a7e70b8e1d2d3b174c3a78fdf0aba137c0a89462ad37065c91d85c315615a6639d9360ad171cec2df968a8f9b176c1eb920724021f32b4bc31b0c8e0c7ab4ac3db06a55a4e1ed968cad230f5407186e30bae11ec417568fa432383aa1ac3db286956461729590ad1b0c741ce81e504a609daabdc13526c20c84174957aacb317542ae9658ad1704d4909556faade09da134c269073957d6afa827aacfb59f43c842ad87aa20a4156568987960f9ab43c5e103955a168fe83e6ad0747f4815549587aa038ca4a56818fd6061ab3ec56f0f3d57de2f081610395504e1e683d51bd920b636d882c9a631fe448a49e9abee560a3cdc36f076a1e6c12e81f305aa0a540eb967b28251e6e1b787a5076a075cb3d92a503c60ba417285c50f2e1ac435b8695032e1e14b3e8d310f3627a4580923b0db2171c8e6479b9a621a5430f867d2cfe0fa442588512402236cb40879b2c861bda3cdc6d90f361d0c3bc56819ad24b0c6ad567f86c637b4a398de0acfb34fc6e28e25079a1b648e685d71c1d59ee39a87a4acf3038c07e52ff8baa4bfab3bc25d05aa0a5ab3ac677049959ce8f48100acdb16acb36506d8bae41b2b38c3cf0a5159be2d583a52cdb047c0d2566b80d201b41645669823e52a20fec3b503fa58aab33c6130c321b9ab32c66d0dd1598e3769144ac231d0c0a19610acc302c40d1565f876654e2b2ec3b3244d596e27587570e565752b2cc4df25fd583e1eb85db2c1e5232b1bc3d72c6d595e200918aac7b0284b1e5609876616c4b04565591fa48047ef56538ee20c82b28c06b02c9593e7e6817b1fcd58961da8041007e5892ac3c5bf2b0d59361ce8597013d592e278859aac93201448a9536ac8f17541eb8fdf02aa583ab22c3d32c65590e36d8e6686130c241ce564190721fc2b1fc9070ff2557ab1ec7f928c958ee1da81fd02620c6ab03c3b32c0d58e641e833cac6f0974164926501aa1b24b18950aac6b110433c56338db256e4b18d203291950d60ae9434ac5f0ffc282562d8ba6515a0c6c569031958ae0618294a473157491c56298286072ab13c75f02c20d52b12d241072a0c6aad2c5bf2b49588e2ed9310ac3b0b940ff922f0f0e5872b10c0e10bb214a299cd3390e45587e1d3878eac3b0b9491783d90f120872b0dc73903f60c82a53d4a70746208ca755619ab52038440155e9abd254e2b0bc1f9063558561d29538a24f175c8935613879256a2b08d5372c1f480c0dd47cdaa6e1f340dd560d8b0a164425d560b83c65722b04c79124be5192a20c5832881581e90787f3244e40ac08b87132b9958163c48261073907fe1da81ff0e720c72adcc5db2b710ab6aa682acac071ef407f55c581925712a75c84d07cd491e17494ea9007491c401560181424ba2affc3d3037957f63ff85a9241e1e42914c19b05ce48a2afdc5b1076657dc0d255db81da576aacfc8b31092567aafcc131296557de92f902aabeb20943fb55f38812533aaf8c6fd280157be0b581caa6b706cc064935aabdb04ac0988026837348240dc55eb816221f4a3a55e9a48a0f9a259c5bb0965579e90483e6a6c30edc9b055e58d2a1e32acfc5ad0d56567aaf1c13503ad4fce35e804727e5578607184caabbf0844044824cabbb0e541c5831cabb703ac01355d988ea129c23955d78b521e42aeac2e90e21571eae386bea803500401d55d38d061de24e2c3c507cd270e4e189c50c3d) (ReplayFast.packedGroup 6 0x774af6578983ba077c126578183ba5e02a77c60529dd5e1e1e483e6af0b011420e5783801a002c07755b7876a56dabc0c1df048d5dfe8d291b9089a4012bbec641083156ce32095b297c30e941d183a717c15dee2e7827d03755de61da804b009e55dabbbc61109e15dd62f181d6aee702c45eb577187460e9c4e355c9876e065c92995c907395dbe44485eaaedb47f41f45685874e5a14b0f576ba41e22ca819d03304e64402726c5a30b42167c7264fe7aeca3f9c0be9082aed3431c7f3817121055d9e44485ecaecb450c7f1817f20fd2e7e2b38b9eaec70e8c1d38b4eaec315acbafc08508ad580eb0183e8aebb172429b575b99620ec46a055b1802a56c22fec7290bf95d66a7092452d4d5d5e1e9954a869306641a481caaeab16bc878575389ca55a2b91c7132e455d1e36d905885a318fc16886bca4d718dc935520b874e482a20fc36d041e107c3e2434986920e72469c8c311a558ae0fa962a86930d24ba357519f7240e40bf9024914f0f14453574f807e4d3aba6c00d001603c2ba5c01d002e03baad7d23b2b5e166aba4c1e3004600640b3835aae8f043c386c70d05e15c9e2eb80e32e4d5d162de851aae8718fc3a0574191723f7ab70d6e111ad57161dd95c4ae7f0e848fb55638b7e0eec0619562ac530f44b1455b987aa56e2955d2ab24295cf62f09394ae77481caa5412785b6049a12bc3a10601029612b80a504f55ce60268294999b0e841d18cccae6f0bacb92540b83b6502c1035735851a0b5ab99c3a70f215cc63ab84eb0a995cbe2768115072e166a994c66f26515cb6021931cae57048ca544d5b8c0a356ab94c25507521f8ab93c6e324295c961b6955cae47045c1805427801a509ab90c0c3036958461ec820f07ae176caae961106a55c7e2bb8790ae3b498478a571b8e0e1d02b8cc3652b7a43c2b8bc3bd07395c561b68352914f0d7c453570f8b7612ecb8784b8ae270a5434486430d79049e1d5812728f15c4600e801701e55c3e20484d8ae1b0d8419d479b875604743cd90f0948b0ecc522570b8e1e13b41785709879635a2b83c6bb26055b061eb96c0ae0b0bb41a9563785aa083c1ec9636a4cb0b5410783d924c95ab61e596ac89df13bc38854d985b65362b81c3dd0c2a186c37396aaa6374c6c12354d986be5362b80c78705de0e72b7fc6150c361b9ab7ec01d001e0332b7dc01d019942f638d85a9024642f2b7cc5d30bae3982b7bc6832a4958a62e99628abd30e94af4569f8e66207a913d2272056045cb4f56f5875a522ab21d47924be4ee26b4c365282243c26adc6070de11c866ad96431ad1049e0938720ade707d406382989ab71b6436b8d5a824b054409256f185d60d52b77c3c5079637b2b76d2072402542ca4680d52dd11f763ee83e8aceb01f40f29674ad8b481cb6256ebaa6a146ab74c6c905a55b9e333861eadcb1b6c26556d5a402515aafbc3db2bed5b3e1079256ad8b212caad56a38d06093ab4fc71324255a6eb5187f4acff083c20f949d03821f129a9c20506711ece3539470824b0f443a793531fbd046e08d81250f6557aeaf589048c5f0bb4394862e85630ac420f564d8c7a0a62b0dd6b50b224c4aa6bc4d9080d229ea6b88a6ab1f16c48785479875616ac09381a4a4eb16c40939478a2ef1fcc4268d069973139465c4d07878a0f9265cc7430aa12916b2f925f2915270e1e7958e906b0f44961479b8fea20d417e472585b616c408e90f10e4349d418045fd8e6e187a183c3fd07ee146a16cc7250bfa1c820e4c7a507721e1416c81d7032e17140ea83dd24a607241728369286a55741ce8cdb038a055c131961a8393075c3d283b90b8a45dc0da8d07060e59ec3cb81c90d125b520e4c1d70f4a0ee42e29177036a341c18382e9072a0b643c2819703aa0f74929812b02620724ad28a452cf61e5c34a879b05a6084c1158cb90d5e1ad4b5d969b0c3e270c58092d5159532e626b8cb9207b40d47f580f920b532e626b8cb92d8a59fc7128e050dae02cc81e561ba476009a683c2d903aa0f740eb81970f4a0ee43c2839d04c6094c92985c522ee06d409895a52cf61e5c34a879b06de0c74b6781e52d3659fc1f4884b109a480441192171a2e341caf8c3cb2585485e1d18276a2ef075c0d58a452cf6065c3d283b90f0a0b640ea83dd24a617141b7831f242e0c841ca82e70392088416996670f4a0ee40eb85c52cf61e5c0d5836f2c361e6c16c81d507ba0c7c1ca8785032e494c173921703922914190822105a61a2436084b109561b2411c823703ca0ba4050869505e6187c334964d211645948ba8feb22ee45bc22995f0ac9b32e413c882311ae1bda522c7a50772075c2e2967b0f36065c3c282d903aa0f74929969f036a04c409581c9077217143cb878507ba29141ca82cf05921a2410986e6948b0dbc0da812b026256940cb83dd24a60e74b6782632d3659345808a452cce2b2c1b186d7228959361ee819727760dbcb2695c32dab1b9c33e86690ef15a7e3d281d70b8a59ec0cb82d903aa06ac1dc87970f0a0f74929836f2c360c7c90b839505d20b9c0e482cf0d125b52b4dca792d365a7ab71c3a304f55b86411827aadbf088416956dd801604eab6dd061207203e480256d9863e013418e56d78082091ab6ac2c9059e5b4eb3393328393072491d95daada30f44a3856cfa776)) (q (ReplayFast.packedGroup 6 0x3cb47768f2f0c4643dc33c88c3264222fc7c050f7889a3e067458f269dff0a2432880592686487446181771dfe3bf49cf844d1d163bd2144c7890f0a0a22745c7892a5934ae7bf8f6d1f4219acc0b48c1847200147548e8f1d1634ac7818ead0cd63a6c46084491d4d3c0e3c487850de63aac144c2892d1d34ae9c7921d118600143c4878703ba605c74b980b1d360fe430f86431d561bcc3738eac80af155c11c800500ae34ac7548e8f1d163ac432a886b0cde4874c0b88c31d2e4c5c7534d2ba1ee34ac3378f809a570fe43c4878703ba605c30f86210c8e34ac7b7865500b24d1c33c8ef31e023be478188c49edf05dc77d4f03a50602da695cd2b1ede11447ce4d2b88aa114c7b640578aae08e41cb839306a20014695981729be015c78193a31d523a3c74b832b267d4e8e0bb8f038f0e3bec7818ef51de6604c3b18527085a4e64c054d2b800a34ac74790f782ee3bb2695c0051a5619a47588f8182ee3c0a695c00500ae155c11c839707260d4433a8d2b06563a2c0c18ef89a57163c2c9854f0c9a4ecc90e88c30c0a08e400287890f0a3e0487b8d2b05aa1afc0bb8ea91d5a1bcc7554f818c9a00147c093a3261e1d947c353a39d3611547bf4d2b8c9a4ecc90e88c30472001469590f79d163bec226930f0eca3c02695cd2b088243dc9d1972d1a661b5c7d0572d8db66062695cd2b2e5a60660bb8eacae5b1b646f5972d1ba134ae6958d2f2e5b14b4332cf9d089a3a9a2abc005049e19f40ee839707260d44002824f0c7a19943c48787302e155c30f54ff9e463bc47a788c11eb9155e1fc94df0d06163c2c983f90aae0e5c1c9835114622a4454d874f1eba3ccc1958f02a9bf537c7538f7f088e3db2a6fd4df1d2e112c7b054df8886114474d46658f121e1c2c786650ec6537c30f4005846e001422094ff2e5a3ec4c0e8f3cae5b5cb4a7f8005047608dc11f98190882606cc0e8faf1e9e3bd40b98ed90a321de2c0ec4491e81606ec0d844508923db2c0dcf7f089e3d82c0cc00500de1104a11572d800a1104b964005800a53fe11f82371e850016c0d823b046e0894002533b8cde152c3b1489b86a623da002d21d07260e5c7908f390caa21ac7779819118a4a0c44d83531e960cb49a19115040e017c79e8ec51e82001479d845f29fe37447a386e31b9500160008043274a00149cb8ed309e63d2418c93629137487479c886b1dde4c8444d8f3d1196118c79f489b9e7221ac77782a3222a4cec15083270a4e4e747a387c911363b12c0dc237044a08fc4618f431e4260667a08655070a3cec9cf8f4529e23cfac0bc7890f0e07741fb86490c3d605615086f0b027194c32a8f26b0233e7ca788f8eb01f1914bf7580d8d4a5452c05c627088a4deac04c6550cf15a6e08f969b2cd90abe1e383e706ea0abac03c6d925f560161d886a72a295ffe08f965d25025ffa2a3c54722c1600e24284b8b0031d7c0b2533b8cc24cea8b1d16b22c611447f441f1807a07c2bffc5591d7d524e1e585d329265e5abfec7f32cb922e645c9468aedf1734bb79468aff716cc28d57f98b22161c28d57f78bba49a2bfac5bb0a355b7600b96dcafe7167c2e487b729515fc62dc81b4afdf16cc9095577876a07ccabb527f8b62179493f902aa46b537435e878924694ef6b2e93bd03755fb687893bd2a95049616d8124afd70d743bc57e9874e1a9ca1996a6af771cd4bdd57a98dae5e9e1f594a58dee236c4584b0b8ade1694bd397a90b3e2c6c5898b2107961ccc40f8b0b07465fa41ae97eb0d2a0f9c42588512402236ca3486fb0e865292bf5d7e90b4a5ea42cf8b1b16265b2c1b28b0eafd31694bd497a70b3e2c6c399881f16162c4c1d18b2107960f8c425920125862c62bb3d76710a55f9e3338436adf319ec237473d8d6a1cf43cb4903a7721c6c48141bf87ae06fab30c5af2cc1561639d9584a9a71734b7c512787aa449a7b4c3b71ed1507e01c941e89df0eaca6942ef85de13babf2c02f080d4b6e03392daaadb1714ab6554d87a25532a40c3a9290121161d38844aa2b168ca8a57e38ad6159c6fa57e187a234a2b80c19b2e015f7e3af854ca5bb173496e85e8afbb0e4c2cd57db87960f1c1e28d32afb3515418d57d787621e3abeac01d02755f4e2d185a512f95f461d781a6af9f157c2b28ad6af3f18ecbcf57cd8fe6557abe5c64508415f261e4954aa3ff499ca32839523fd5f1e4598b40abff037caff57c5802a002c06557c38ce6187aad9c4b12b652e7e2b58b9eaf83099c34957a1a32e3fd4bd09010af7f181421e57bd8b22161c28f57bb87721e5abb7d76f12294b7696e88aaaf731734a3457b7871e0e1c18e57b58b9a5ece1e59308af6317b424d83e8819f007400780ce8a471cec29157af821a04eabd2c1dd2f495eb62e28796af570f2c97d57a98b46169458f55a5876e5692bd3c5a50b422c5abbcc453231556460cc95909203169448040c7818e5de425b579f809621928d7c3a5034d465ebcf9197088e46babd2c1e1052d5e8ebcf8ff52f4311147fe579f889a114c8c0579d8b42167c700579b91961de2bccc5a30b3e2b82bcbc3a72d115e562d0859f17515e4e31d8864a6a3168c2cf8e1886834d441a057918ace358abc7c5670ac23852bc6c3cb2d095e2e2d285a10b3e3092bbcc0512ef1551e2e69546ac170edcb05831f063a) (q (ReplayFast.packedGroup 6 0x1d8a02bc44d0ca6016c01d82230442015c98788c3264253e499e85271e9a1e240be81771dae3bcc46e807702124dbc0b580972cfe085c76386f109863dca02bc33f007608847a0403b80ae08d4790800500ae08d4748819301ae113401d921d1186015c11a8773251a3d2206bc03b243a230c40b92830326015c11a8f3f01ae1dcc79d8f41016e3d220cac62708a64f2206bc1950ee6035a0cac7730caa0a240ca845b1e790a26b1a9512832b19241cc838d0b12164c7d785250a3e0a6c0ca403b8326015c11a803b08aa3d0206bc6230c4a3eac7cd95171f0d00ee02b823503260a2401d40a78ff6068a01dc65500b212f40ed8f3b0062189c1888f490cf2189c01883ef118a232494193872a324f2401d8087091a13cc769804d061e04fc08187ab01ae029c76293911d650c4631387870f0a0c44323874109e64f1c93798088513064c02b82350f12165c1cd858f0b1207741fb8649051213849948f4b28761dcc7a444e185123cf49468f490c921e1c3c283110e821464769817f1e810a26c0b88c326420a247a3866b0cd23cf47a591111e810a269d08ec511864c8432483f70caa01649d98327097a0a843c485970736163c2c481dd11ee3bbc9c781511e9653e49948f3c832b0c3c886419380ae08f411a8f4280af065402b819305123bb2194d2ed012d0a260c18f9c832b19f40ca42878bf63e3a0cac1dd0c7a023c11c81931dda1e243c398170c3e3cf42c78393072e164c0ca84470ed60d4c7a58683153628c43a7854d152106560ca876b1ee9065679293cb103a21a48888f6c8327015c0028ea904723a42083c76b1d61023e3c4878707f25b9a02bceed00ae00141c983970cee093c14381931d1e3a5c313808f1d36041c000805f1d0e10fc1a98eb1065a0654c0484411e0602e47564195800a3ac431386550f0e1e1446288c32506487447682070542054c29387551d4e1bf422793a51d5e4f1c74486471eb1041e002808f1d3619543c38107118648749a193b31d620c9c99d4107800a0e14753408f8c4e19540028067088a23e4758808f261e1d94757408f8c4e111403388f91d620fbc32a81db1cf2050c3bd88c511862324941921d264208249d9842d24b60a8419383290a4e17449ce8ead0f9212fc36f8e8710ba01c413f93d309c23a1404780370f5e4f1c20285a72a822274083803b0e05064e14380050cee093c776805702861dec36283f10ca6016c22682890062189c19f980b2712231446188c92506487499093c9080a10b42d384df08f617440c9889d0f7214ec9e58f2a8327064c0ca8e7d03b61eba144c44d0ca63c944608f750512113402d8653118648749908209276610b415083270a4e4e747b987c902a63b1a460d3cb265e34aa362c287000a19dc1278eed00ae07743628f2500b223049e5921d118634ac22a8f6c9a571954144d39f05123dc2460cf610f0e3dd4695854b0cde232c310876308824dca362ceed00ae189c2298ec11e5a1b1494188c50cf26024c09843f1e651b167768f810c4e00c42298405091a4f2427980571dda3b0479687890f0a07740268109030604fc09d81fb03e61b147ad8f830356230475b4f5b8f12165c1cd858f0b120fe49948fa49e5b114c31386510cf223144619283243a4f2c79880b71e553b0622986270f0e1e143238ec10ca219e446288c3250648749e493cb09e61d0418c8f6e9d83191c22986270f12165c3c3839b0b1e16243c281dd1e5a0fe430f93290c9a19e4462928327923b047acc4f306321d02760c17d1dd134ae3c485970736163c2c48f751ec20fe499442879dda34ac7ad8ec100ae3e040848f59050e3ea431281831f453ea622698091192060c9c392db244201c47654ec19f0214647d442879dda001433b824f1a563d6c7c08f5900ae042422680510b2e163c2c485931d82060c96d8ebb002a0a1ca234ec1b02e1e1431186251d823eac14384b129dd3ea632487870f0a1d0418c8f81830605f477042bd857a1bb27b7c17d1da13d6e69580050cee093c7768e8f000a605c753844927be3ac43348f5a9a57605c0028677049e34ac74d866b1eb73c0c7564d2b9dda001433b8d2b049d3d660c18f2a9e5b060c7bf4d2bb02e0ffc1448f2d1e4e3e0c02c86230de63e143348d2b1f113cb6c0b864907ee1e242cb839b0b1e16240ee93290cd63cb47db86f300a93cb6c0b866b07fe3cb47d48f2f0c460164695c8f908aa34aa796c6f303063e7a776c0051dda3d34c0b8f591e9e199c335824f1e5a3d527acceed1e9a605c7ac867d1ea93d667768f4d302e00147498f2300b219dc226824f0c9a0a247ab86f31eb24e7c461921d11e20822776ceed1e9e3d6c7aa80051d260cfc7a94f5b84723ce277fc6d71a993bb63c4878703ba0fe47768f550c7a5b9a776cf2303ba015c0028e9300b23bfc7ae83f90cee093c776866b1e5b3d6437982891ead3bb6313865f000a3a4c1f7805903b61e243c381dd0c3e190c3238f571eb63bb437e88c51186217490e8685041260547ac4eff87f21e242cb87870736163c2c488cb0a9619bc99484410ec61884340832704163d5202bc00500ae3a4c77881791ea53bb631384530cf12306015862329d9155e248840480af155c11c805711823dbc2ab80571dda0a2446086f31dfd3bb602b85571dda230277fc1771df93bb632882891dfe) (ReplayFast.packedGroup 6 0x452a049c5dd0a9d006e2f883f707f2024c269876b0ee213dc29984ff07f6006c22391b5236618c437e87532266089c2af91168ea70fe48d986fd279605f440b909b11ce06fc179860b0e3d06fe012801307ee0ff40df401b87ee0fe404984d30ed61dc429984ff004a006c00983fd230246748cd87532226089c89788cd02fa149c29a909721b205ac0b383db25ca06fe0df813e8ea713fc1fb83f90126134c3b5919d0ee2466c37e853307f6157e2af860b8f161e922afc02f289e18cc17b880f11d21c7a299c4ff01260fe41fb916b088e459a27fc3f707f2024c26983fb0896114427b91630ed61dc48c4918709fe186430983f907ee5b1c373918489ff1bf4228844b07f20fdc2af8565119a44b4113910f005e18cca2782f7267113de1fb83f901261ddc269d19708961154228918289a3110c2248ff689071ccc1f641bf8a3616fc09c409387f20fdc04981bf2f461dc480841bf81261f241fc8443089e1dc47ff40938f920fec30c860b07f2024c29381bf0886157c5188eb707da2ac435e8afb0d4a40020dfc3f91ffa024c0df842509063adc55f44838882265c1fd84d087db0fdc1fe9744837f405c3e4850107ee0fe4bd1901101263ff421283fb0ed6406429a853315964c14b4088ae812724ec0498af70c32184c56286e71381024e4a7861312760fe44cb90171ffa3a8475287c907f618641fe84d3091a2a2480c854d0aa6171c2f081430dce4054b638093157e1b5c57340938dfa197431884f709fe0fb4049891d0ea61b3456a409387da1b5c36593051232267445088ab240e211c0df809309052a2649d83f707f25e8c3b59010929f182c49d83f707f25e8c808861907fa3adc28d85830b7a1af48098a89129d24ee3e483fb0c32182c1fc83f707fa110c49d8a311d6e146c2de86bd129e400249dc3f90f92110c2278fff20060fdc1fe893b0a36160c544c76b0a9924ee3e484f907f624ea518d7cf15d2156c56d494f95561a94577493b8ad62b6a3e4c44107ee3fd43e484d907f70fdc1fc94df12761f244a7844308963a541fd4a15889e3ffa4a7c93b0f920fdc1fc94df129e3a641fd494f92761f241fb83f929be3d7c1fd493b87ee0fe4a6f894f132e0fee1fd83fd1275270636b9014932f40141fc83f72316111c8d2494f87f20fdc7af8ea2928b2224ab340a387f20ff4bef403b81464a6c1fc83f7007639e42fd8f7680770fe41fb85fb007524ee2fb88c18be6166a3e4c7c907f20fdc7f988bf88863fea3e4c4510f912276548965c90bf0b941da945a8be311042f844d38882134a2f8c01b0026023227dc8ad0bd9109e9708a86861f16c49e195088147028c213830f15b6590c50e44278bf2004c0cf8021117e22740668e89084e2a2427d87ff0be2217c49d8287118248ec2ef8ab91542265c48dc0e12a1523062fd8f8c90bf3a24248963f2a11109e45f889d061e109c55345f187f60ff475d85f12071109e5228944861f230418780a3143a0bcc4a7819f004a006c00983f7004216ec556965f0ff62424815871302721482187c3f707fa28c208dc7132bf5028e2d88ec71dda2a4c74483ed07ee22ac45692850fe6483c544965d28ca40aca84811701420c3c389869510b2217cb64891b128a2afcabe86970146172c4e0811b0e2a55dc50a411b8c6250043d4811b0da6037421384cc9ddb3a2477688ad0fe6483ca3284912a113bb62d88ec79d5217aa549c5b11d8e3a241fb88ad15122a4c5534ec78bd6173455c4ec181623f2a744ce8925353ade2dd83069d5b5f344564ea98b96173456a4e898bf60fdc7b28f631cf13a1608b965c913b133c44e4e7d8fea223c2824e7b87960f9244ec5b5113928764a781c9143939e62fa85f9247534ae2b38ae695271fcc907959d2cb923e61f58abe917f23e454985b1117e17ac2e68a9a917f0ecc1fb88ad0fe6483cb2e902b022e1c4c29088be951f159c5474a319462146a548d25f2a112a263f9920f2cba140481548c187ee0ff42d988c1146324d428e48f991f22a242da85fb113924d638981172bf523e6522893491830fdc1fe97fa917f59b4547489d87f60fdca6584b50d2a21a6050960889f713e427d95fa8f930fe41fb844b22fd1c0e01f95c08de3457c29a90c68dbf1814a7a46c587621a9c2d187908c5b011490f430f8c5a0c3a323c51d261a147a31ec03d278d155e3ad854c8a7719c43bc45259eaa3e740c18ea889c30ecc92195088987117c945444d80ce4eba1cdc6f31f090c46a2c9396861f00dc2ab42b98f0a0a262fd87a483271e2415c966482a71b6c36c8e3680af3de474f844b1f1d00ee7b28f8f08863de2002c00500ae00ec1108f3c80af077401d80570c8619cc11082271e863d143c486f30dce3d1a02bc7890f0e0fe4be14005800a015c01d82211d21015e01d8221044e3d0c01d82210ca6113402b864902a64e7c3c487851e8a548479f41538076015cc0b8671042e084c3c487870c920fdc999844d0ca60884461932129f2149c7a58f47117e446477781531d89015e01d822304423ce402b844d0ca6016c3bd819300620cfc1448e8102fa0c3a144c28906320cfc018844d0ca6016c3bd817d1cf60c3ec059389118a230c9419321032a5464a7c85a709be141c23d85d1285d0a2632387870f0a1d04279980b24de06520c9c1831ed9035e3c38671069e))))) (q (q (q (ReplayFast.packedGroup 6 0x23e448c897d1e520d74002877b00ae602446288c31016487425e83cd0eda3c7c741802f03de22d416d972910760cec0bc8fa480af246446688f91e52015c462980880af096c02b8919119a3ca432a81db04b2217212dc8cd11f224644ba897d1e520cd432a835d0f0a2a6454a867914aa230c1d383e3243a212c25e9201224e2a2a02bc8cd0eee015c47c891912ea25f47948331066a19541ae877b0f0a1bf43a386791c86230c3b9921d1d023ed46fe84bd054a0e9c99283e284b323343bb805711f224644ba897d1e520cc419a896906ba00143bd87850dba390c1258dfd074e0f8c425884d241e096467b82d51a9a096c3678e7f1085096612c869d2e3e210a36ec6550cf2230c90e84bd0dba3e624bec975123223e43bb88cd00ae00144be8f1b1e5e18a402c820a92fb25d448c88f9000a264402c898312fa1db478f4991919a3ca24c1c64f000a01649d9921d118650ec4be87731e3925f6314820a92eb3a7c4b4c2411e7d24663bb8f9291f31ddc7c988f91e7d0af6b94884c80af3cfc3b9876d04820af402b48f5800a18a43128f1c80af23d402b86ed05423e4c4b48e9e91eb00143c4866b0dd20a8448c8f9312d23ac47468e871d1e1944314805f11e925a64b4862912ea230c90e84bd1e5125d6c0486790ca23cca4b4c0051e0a3c7478f84bd265e50ea48ccf9311f3090474f84551f1d23361148f3e8c335dac4264583996a2cec0708c3e8a47148c36d86d71acd148e73286d91ab1054e0a98eff1a8d13de03793e48907011498e442786ca2a6a1fec4e50a350fe60da851d0a3e012c32284a30839068e08f81a287ef4b8490495b88717004c14d8297012a4aba183c39507160c6a0dfc00f2705028e8dd90390922462a01dc5671a1d0086893920320f5006e0ec8635007a51aa009c4f71e060084213801b0ace25d400989832fa625f41d383f88037109c1fb85e3004200ec183801b037e028c1fe97992f6a34aa1fec3a70742288a051c3bf01450fde010803b060e34ac2e68427076e0fdc2e287970d2a51cc1fe85eb0b3e2afa1fec5cd115622c445b920111b62154a3486fb07d21d0c33b97ea87f31734bd9842687ef109c0108d2b079617342c19799074e4c22051c5c5119a1e5c0da81d50bc256b41fb403b80761c4c21380210e6a1cec2c197992c3e241c44488f8807700842b0856701462334241803b15ad028e38980a28077178c01d40a3884e00841fc83fd0ac2028c5118b0715de0e841b285cd07960f9442592010c3251a44d3874326a9028e21385a32c3e241c484888910aa1f242f585c70b9a3a240518a50884f008478189690ac2159c5388a69150e5a2c24183070b9a280c53f8713075a168c947878e807717840ea40218042549c54385cd1e0625a42e283bf119a17b445592010076298c3cf403b950e0f5c4c885e114e2298c01d8695159500ee3cb93032f761c4c5348a7914050086781802100761e144c181970b8a0efc2f688ad116e208c42a91e307d229441ae836514521cd4bdd82e50d2a4a944e683a32d4e0f0cb46403b804200ec58385a3074e4dfc4d68919115622dc4498855084e1f241f483e713ea29441ae8365078628a429182e5041e2b9cb92962725ca050c57b87432a55246675485e880430f2c0108919137b5d9cb53491994ae48044de4021879600944f789190bda22dc42a83e707420fa41ae91e304ba599c01082d524ca27ec39a81f32482207c9e8832093df277c4f797672cce478c9328a4a93bf0f2c2e685a3155524662e685ed115648044ef879e87db1b6496e40258b9a17b4b6a88aa80270094009891907da1cfc09c4f038bc64a6a47cc56711f13bbe9da88ac943b0e8450e4619a40e48048f2861928d126f6af889bc9ddb1d7c54b4e7b874a39ea531ca870dae298a763c3d72a96158494c4ebb8b9a515a75bc3d5300d3a962e685ea951f52e42f3401b80362a3a751c56729753a661eb954a9d2b168cbeb4e898b9a172457b4e79875e59b2683c27322a52c061ea86e301c641b257dc5e5115a483c36248ff91fe1e42562c3991589277e36c86d713bd26762d484df0246240a27bc4f713392ba61e892fa95c30f24b534adb8d7a59da56ac3c707cd2b2ea5285ec958b001414b4ab986e2522a558c11f2cc100ee583803b13050c1e2df83068c2705f483a43f78c260fdc34195aa95570e9c9834aa787422a861b28d0695375f2490494e8952f0db4a4e4a938bce2a4643e88b084fb158413e97c8951b15840a6977a9513126c1f24523826a148a53cc1232fe5295e45585ec91f711ec47d4a31af920534b524a1d86ca0f924e0c7432895267650e8a7906ca29e41f4884b24022c04af88aca8a470fdc1fe85bf0a45265e1df81b4929f522c352890510fa125a49dc735123b0ee418f491987ee0ff42de851c919b1e140cb85c52475205e92281a48f930e9c4e2475386de5732378c3cb2a8d18660a187430aa5160e53f85830ace2b822c1c3f907ee0ff439d93cf2a7a14842c1897d022e479c3f8856124022bbc2a68b070e865ee22f8d2f90bc913fe1d5970889ef186430986e7003617ec27f8a8d15361b5c7cc84f689ff1a0c1fb83f909fe157e2fd846e89ff006c52b85fb09fd14ce2ee854c89ff006c54d8a8d0c32184c36b95f10dce245c42a8f971cf21e14bcb8a9689ef3e5c73c43fb8de2) (ReplayFast.packedGroup 6 0x364cbec87788327004c01a802f0002164c2cb80050b1e162478780d7020e194c1f88057050e08240ef82050f121e1c1c68785072e3c7c338861f0e0a1884320831d26f610a478c8a051b2e36646c988c30bae153c3af814325e635bcb3b83d119860d0434e82e10f51035e00285270a5614b478f80d71dd500060098057020e00d4143820903be00143c48787071a163c1cb85930c52064c32294550c3e0c6c32686710cf21534462880b000236646c981ef042e00e46b7874f1dd1000600981070c52015c01a82090f0e1e240ef82870326191430f864d0cf2231c95b88c3264223144058785000a0e5c1c6945506361d0427985930b1e19c42a68713005e07ac0f693af0a56000471f8e3d085215b445a82130b465f5c6a488fd2402449a0f6cf4f05ea3b620f5c3351eb9064e009810700ae00d414381df0cee1e243c381930c8214ec30f419380ae041c3148035005e082433b81931eae3e0c7d5865326f60bdc46288c310164c843bc81ef280a000477e842d0a4e035a0c9c005072e0e3402b831d020e18a401a802f050e08240c9825b05f2194c9bd804f118a230c405932103da50140f58eb51de2082e084940c83d70bdc0c18f0105723aba0c9c005072e0e3402b831d020e18a401a8209041607ac661880b158a23140c9937b0735082e10487850d4e365a017c287041200d40838057000a3c5c7a9862904163dfc9bd88c510164c6477094551f46513c0178ea704563d02143c209006a041c02b82871eda4a8c0028f170c521e1c3c28f7f259a4dec17982a5118a4a0c405863d28a24c7c27987410c7e1aa47cf4287841200d4083805704160a1c31482891e9a3d84329937b118a230c4059321263250140c18ed71de63a5c02082b980ee0232144c785119a18a416f8289065a0cfc7c382b9007a18a43c387852506202c31e9451263e07bc27982f30e8218fc3548f82865b18a43c3858f0f0a164c74d8eaf259a4dec17988c52506202c31e9451263e13cc3a0863f0eca3aac2a68eb10d5614ac71e42b9918a53cc3b28f88851301b4a1293ef04563b4a143c0050572101a105d2a30069082601a81070412041c01a820b254619dc7bf866530221bcc7d081931e81082e22a844925463a6c7bc94f11f060e6c0c98f3c84134a8cc0d4035820e19dc02b8005006a093205dc5a92f1900d6083867700ae0014124810700ae00d405d8209279a082c1438f2303023b42143c209279a02ec10586550512120c1434289872e0e4c10493cd000a0e3418d876506a602ec10581810512120c32a87870b121e142c98ed70a3a113caa292710e82373c31f86a51dc90a2619687651dd1082e9e68f531e563b8498c8809243a082c19687651f49082e795865507260e5c88a93b3040e3dfc02f82a11196226c76542098f0a08241448f8e84130824778820b02ea3b52143ced5274a3d32105c04128aa3d34227808d0eca01bca7f42098f0a05ec1448ef68177001478286551e163c5c05d8eeb279a3b3c9d284831e1902ee002832b00c65514786945502e63b3a01ac10700ae00142cb858f0b12164c47a80351e163c5c78280bb05f24f34775832b00c655149a38f0d0892101c7878e8b29e23c6c3798f18817700147858f17017605ec77540bb800a3c7478b8397071a0c7433b85970b1e16242c993cd0a3e3b3c27e8d9108921de44658f0e806b015c083867701760a1c9e682f904121de446580351e6213f476842098b12164c1cb93cd0a3e0be4002838d063a19dc6c8979b079900d6083865500ae02ec47a8005072e0e3418e877b0f0a0f34c048d991b2e2314461880b243a07bc0f5803507621a9c0008209041651ec12a86d92a9a20821e6c48330350a1e33b82a50ef2232c7bf92cd09063db205dc057020e02ec33b806f27f21de205dc05707260e5c1a8810711ea00141c6831d0cee0e643c3858f0b121e142c9854f05121e943bc87630c0a19a4143981b079a0114432841d0a3e1234046801700d204e41698ec9033e06ac16b8eb904d600d404893270f9e02ea143d8130cf2230c90e9321123221ac47c828690d73d3c4358ef492333cac79388f9a80a3bda1e6c2a50892096a152cf5305ee3e8a12dcf8705ee3d3a083c25b054a0914083422d845a1a9c3528cc4845b36843548cce820f096c152805711f208b408387711d5d041e74780051d1a3a4c3c48787071a0e4c1cb871305ee0c7408380130e860cb41a989f7079923e602b82b91f1e060c7a848cd85123d42152c25b054a015c3c3878900265e041e6485d8f121e1431b86bc90770d8cb6042f9800a20ec7858f1d05f23b3a41dd32d05ee0bec76a46dd800a3c2475982731e890a9612d823305490f8e7218c211b32590c71c42a580ae0a941c9839707c61dac1a9452599162f4462d9643190d0f8e035858f0b261daca29854d02d6003c04642a58ed608cc2c785930aa2015c1528041011a00643c4878700260f3633e93f6867717ec25c42a5800a0a9419d8ef11dd60bd4766433b800a3ce40bd8ee105ea3c5a19ac0051e3e0bd477442a5800a0e5c1c6831b07260d441528f5d1ea63c8c778852f066e35d2152c2a502e605ec77042a59d9a060477c425b80ae149402b825b1eaa4c740208ee303023e7212dc0571df63d540bd8f9c84b3023402081b480af0ae448c80570ee623d202bc975119a)) (q (ReplayFast.packedGroup 6 0x5bfc30a801925620d941d0897707ca213c3f584e5032e045c0d581ad0b0610241fe87650ee2154423b814300fa06122c1c019003e03c430d860d03be07840ee86bd09160a742cd839305a60b5c7628f211e8e1b741548582928f13940cb85dd0c36185430681df03c200640ee801f128e14740d581ad01e24ac422084cf08c61af4245829d0b360e4cb7f82d305ae3a447598ec51e424cc47a349a18bba00640119269300210ea4a3c61500324b2a08dc28b024e299427285b30f4629ec00880231506251c0e6813912ca147c08e811a928f24c44c6835b81ee297a145c7a303be006401181e3051607340b389cf128e24c44c68a6d1506591cb228a2b13aa0f649b8876d06b5251e011801902ce077c1d0836512ee0f9442592072402285c4d08af3291a542cb6095370d92035451f874315d6495c4a383f713c5285e4bb83a106ca0f94425920103be109c4d481250ba658b44c49469130a1d0c1ec9748939f008c00c816703be078c49489ff130e287c50b8a25074e2a6c1fb9647139e27dc1ae9370935f449c4cc497787920f2c4d4428b8f460a2c4bd8a7b12bb0e9458191f715990a2e0e781df03c2078c4d7828b12ca25dc1b2897f0796174c0928a1d12c2524c42583db0e8648041ad879f2c5a070436482d312b90a2e4d78023002204e4093811d0b6243c43f887fb240224245048a650b6629b449881cf03322a0c2fd8fdf2bf6542451587130d2a58b4522957d07b6147cbde89d514b226d42c984b92e060a2c9294a098b625c624d7c1cf13fe285c4d789f7144a1d3ca4949af83be078c1ed8a2529261d0cb8a41278f4618340ef8011004618740f184f30e8204fc50489af039e38f409383db14a62a8c2d48e8912be285c512966f0ba61fc44be920106ba526ca344e8986ca1c6c1b690929547077c0f18a1f154625ec57583ab0aba5a6c0a1836d06a1049e3d18a09135e073c71e81271d120e9c38d895f13ee59bc6a491769d131e8c50489af039e38f450f897b148e16ac1e28d68824f3a2450f897b024e291a744ce892bf6257a744ce892bf62582744c3651d0f0b6c85e4e3d89e627fc4b28a7b1c7a16ac38d87f5111e52a45368a531456352416d927494a7077c0f183db02c21d7c1ad49af9412004401184f3027e183430e87a30e8200640e689af1d1229ec4c6871b1d0e3a3c83b81670ebe42b42b48a531d270db4ae94e8f83be050c0a68a6d06da4efa743c98d0032008c0b28e8714553a2674489a312a22c0c2ed83c906ca0e840ef81e1143a5b04534884b148e27ac746c3d92dd93a2674489a91d170f2c6b74e89879235be6b793b89d0f052c83b49af839a004401184f3027e1e8c4d74a098022008c279813f0f463a1c09181cd135f27fc4c38a1f079216a4bf49685135a26bc35295c514113a1e08f812312bd3a0e7e19099088e42520c6c08503193a06b6295a89cff255cad48ad09c7b2594a3c8a649b231ccc9094d69875635a26bac54d0a9e1d0c0a193ac9adf242442a8a1c9a930d841b189fe9a57004401181e303ba0c7418d873b0275330e0cb8785077e494a643c84b0ade4972551ca1f06ca29ea504ca090e362a8a62dc38706a12f4616d970c824f0d7c0934b07960e3f4c867817d20e52c1e5838fc302ee422a583c17302e23faa57bc1c917412bbea7e877895af53f456b48bf89a65dfc45f8ae789a23fc256bc6630ef119960c986650cc611ba55fc2cf2d560b7a555c01500160332548d50703752a1e172946c94ff16cc20492890b22147253cc6bb2b2929c63be85a90fc929a61e495e72bfd298e3f9966e94af19f41264a518e7e572cb6540fb88f61f6c43e87bb01f61254263807d07fe3e52525d20920f528a6a5c80fe944715842f44a058e864bfa501c5c90c3d27ee27681590aa127d600e8017085127be2b08ebe939b02bcafa94c2935b0e9ca1983e6934f0efc2e2813329651f3ea5487cf2a9526461e58a1c93071a54981497d874a205c73d49758fe6483c9134969822e5ff248cc51f29f6146a3dec7bd0201240e90391e491ff11ec47cc5eb1522124a47ac3cb119b0e842d88d68916b1a54029489b8fe6483cb2e92370f1d21aea08966c90430534b2c47cf911e2002141c28305220e723bdc037278d1cb6307836b05ca1844302821c8e0b56f4a5746ab823a0d94ade81a08d3b01d421c46658d1219ac0c9463d8e0e14543a04621874e5e1a30fc59f0bd117f61cb8785071a001418d87408877177421d453b809656cc21086450f2d0a9e34580990915004e00982a68853004cb0543cd802656da1cdc0132b910d0600995ec867f004c2fe433580265412196c0132c2d0b86009957a85bf004caed42b98026503a152c0132c390876009821c8513004cab64287802655ca12dc01329a10826009929683db004c9a241eb80261cb20c9c0130c3d009e0098026820f4ac4307848a81af01bc87f405786d64b92029c5a30b9a23fa01ac5a9120500be022841a800300d49518013005e0a1c104803503be041c33b8057000a1e242cb87870b1e16242c980011e1e194c06b819303d619c430f87050c420be49bd804f11864c84a02842d1dd6014c03092f3069e042476195db253d07ae0028f0b0ef251540c08ece832700d401780010b26165c002858f0b123c3c06b8057020e0a1c1048677071a0e5c0c987430a9a) (q (ReplayFast.packedGroup 6 0x27ea4fac00f13e90ff62d983fc8417011c105473d8b821cf20f8c63503e10a9e25282a6958b0e345624ac78d66513255ac0051e110c3618681ad02792ab61d992269513065c9ad421d87b20872196c3d9065929d61e394a6914f0e844534a6d87425362152c36b054929660db93c494a70bb4388488b8a424ea44cb482f878e15bc2b984cb105e222c1ba9592949b2a242f44a418f0a5c5a50cc3bb2f4a0a54064861b0c1a1af24f2c0110032008c0f181dd003e1e34b9987130b4616b418e811b1559249e0e883dd124e3aec3d1894a93b71bbca4747bd86be0b6c12b43d394a60f4c4ea42bd857a038c0708984857b276c06f899883a31e8c3c287bd077a0af40e8925293a717348ee42bd8f46075c4ec83dd07b60f0c4f287bd0f460af44e989d493cb1e8c5208afd0392286453a83a106be0f84425920113c928961d0930893cb2b1c89389e494231484278490181c624023dec7a314b227641ee82d70f7927c63d18a5893b31e8c0ea49c9aa7e0fa21d5c3ab2a710f4e1e9898c8d570e9435542bd99860f0c4e482bd300e2a0a4e4c3bf0ade167c4e493030d2a0af48ee8a829393299415ec3bf0b8a0f1c4f8856f0aea15dc2cf85a1057a3aec8ee89170d2a215498197bb07ce0e8450842bd99860f6c1e38a4d13b22b8c55a8a250e660e8416d881f07ce0af44e449f199860f6c1e39807149a29b469549d983ba1cd41b797b693a71e941ed83dd070e27944f889d313b21734695c5eb15e722dc575c85523c527662cf85a113c25c1c4ec4a5393aa24c44c69633150528fe2d189ac905b0f0c83d80e7240e212c1f38375105928de36c960e93670cc457c497b92f626d24d0c1e303ba0ed418d496d876a0dac69549698fe622b44f7495d86ba0fa2198c96d0662257230ac1df03c61d7c1a9433192da25fc198811b03ba25a430a83c512ee294c52649958e2628da4bfc36f023518560ee89690c2925f64ec899501be24e24bdc3b50e0922960f181dd27e915f61b495d08663046c198835d1a560ed4452897b15d6271c2e98363148e25c43a183cb0afa1e724bdc8a502360cc41ae896d03ba25a62d8978d2f2e1c4c42689690641229608d833106ba34ac1da896d160627244be94650ff6242445246158b625fa430a870583c6077430ec31d126a0c6a30ac3b513910cc608d896d0c2a077c30e81e306621d0c3b1836b1a560e1c1a8897b0e0a2c0a4bec0af12ad1c162d8811b1a560ed438289c892f7008c00c8167023634ac1da896d03ba25ec57585d3138e07744b6811b12f60f2c69583b5070e077c00881e1003e25f4065902d2ab60704425902124021e8436482a905a627aa4bec0af12a125ee1e583a50b6225ea198c11b06de008c00c811b12e205ac4b683a503ba34ac1da833115d628fc57985b1078a25ee55191e112f90cc61d281df03ba25ec5818a4d13921df42d883c502a2435485a90bb06620f840c7884b109a210c3f9826d2fa125ee1e583a507ca212c9008fdf148e26cc4d084e092e3077c1b5897106ad1c16382895692db25ec1d3896d23ee25fa6a4cd6f06f642f256ec5a32c3d2a8eb4183e490d70e944354a6d8b962b4252cccc303ad26261e483c5131128ae1db8a2a9477168c2f44a37822e5fba515c1e303ba04d419149ffa402257e2e6879e855b0a2c1b7811b06da1ef41ae8931124a24b40eb894b03aa0f141568a3b12a10ab649883c5124a0e8c66183dd07ca255c493884b0efe095436c82ac8f7b0a2c1b7811b03ae07543de877313fe29ec66183dd12bd27fe1b789ff06da28ac16d835d146e42f45324a3786de27fc1b68a2b05b6046c53a81d503ae0d7430a81df003207742df8a830b9a0f440928a6d0bc213946ba94e70a351ef63de8a369477168cbf44a1f8b464c223deca1f05160dbc08d81d706ba077c0ee83bf0b8a1ddc0da824b01420fa403e87bc943f0a2c1b7811b03aa075c1b68011004604fc0d68a1f148229342e687a52606330c34a83dd23ba274a50fca1f146f0a2c1b7811b0f49287e145836f023607540eb81ad0022008c09f835d2606330c34a876d07ba070cb9e83e910962144429920111b6222437b85231fbe552457e4a17815e06824fbc1c727c1278e2b3861e939f0edcbf849978b8a265a4d0c6a7148d261e1b2924e92e3077c00c802303c6059cb4a816a92d7522c4ca49619cfe26a2093c1df03c2006400f96ff01e20b4c1ec81271311257e4ea861b0c2a006400f80f30dd6297c0719746928f16cc27292130ed215421adc98d06b62a0a392c3c92585160e0db81ce8517077c008801903ba4c6ca7b4127949a03dc51b411b8f46049c14585dd023628444ff8a1f09ca0e9c2c1898707922894ab4943c8b0727fc3d18a1f074e16cc0e68a5312be27dc6a483c512ea477a08dc28b024e1e8c008802302360e841b28583039a294c09c89470b66484c389896112fe2c0c3928a4c92c316cc909871306ca0e842ee896112f6291c08e82db060220cc4268e7a92c30f2c27283650742185400c88f512c20f9416d884d241e587c2b785ad1aea25acb5a92b0928f2b744b888f515c5160e08d83650742049c3d1858315ba267c4a081df03c253a4571884b07ee5b044f08e8d1475160e14592b91342139430a80192562160c28e851f08ba117c3b997888b070a2c2ee92b90f46046c0e789a1128e) (ReplayFast.packedGroup 6 0x16444db871309660ec4af2498d933e05d40b88173131a05340a58143022e26844dc8a2d14de251c533812306d628024a3c5dd128d26e63be819107ea0fcc1d394e910962134900884714e216742d689b3135e0fbc1f895f308125ad44bc91811fea13a44dac0bf018a01bc01349b3a40e26d24d0c173029a050c08b877d03220fd41f989a114e225042d689a9074e53a44259207240226cc4dacae5157a246c4a149b394fe26be55b8aa9197251a24d4ca6714fe296a4d0c173029a050c08b890f109a268c5428a6f134254dc2ee81230e864e5453349a3874e53a24d0c967139e28024cfc77d03220fd41f985b10766211c3f287f1109623f43ff965d2cda1e3c08b8713133205340b994e914ce5fbc5374999ad9a06ec1e48a84931b0fbc1f8916b22ce117c7f649898a5e524a4a7cab707660fbc4ac80b1129d26162d686a5108925fe2ec85db15a525f63529508861f1a9418748998e2657e2403c77d07ea0fcc2c088552f2d05560aa85391132201c4e1497b87ea0fc4286c14d0a71107e2f092688563083c1b683d9083e0ac416945098a1215c428649778cde035a4b8c1ab2e7204fa4b6c0e3078e172c417930907d60dd4a3f88aa92d7132c2b985e692cb0a2c0e54961ab8a122a445c7331cf655fc445491d85ca24724abc9230ae62c024a8d0f12c822f424a5caeb122d25061f983f50fc924e61d0811d28220682498c5bb2bf640ac08b89072c7a4b12494c6af032515e62b393b9006a241c2bc888913c516de2db8796924f33ec6628bd92c8633fa492c0472df604ea3e2c2d50f89077601e81dc92470f5437192fa9217168475248a587465ed2416caf71b291cb60c08fbe8e4b0e3c92a470590a622242e685a30bd51afe46a88d72402483cb3e4665abe21b5c4854635a40257c230dd2791cf506e635281b88c1b0bec30646158dfa5022306d33903dd00460088e9087a70044747438b802219921a0c0110e590cfe008838a80270044009408f8022023a19ac0112b5d0cb6008834085c3004419f42df80220cd2156c01106590a9600882e08517004416f428980220a9210ec01104390a1e008828884b7004414342098022096a0f5c0110411078600881ea832700440c940278022009a0eed5310c6a50a2031c063276d07460ba81812181008e0ba817f1f990046008802303ad00460118011055a07840ee83bb052a0324145836f07a607444a5893912ae24c449485a103c50f4e00882ad03ba078450c41e387425ed2011c7a30045046e2ee929080470044156861b0c1a078401181e303ba046c4bf92a523f62684920873b27e50cc652592e0865f4c4490491e2857b16c44d641df878a5fa20dcc5ad1359004600885e30c29049e1d3801f8b4600663539210802318540dc892703c6046c0088a7b160624944d183d32ee20dbcb08883b148d0046493811b057a0cc44d4897700221c142d4801915c61cec5154019924e1c142d485ad074e0f9c4259201066226a408d81b900320f6400f8725024e20ec5194127ab0e049c4a0401f874e26e4491401983be07844b096ed0b2654f44cf4011857a0e9c49389a912ee0f9c426920f02360cc41db85f90bf6186c306801103c200640f181dd003e1afc1b7832f063626641cd81ab0b2e12e215ec927023606e40ef801103c200640f1801f15060f4c15e89b506de0734197969908522634b768a650e2623f42d497d687a70b540dc42bd866225944da89312afa29ea0dcc9270f4a249c15e82d704d606e44d983d3039a259408d836f12f506e64d48989105a25444f589a3148e037c8f1814b037120b619889a913120e9c1f3884d241e1c142b785ad0b52046c4169587133e250453489e0905b0e9c4b5897d24151c1619889ad114a5a1215ec2bd0c2b249c3d242bd85ae046c1b583b503c6077418e892712da07341e989710c2a20b41d382bd0e0920b64f589a3105a2b324b8c76512e125860cb83bb24a522963898695147e06ac452811a857b0af44bb83e71096481c90089612a1626bc4c249b3924e29ea4d4c1cd066124964d981cd15f10cbe197892505ad24b62d183ea924b249c1ee895715062c0c56889a906b71764070920a865f0cbc49889b514be48644ea83dd06b50cbe19782d68667480490385db125a06ea197c9272ee20f0c1f3884b2402481c3bf861b0c1a077c0ee83dd07b21afc49289c71346291c0c885db065e06eca9b8333066e210c87a826f225524961ee83c3070e279449287050d4e27c24f2c9272ee20f9c4259201137357c4093499993ca522c35389b8824f049c41d89989d370b6c3f1491f8d4a16b41e589ac8e0b078c0ee831b063a1c14389891f026a25042d4978d12ad28fe0f081dd07760a724f8c11b147e252a496d4392a6d249e0e889f112621e8c0ea83db125a255c1b183e9109648044934cb98bba32e274bc3dd14811e6e16d83610f353a462df820924253a3e07680eb004e0cd4b9b4e8d849e010c124434b86960d1c1ce4e8985d651ba73fc4e529b539ee1df97ac9c7b003c005816a9b230ec4bb68790990f0f24b538c872fd125a64b484ee9adf0e949834d2b874a212c42692070fe647940ba81a49a0f42340b88fec9987341c818432d86d60cb22fec7870bf90a0e0028282884f0e8421341a38b56068a268c44b09a104961b0812495fb16f46c849fb8bc2)))) (q (q (ReplayFast.packedGroup 6 0x2a5c4f3453f8ba60f443a781510a7e0d8416d927c90df0efc2e2853b132e013c9f684210c8239ea0a0c86f0282259e0018a771287271c564486f82820fbc4378f67028221bc2cf85d309e6149c1f889671ef6250c4c58ea092cf0504437859f0ba60fc44b3898b8bd20fbc1fa83f1115622b4449842b0a7205c428249679ef6117c750494d808a50fa4a1c06f2f7e1552442c36b123921be2cf85d30efe0fd41f994168f6f2a4c24a461f87e20fcc07185e71106131a187c003039225320a0c3ef07ea0fc40a085c90b3e1edc2828a850c3e22ac45b889310aa14e40b983e882832bfc001c30f150a21bc442830f00060fd41f88a5514de259c2e981cd131e0f5c0a685630282552a437c885061e29bc2e9800314aa063c3bf83f507e61e8c53e85b10fca21bc2b18943126522161878a85061e24cc530830f0bae263436b897b135203dc44287bb145a0dc44c787f3122605840e6879912ce1d0cb36973d14cd2616242819292f70f444d44875a41e1fccb2e8995205521b62ee93948fdf1cfc40f41558baa05520a0c1410a711f9e000859a861f0c3c49f89c712b10c3e18781cf032e1f9c4c2899f138e25ec197899a8fcf267c1e589c7133659144ee898b15c228744dd8289141d0c3e00181cd061e1f9c1e589c7151625bc51c8085074a0f9c42887db10e603fc4a180d50ac657dc56147e795a607342ef80031532260452783db10da2bd40b0875f2e7a1f9a187c9eb15a6000c54c8363078a177c0cc830f010a1fbc57a8ab7130216d41d283e1109a21443f987db2cde040407f8ae5015e035407184e5139627cc1ee825d05aa4a74164926124c65354b6947ef810a158c0a8894303161fbc43a49eb878a0c3c4e38a9f12de16d41b191e310d6212c4268abd24021fcc9078fdf15862ab43d18ace9317212c90392012d9a54dc0a18743152d26164c58985147121b62e883f507e20fcc2b1894310da4a1444984c71e6a14e24f2c43708721814005841c93c310741fe49d580f24ac24dcc5af1ad125ee2ed897a935f26944a08ace933f26ac569898587922502477c66f11dd25d620d8419001650aa4a0c0e112812526042900492870fbc1f8975e861f250c18785db032225d43d1894892eb0fd41f989849293250c18783c913522b3a4a1c9a3135d201e3898e7a861f0c3c4ea81cd13020c3c4ea81cd13710c3e18787a31286254a3f3cae50ad225d2001c00312b224fc2eb87e68007000c40384cf1292267c54f8943039a25ba4cfc0031292271c4cf81cd1301267e4a48807099e267a453c151114d000e00189e11335268e1d385ad134527860018949138e26aa403c9490006201c4eac9ab1336271e1e589a8900f201c4a481cd130226e61e589a912dd26ce20894ce933f0e944a18ab723ee2a7a121c243048211da403c807133e26be3d18b04933f252440383a50f4647dc567497587de0fd4498c5ab023e39f4b3748079262201c4ba8949133e0e9c8fb8abc933f5e5c531884c92eb24c44038949000626ac5729643144e267cb37855d0fe62bd442687c907d2293c1ae894f85ca589a403c931100e21a44a748078b66252443485b1031e0e9c18788072f2e174c4268975155126a69618887131924c6498898112920e9c8fb896e93470fbc1f986a52786522a498c949074e000c0e689ab23ee266a434c40912621c4cac597f90d2a21a49894949929224ca4d0c7130f221a54ac5499f8b620fbc1fa811f1cfa557a4ccd2d72cd925ee2eb899a92931e8c0018a7d150a263c53089490bae1df41f783f507e6063c2d8884710f226644bd8a5a933316c41fa83f30efa063c42387f1091a0ecc2d89465034a028408b811f135126362eb897f87e20fcc36b84c4861f0fbc1f9830e92f702c424a4949839a259a4a1c3ef07e658542d78ec092830fc41f985d9255a06f2476c19f039d21de36b906c8fcf0fc41f9893f126657c436b913c8c030fc41f984c68bff21dc24a40038f46000a29fc3f507e21d3c29f400380062c142ff8805122a523436b8ace8bff000c58283d7159e56a44a9400392fe000c2c1860107920e9c2ff95e7133117fe2fa81910efa23b44a085ad07e60fd4538920f0792050c0a687e71346212c90385ff2b5225644a49753128517fe9008abd074e26bc2ff8ac28fcf05ec0bb85fb0fce25ec22f900492f70fbc8c548ed87920e9ca7547e787e24692300c99f12ce2a141eb877d03220fd41f98601241e29c44a08a670b5a04d452d8a01075a17fc537954b100a2454a2e8a608bff10241fe871303561e3434a937c8007267c3be819107ea0fcc0018a8507ae17fc3f286018ffe298448d89328bff259c2dc85ad0b52296c53389a12be623f4b9d8a6e8007000c0db86010bfe073a300c3c90efa06441fa83f3108e1f9442587ff134618040dd45ff800616b42d485ff154a57144df8c870c02268c4d9884a8bff16b42dc83c9000617fc40281bb2a96050c30089a3109648044d795f3129256a4561460187de0fc40bd81772136425c22f8fc48bff0f241d3885307cd001e5138f69149d000e4cf877d03221804003800307ea17fc1f98117131a26643ff8801240e20149078a7112821ee442589150b5a26841d383c90f922a4450e8181025225ec3f388ed0eaa51a44c08ae5144e5a2c57a49a192ce299c4d48a5b099e1024b5a80c90a42) (ReplayFast.packedGroup 6 0x24cc495494184ba0b5453c492b87ae2dcc5c983a107ce24ac425493f825a5ad2499cbc914b22f1449987a3178d24ce2ed8b932f2e0e9c41d884b17060f6417289330f991c16382979692670dac5c1832f172524be8fb8bb492574804af88bb49243073458e48f9881a531229fc3a51389000e001819f0a7d220e322841890e71cecafc47c78eb61d5c0c946018d6e1e5a281c099004d0fce1b28d4887e3174cb5643ef86ca0f2474040078bc208240e540038006001c53b894315fd050691e87bc800f05044c08141124205044b78141000e15844bc856712e613941f7895b29b625ec4b143ef82820f5c4a0896e8283001c0a083ef0ace24ac1f84333ad4e0ccc42543f18ace299a1f7c141000e159c5724377877e1f1ca5a8959132d0c3e05f80c5004d05060a08007061e2c141df873326061a542b5856115322bd4afc8ab715a6172c1bb430f8282001c187850286ef0fbc1f985a111f10c3e2b0856b061e0efc98187330f0a16fc0cb860109ca5a2c28d83772a6a10242f0899286ef0fc45308a5b0dae16841bb43f18b9a1dfc4e38a0f07e22a7a300ca6f138e2b0a1f8c5a107e2559a2d3d7f90969140e1f98503134a254c53e83cb0ad6158454a8aed2d16288450e884b10a6480494288892f72242c567874315662c0449f973d13da0354b5d84fa8a070f5c0db89aa89f716fc0af820903d626ca1fac6a71b210fc61fa83f3115622dc423885506fe28721bbc3eb110613ea187c1b7133505063c580030f49001e0a08967000e1dfc2d185cd07de0fd41f883f3282e17a4458887313be24ccbb08a551ece3dec22d8f8a800f001c1878967028217342f688ab250a25fc561430f8282259c2e6877f0a7e140c53e837715661684300899f061e2694510835d06c6253c5244377879617343bf837715be169c09a89a91441169e2e183ef07e257cc54a85ed116221ccbb0895286ef0fd41f9859f13c6505c45b83772b25140e0a089670a7e140c2d3892f0c3e17b445588b7240221544c895f1141d24be2f68117115a10ac49788ab240257c455e492f87de0fd42cf85048f8f013ca2a943f1cf5169e0a085a712cd140e0a089670a06169e2f688ab250a263453045038a7e259c0a08003125e140c89087c68a0757141e589970b9a1dfc1f783f507e6169c2f49417115a22dc215885512ba39ec3898503131525761f784b11ecd24be0a089670a7e17343bf83ef07ea0fcc57e892f10de25722d3c59f0b4d26ae4d789528b4f169cae289bf07460f2cbb383e692cf259c0a049a3854e39ea4acd5b31cf51f1e2e292128c3f1714272873f026a147a27dc3f107e6172c2624141800e14fc27d8b0502822adc4d18a848283001c57a853f09f62c143e3968b144e13940018aff150a187c4d594db149e0d7c0a085cb15a51f1e57287c70e36289c5428e6700062bfc30f89ab12b2263e276815902564b424acc00315fe187c4d5895910a622244968ad292b34b843e489f3149e0a2cafb47c795ca000c57f85a307de0fd4281842b115a256227dc19700060fbc1fa85c5077e13ec5428aff156e2bd44c789ab0bc226c4572859f0f8e000c57f859f07de0fd473d881f0d2a272c4ac88ad116e208c21588550a0a045c4cb80a12d4e0df4b7149b18f0a139439996eb2605263e0018aff0792263c572968b144e26a6bb38a1c931f000c57f83c90b9e167c30083792611256600185ed15fd13ee1df800307de0fcc57f85a112b22b94981869509f6124a4acc5a107de0fd41f984fb09261a5473d87c78e26140c3e385ec89f721ec27d461f8b9e187a49fc3f107e6172c26345a7800624bc56c85a7155d24be2cf85a11549187e0c883f307ea1df42d187e5115a28ea199c20f066518061fa83f30322505a003c0070a7f000c0eb430f87ea0fcc2f4898f11560de41bb88468283168c1d3898e800f0504187853f02a2050c2e4899b0c02001c533893314b6187c53e877d0b460fbc1fa83f107e617a4a0b88b110e65d8452a84091ecd187e53383bf26061a545428acb0dae2982003c14302a2180430f85a3000e2b94495c9c71579001e0a8800714923da451087b786ca5ec2003c151077e4c0c003892f12b23da449583a123ee24fa003c7b70d765ec40bb83650bda22c445b87db10aa040400380a12b4a26c23dbca351ed25ec41b28a0a8c3f172430f83ef07e217a44cf88b110e61edcbb0892f1ed224aa3dbc7b71ed228d4ac28a2e8f6f267c1f783f507e6282c50384090f6e25767b394168f6f0fbc7b5461f8b9228f41ed899f142617241fa83f10bd222ac45b889310aa5d743a1861e8c0317241fa83f10b4217a445588b711262154bae87430c02299c51e899f07b6284c30fc95d289518062d085e911564a143db80a12b4a26dc4cf89f907b624ac2d0899f014256942f488ab250a0fc41f980b31362283c300861f098a03544d489d0936f16841f883f3145a24cc1ed80b3136e2984300861f098a03544eb89a98d924a724cfc3a106ca263a4cdc00303a92656389881e931f0fd41f98a4d06fe0e04a0b47b787de0fcc2d087b68a7f14fc187498bad4e26fa003d6a707d2478c1e58365000d14fe2e483f107ea14e43dc88af2a910c3e0018aff0006174c1fa83f1061e29dc50d83cb0a7e2874521884b2402224ca3485390e86050c56483cb143a212c9008003224e)) (q (ReplayFast.packedGroup 6 0x369c2e682dd87422482056c105134a02b46b38d2f1aa2478c24d890a815b041400d89a5077a09ac4d6836323c65ec4425884d10a2214c2b3856b240220cc43d88db11123aec5788e531cde1684ab389a1260615ec6da869507421bdc37d849909261b54056927306220b724d6cdeb1bae26ae2d08eb6934b34f471089571c19095e1e382571cc20e0c071948282570c1ca1a963b04be04ac0134257903e5714389811704ad2686b6597352b4925ee2e580e30db6485248fd6391221209630491228ef7166c38784f08eab0ecc2d886a52bd6522a35fc6bf0ded1b861e586e08da31ebc450469f8fe647fa19dc1f32ca6093200dc01b020a0cec34f8ca68677006c3d28e1f1cc60cec8fb8e7686770e9419d469f8ef639da19dc1cd187106f61e481b88037006c34f8105067606f4082897b2d4e212c4e89207109a1fccac188251356483c90089a128ba1a9c4d686cb0da226942ed832f2a6e2b049918f690dfa369c3aa8719123d06f668a97971096481c0de4963899e562a19dc7a500361a7c082833b039a258c425884d24021fccac189ba92c75e5c4b149ad874e1a9c4f586358b525cca19dcd1507965e5c4259201258634120dec9c7188d006e08287a50d3e06f431a89ad0676006c0e749d1a40e48044d5879f291a175c64d49ab995256a4732401b833226b41d3801b0b625c644d583cb051236d24d5c5b12e320e9c1f3884d0fe659bc1d389eb135600049178da723ee36d219dc69f0f4a06f431a88e9074e04141f3884d0fe6212c90089ad137659bc19d49cb8bae5ab219dc8e9074e0f9c426920f2a121a5481587130fe6597408b85b1235e02842da89eb2f7a0cea474c3cb078a37aa44fc62b0e471c8c474889e937730ecaf88c2e935b0e9c0e6897b07ce212c9039201135a1b244d095a9291a39924dbc78725d526b693281cd12f60e9c1f3884b134b480490389b7134332a4af88c9a904b2f54ad48c2e8c6b1a7c31a8105104a25ee1e583c91951259e3aa891f9146227a412c3a707ce212c4269207241e522c72395a9192518d63d281cd0d3e041441289a507965e5caf4884b0c6a391a412cc27123e30ea0dec97b0d3e041441289d1135a32dc6298ae12fd2212c2b79207134206f2412c97b020a1e944128cb72afa272a412c97b0d3e20943d2810525c2213442887f30fb607344b380e3252a27b42d891f1137626ac67949ed91d62f724f3c56f124125ee412869f074e1e94082897b13ce35649158c5293cf25ec4d6c105135a39941fb8c9a935b0e9c19891f7195125ee1d3897b1ab247dc6b3497b839a279c2d883c7074e4b844d69685109a214434a87130fe61f6c8d7966f2cba028408b897b135627ae72c91f71cdd25ee0829577078e35a44bd8d9301c64a524f3c3a7003730bc8fb8c3a8007000c00d49dd8006502a004c0030011228600188a08c07000c301489f8006227a3d4c0030f511ebe00187ae8f57000c3d549d784be0b7a412c69f104a1e924e8c3c9078e314a4e5c1cd17d5209608283a7104a291472391f71349209608289cb074e2094426920f2916354472983f71925272e1d381cd17d6309ca308c3a938f345448d8d04937f5f149f249bbab06557c68649b7936e588c48d8dde936f37aca098e6493671a9424c49a5948a394a4aec3dd03951bfe08f93bc8d3f04144ae8c111c1a29ac37f80a128ca58243f887f70ff61a7c34b92010fb6236c484902b1c421b5c4d992588dff1e944ae8c111c42041470689a51c061b5c2da83b30b6229ac90886950d3e1a5c2fd84b908f2164437f8117023a047c6c28e150e76501a37fc0030bae16c40c7877d2cba57ec3f89201250a211c41a92590cba1bfcacb87549367000c4d786fd0df219448fc943a935f021408049ab899e21a24d4d1eb28c926962d8965f01621a943fb887d28ea383243cc6a50b5a51d443c887d2402241455c92c29343037c0708d589007200ca85499f88de19bcad5495d92ba041463d8e0d01ee38824aec1cd0f4923ae36d80e30f81209697097971acd1b161f5895c824f168cbf483f5024e1b14353837d06ca2414483882511b62224b7192170df617b4055862903de193c2b588ea93370d8cbd846e1878e359a32ec6e10f32197426249939cce0edc172836b28865acc4fa832d05165aea4c6d5e30e76569429080a107fe12524c5c6db12d926066f587cb1bbd25fe7108eb71a7925ee6ac8da712f30f1c6b44887ae4e221c893496792ce30ba00fc3b1003d25ce2e5980492df11e42654967aafa34124b1d57d187525762f585cd1cc9254e68a8eb7196d24be1b195b490b326843c747e185ca499a3bdc0f71cc50b7600186f709261b3c3bd87e110b20bfc16e87a8820b2f2408285d7176918761da81f305ca1872082c953178a1e8c0824921879647d4a2b4105820a2ccc4a98bc512422f1c5c98bc9076624ba4a9c95312ba2d2c5e48b930bc62ed43e5859f0b422ef45d58943a242207a1a3c347021e250a4aecbc917260e8c497495b87960e8c8fa912692a7254c5e385a317260e9cc02980d16962564a8a8bab07762d8434a80c92b1925661e3930892a72c2c5e48bb50f962e4a4a1c07702d524ae37197aa8f971b5cbd540338fe6483c0194105979224ac5b08021176900ce00183b30b6259740d3948b020a00cc3e5493385ca0da4b08492b9792) (q (ReplayFast.packedGroup 6 0xb544f649a58b9a0fac4e34285886a154a0b7c1c1038e17143c285e10776065c1428e7b0d622694006800b0186122c07989970b3609744a984eb02dd269673d86b70d621f1c2e28785032e2524b888a1300ea154a142c1c1038e0eec0cb8727050a003400580c301e6265c12e895302df290415b816f13924efa4a4c5e101d627c41454285941e1d944fd828a8433178c0ea8a1b0b8a1e142f0819709ae0a14afb821902b2057c0e18a13001a030c51589971e6e28844d68a2d0f2b21bc2e287850776065c39387310e1258140c9848b0f2a19f42cd80a30a8611ccbf14219934a22ac90085c50f0a17342f0819703960e3c1c883c307ba1e743768743143239ec4fc86b70d62064c33e821913e6269445592010b9a1e743a1879f1456154c21797e31292054a4f9c9f3142528861dd82d512a5286e14295f710de17143c285e1032e178c26b8a1b02b2057c0e18a13001a030c51589971e6e0b545108a2d9cf61ac4140848b1482166c275816e944317143c283bb032e1c9c39887092c0a064c245867d0b36150c23b88bf1441286e2f081cb071e0e441ee86ed1432286a515c0c3144f01044cb4a2182a65eaa50dce7b0d6e1ac43e38e7b0d621adc2e689f9032619f43bc89c986ba272210cc435043219d250cc3bb0e4e1cc43b287930aa652c44fd8693032610d450980c303ea0a72509c13f004e02f44cb4a0b84ae39ea130c26105390a160e081c714165c441428a0f1cf50a16142897112c34bc409f42858d6217143c285e1032e265c05e8961051a54cc14280f30b362904039806909d60bc4123c36d048d283e1dd87650f26154c4fd807501e64d6405e921b132d282e0e385c50f0a17841dd819704ba0b544a989ed132e0a2c276859b054e39ec503c76513f52806175835093f313ac38849f3803a27c62768fac93db0eecb15497f9c12178c4bf8dfc8a4702f429149818b3e26024f5c2eb1481274642588ab143a242c6cd49c79216278c72249ad9bfe248c69b49a58b9a242c2f485671c0126862cf85a1192126062d08e4e92ff136c2b296568f6b0d8474346038f6a180a4b8c017001604fa4a9c19704ba25c40858a40927f127c26b491d8ace39ba3f6c01d021642c2370d5bd2cdd1b461df881f01921aec2fd94b6831b0e841b2812307c21fb40c646c581c2176448d86d7255502b600d87a301591a663d7881c8c37159c98345238186009a0f4c6a303d209e20f3c1e703d21b4224dc6770ee2186a0f2c3ff092d02b624d81d703aa041400d80ad03ca24741df893f0746148c1ee86e1134e4484981873d0d2a1abc34c86c50ade0f2c8fb91cd2d4e1b24425885110a6480446d88892f721bec2f687430cee15ac4458e31025a102414597f52d76162c27381eb0396064c03b80790ce91b161df93030d2a269c1ee86c51b6a0d941f497b110a215ac46d888b1c7e1bec09684090cee0a2cbfa96bb0b1607ac0e5807900d611ca362d5851ed238fc6f5856b13351a663628f690d311b864f5859f2f6a1b1439a8e6f0ace5ec41b283631b6a264c6f54523803624fc1d183bf0dc25a9c428885311b622242f685670a4627ac4c186f6927f0efc68a8d050f9651cc2cf89831a19247648e83a30606394c8fb8e46923b33f468a85a11216254cbda88ab116e0f741d0920110aa332cbdc91e30e8615f466c482789d224fa248d6bb05bd0c0e1d185a101661aa424895670af612644408855104e0c0a248c3a3115a22dc41188550607259c1be96a683cb0754082801b015a33a4a638e21297a30444bf83dd123a36142488dc31302380c0f285ed2f1e15ac44589a7224204b46fb828b08125aecbfa82df2d7d07961df83a90922370c45588ad1162480441987db11b6383436b92c30dee1be41bd86950cee39ec98187130ee63854091830303ca09cc1079571049926062d086a92f523832248c3bf07a212442f6978f26061a544c0498d82460622248c8ab2402124248ec01b19d20414a5e8c110b8a0efc3c287352f761a544c6836b2b220b9448e96b304c60cb24c6cdc307a226069ff8e0c92ff388469e897f13a6167c34a8e15224239ea4b3c0b30d5209ea474c70b0e03044427846a18b4a168461340ad83ae02b424dce1d020a07246d983a11cea47dc73040ad803602b44a0849b0b8a065c35087010d8b1b1445b885507d20d946d387cb1b691c062d08e531b3e5cfc72346a185125eec47486950d32168472993ff1c8d1a663628af31301126e7018e21298e16842f588ab250a48043bf8a6b09223834961847b24b25ea432e837f108e1a8434c870112cd124641a8e0c84af1adc3588192815b006c1de8105015a126c70e8d65039236cc1e38365143a212c4268851105220cc46d82571ca239d436c86f70d2a39ec981877310de39ac89f8123092241fc0d5902e893707544d2801b0936359c4d08735103e354448588b710aa478c4dd8d2e8937041424d801b0b8a065c1de87352f76207c34a89d31ca626346f583db06d60b94141831c931b16841b191e32f622134429856710f6222473795670af626324d2c9a5020902b60ea8105015a38746b281c91b6639d41d094d3124102b600d83bd0f0a04144d280ad135a04ae1b481f305ca04acac849bb86da1cd4abc40ad820a006c4d285c5015a1aecbdd89ad8936359c4d0cd592e7e348a24dc98b1cca) (ReplayFast.packedGroup 6 0x56c01340d38776034c0f095270b8a07f45d885a10c3e139439993030a362eec34a83ff0b9623fa30fc0d303fa27449e280d303fa17b445b88551732187c35bcb790cf70d941f4461f929e478c5c441fd81a60784a9389f703fa187c2e686b70b422db45d383a10dae0d94b5641fd81a60784a9389f70cf607f22b2c75b0ac919ee33d97950d6f173450c89a3128a214a33dc5c52f761cd4b2d86b70d622e7c12b87c70cf628a61b7877883fb07f44fb80d303c25e54aa988b710aa268e1e587cb134507f64fb80d303c25e542f181d5131e0f2c96e86c914520b5412e83dd03fa2afa514c7cb0db22d7250cc7cb174d27de06981e1171a16844fb8b2b2ad62e3a4fbc0d303c22e342e695671156480494289f716f657dc06a8b8f0dae48524fccb7b13ef20d45c7494f86d6253a4f9cb6500422ee24f8ca1d16d127462b38bc2935b172c5dd49a3943a2dba4bfc3952ae91ace35c86b3032525864e8802683c3178c4b081e092db121c0f5496584ba0b5414a4961aa4e254e39a881e8f2b1364142c4b52a7612e2098ce1301c6350a069c5e303aa034c4c78131017a030c013879503660a143d2433b86de0cea142d65b2f761adc35882570f8e0a1245fca290bd9220621796f886130014184413181a61e542f181d502621e9221ac09f2962086624487c682631714bdd86b10d6e1f1cb2d8257132e04c439a8785131e17840cb8219296210d4333832d03da1de44fb809e8f3b0f2c44047958bc6034c0ea879d131e057c0e181c10f2922061ea97e08f2b1e543d2479d817a27c23cac5c52f761ac435b87c72cb6095c39a8785032e265c098832d03da027c9f093e70cce1de2069c5e303aa1e5406980c92b8a1e744d687a48f3b034c2f1879d0f491e564fc80d28d274b8c02084728af319ec33f81928acb1d5c3b28a0a872315ac2b38e3886930f744b242b786c60d946bd418d824615e2069c0d32a4d054e272923481a7178c0ea8153077617140da80bd018608242f08afd117e284c10c8075031a034c0e542198aa65cc43b2875b1415063605e80c3041217143c285e1032e10d403a81cb072206343b289a327a90636a5889c904ae39ec3498731268105be3b5855282a7054c0d582190bc607542f083bb032e0d244b8886f117e284c0c6800d009a0f7412e89530f2a0a740e593e9136e1adc35882b703264efc217835d110226041f4816f10a6172c4448e5f1c6e15942f648bf8b8a1e142f08197003a13b44fd859b0eca122c3588e7a831b178c0ea85e102a60eec1a4896103960f0c1c882190dda21bc4b8898109ae06ac5098a2b009a0a7450c92770d6e1ac43e38553257a1de41ae818d110325fc70d418d87d2214c44483eb1b5a397c0c68e3686935cf44f9930282a706ac2f181d50bc205840ac815f03860d24509800d009a1e5412e81528f2b17143c283bb032e290414e82f10d6213ac7d641538bc607540ac815f0692284c51581c109ae3cdc006886f038605842e28785043217840cb8a2d24ee2204b9882f114820a0473d87710f2a22fc6a6815312da38da440c5430927041c2cd43498bc607540e081c302be05640b085c50f0a08642f083bb032e1394ab1859b03da11e4520834905e21c242a68e7b0a361a541ff943724c61de41ae9491145a1684249888110f6215445683e907d6384a516ce091aaa262c72541e183c2549a4b0c9712e22258210cc5e3043207843d249f9832e178c0ea85e10b86139450d80c92ac6571409689f914435cf420f866f141d286ea6a8ac6941f139417087c7082a5fd24fcc15f038208244e8c1ed1e210786ae280c903aa07843ce89ad903e1aec2f0876513f61544971960c8f3b57140ea81e112e2207c35d80c90b860eec0cb816102b2070c1858a1325c6581451594ad29c61c9c398847307f310bc0c941e1903e1e14ae285c30bc2065c27295630b36121c242820903d6078421a841e84330fe42d085a30432558c2e685e303aa1e740a1816102b2057c0e181c103da26b47248da11c0e37644ab83a106ca29b46a996ad040a5ba24d6c5e303aa1e740ac8161032e0864ab1815f03da070c1dd81c1041202f404f8597073a0bc430887090bc20d241fc85a10b7e139473d869509ae153428d80d7286e3cdc3bc835d05aa26b469b89571bfd26b62e683cb07d2212c900879f28e21b646a7479d87f216842d182190b9a178c0ea89ad1b42381c1d0836507960f9442592010f3a1d0cb9e49ad843213942f181d50bc20eec4fc43f98bc61e942f181d507f205640b081970432558c0af81ed03860eec0e08209017a027c2cb839d05e2184438485e1069211e42df84e51cf61a5426b854d0a360ffc06b94371e6e1de41ae82d51d4a22b445b887b10aa0fa424989ac87f3178c0ea85e107f2072c1ee83c3043213942e685510e861e7448a92011112242c1f589d1135927e6981855113e71adc35887c687f3178c0ea82190bc227cc1fc841f0b7e13941dd819700ea03cc04d859b000a48d49ac43f9aac616fc27285e10776065c07680eb051607ac08a83970b3625243078011083e154428e83f90ed2035c22d8b0693e7178c0ea82190b7e13942f083bb032e1e142cd809b09161ac498142198432167c2d0979d1b3a0f2c50e884b240257c472249f1818608224f6c5930a992726275855084330864a9349c784ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc909854d0a3627ec5258133286e0044145877904c6524218ac3a50b4a173c1e483150bd22934545977a9ae343c46bf4cb3981638246718e010b9a32ca6b2c3631ae135667038ce312e637fa691cc4526223352581cdc91c36362c4c6c36113192c063548cb693f327e49e2892b1a462ccc581830316662c0c1d185a117120f145804b0381a61684581885311120fac6854d2393f216842e683cb0bd622dc42a96a71a4627e42d085cd0bd622dc42a91e301a635563e58cd69a4727e49e285a1125622940b083270b4217342f588ab24025dbc3a180d32be2348a6a9c3a307422cf24fcd3c50b42354c4fc80b31aaa1aa46ac8d510bd53566456887b2992384a6aad3c51aa627e405985e3121622b4458887b0fb61aa4a648497020226bc1ff807d09ae49dc6f94b3382c23bb24fcc5a1173217342f588ab24024a144fc95f716662e3a6a9c0d319de242c4559201250a354c69ecd3d19a5354eafb8b3319c935462e585cd1c25352634586c09a7b20d46724d2f874e603265bc3a32eb20df465b4d2b87965a9a691ca9719ad3456107824c96671b5c5994d11af8e2e5a686c3d9266d3416af88c9c99fb1ccc28d4cf386d650b2481c36318b10c561d28cf3062a53a43f8817b120533ce8f383a5062a0604a74401f8db6007a674ca2b004d33665a78b3f167a1ed45a44ccb9956329463287b518e117c62e685f10f3132e62e58d0a996f538405a95f4951f15ac54789ae9967278c9408e78995315ac7214ca7979e22cc5a84c9b8c7a1de2648cd6b116632f2348c6910915321e35286a9189131ee35286a919b9314e513808c988f159c72f46918d220e7261dc3a3074e33fa545c1731ddd29ae5358a8a8f2f013c3cb4a6f83da29ba095c3bb025527b60cd972e936716b44d9493986ca24e218ac5a51a550c2618a83088b1f163c4f6497f876a25fa61cc3b528bd280e2ac8a02933b15744ce4a4987922922617c0d30159309e22f92de8f8b09743e2457d87b215f21a0c3d9068130461e88d748c7b191431e4aa3874a2a8a1c5c68907152a461e48a9097d71584bf94abf87ba2afa4e6c3af139909f62ea827c8623113c1884bdd878e0f2c5b34bd18ace167c5e84bd9874e0e946144bd5878e0f2c6aa4bd186ca0e845264bc9885e4fa25e3c6a52e652f163e58d1e977b5a9c65a4bb59242550c1d0869526063672495c92b27892eae04288be96e72ed45b98bab07523adc4b3c25512ce2e625daceb71b152eae75b8e0897273adc6e44b61823e339a582c3a3138928b66dc894f1bdd1a7e1da869e92b3172c4ac492b96c2034c4958a2d1a9e355496a8cb2945b28b458285cd19f20e8c4904b0592b6255c5a24a2d945a2ec2495c0d316c216844958b05196a22946af4b05925616840698b610f9632f41818b66925716840698b6112562c142e685eb116e21545cf8b92960b2c145dd492b878e16842e5892b0bd622dc42a8a1d173e33444a78b02973f0f1cb534b939d6e342a5c1d5f117dd2d865b08d371bfe034c6718e0924322e325b0c5a101a6178c37684d717062d8469c4b8385ae2e0c6a186d722a92e0e16b86db22a92dce75b8cee96c33adc7094b4b823e360a599c0d512892c763528d18960f2d7436c8bba960b28b41818d0a9607478c66f4b01a6125ed44d64affacb61ce40c94af989125f02024c203009a01244cb4a27807e289a57bc68d1cf52bd63b6855295e70924a11824e95e31db42a84aed96a600845b74a8b96ce2ce40738bba8d3f483c34f406d83e65544b12824900da10a405e8a8a8d3f4afc34f4aeb8a4606aca374ae58d060942571c75b0ce90a5e42d9565052d2b7e0c08fc295b318dcb264ad382ee438228ec4e50a3a2b4c0464797a46651543cb451d808a010428e4ad380d601bc9344ad18ec2064a564c4eb15912b3e9518fb106ad2b360ad8e8895931d845294ac38eca147a55ed38515562af2560c1f704952a7e06f8a9e94d72b0406f8a6a9583327c0718c5694e300740079711000d1c361ce8a710e1a154255ed6fb02c92ae63c386b315892ade27e8fc295670114be54aafa8a61532039c07300d2093a396cfe72eca060c3964aa98c0a4f62552c59514e12a7e0708d5c9533066c95d4a958b362a4e34586bc951707ccaee9240950b420c8a18173218d2a0e0bf908094fb4274802817121c129ee3b584728c875d2cbc1813e85370a6c321829494f35c043594a778436058c9df4a718b265c2c1ce4a6f804e148c04f4a6b81c2357a533c455089e3fca3dfc5670246179c17e87bf116d299627293ce94c729147134a619d5a278a521ca61148631da530c0e101c6313252dc73514b624ea52fc46f008a11d218fc2e50ebe0f641b5944b063e296eb6c931494ab058c0ad8960949f04bcb5a4a4b89ca153403c939494930f2c1e28c70948f047c7274935abf224d4b5b4a4381be34e2507c75b141d28fe12e8e96947b38246c583ab182d28ee1d383a5187928e65b58b911626590c5cb4a358ed64f9a517ca2f178528ce0229232945f2c845bc9643179d233e1d383a5163d1ab646786ac9457066c6884a1989d61aca300c3bd0e621802069c0d32ee925864b080c1004d27dea8e8b1b023a2dc24d1c7410ef125162e5921491ff40fc80780f920cd187e8e491c7213e463428086310dfa18320fed00720161bcc80441e182c6) (ReplayFast.packedGroup 6 0x5dd408c849719fe1f1493280d50d92251464f4497aeea0eec00482ff015a552445b8855115a10ac2d081190bc6125c0ea8f6909324b8409582e30f0a39ca24cc2e31ac5125e00482ff03de02b4aa488ab250a046423f83651a4e25ec6d6447f80120bfc05682798ac25ec20f7c1190012168417f827903de04142e485610bd222dc42a8b51160a2e2219dccdf173e34ca0f7c5a103de11fc0568b890b9215841b181510bd2293445588af06e620e43f5833903160624102807d022e0cea23fc1ef056e168408285c90ac229341d08b7884f35dd408c80090b420bfc13c847f076e125c08285c90ac217a445588ad240e483cbe48b39194e1e14ac8826319b5125e13c85a1020a17242b085e9116e21545a88b9f16cd11fe17f80090232168408285c90ac217a445b88550d6d11f61e38b9f143a3342200cc4b173e315a13cc5a1077604142e485610bd222b421582791ed22f0c171c2e506d207cc18d96a1254909e608285a10b9215842f488ab240e5f24456920f032e09e41ec825d16722de4b7a8bcf14820bac155c9c705161f1213cc1050b4217242b085e9116e21545bc8bdd143907be1e28b8882af0b941ed81991482097c1da96051349046600485a105fe0464056976f114a1d3cbba81571aaa0bfc00481192eea055c1db890b115a483c05685a12ede1d0c452827d135607bc3c285c50e6a5eec30d857d187d07be2d0976f0e8615f42d081ee82af242c45888db0b4202b4bb7874f0ac2055c4d582790e6a1f2cbd8835d093634b416a806c84f317342d08d2f0f96378a0abc9bb015a168413e827905ca065cbb787430b9a0dac14481ff02ae34bc62a415785ca58ec1db819707b6506cb0292e502ae05740f689b7042e064a13cc90b116e215445588290b425dbc3a183cb0bc62b541ba83e906ba0754172963b076e0f6ca0d92e502ae057410281ed0556564406a859714dd095e39a861b2f7507be5e38cba83d307cc4b241dd93ae506a08cc0090b42242c45288b710aa264408c87cb198d0466004890b116e21544c885a105fe02b4bb7874f02321f2c6b941198b425eac36492650b42242c45b8855132226ac5e240098b420bfc05694c70ac217945cc8a810bce22b4458882310f61f6c46d952703d20bccbba825719de02cc3548499092e1bec565827902022a3c939857f08fa11fc32781dd007a07bc03f88090f52002408c82e30f4d095e2e2819707720bcc3c585a1015a1584a6385e71162236c456842b1156224c39a97bb0d2a24ac6e4815103e60dbcbdb95dd14a20c849698e1b022e095c26f952b0a0e141432686fd0c62100438f88e7269a1bea0f4c2ff015a531c2f295270b4215845cc85e7115e1fac45888db115a21ec41187f3147a362c5b9892f19de02cc35483a903d251d454784990df62b2c4b3847d0c9e19e446886e496e70efc6c58dc902a20d84581818926061ccc08b8695132e148405081e4925f02b4a638b99278a24bc67f8d42925f16842b085e711564a144bd8e1292570b941b592a48f4f05243d345e585fe02b4a6385a112561794a93890b115622b490092851fbe5dd449787351cf60ee43c293c50c3756441b5868d255257722f2c92b05fe02b4a6385a10bca242c45588ad1162480494288230fb63f7c30d8b73125e0bfc05685e5121622c43ed88db115a208c107836d172702cc35486fb04f259d40804b73816616840808a8f00fa2dcc1b68b931a512dce16b85a116e634d435486832ac209e230dc90b1156480494288ad0b42186c67245e58b4215842f24cdb85ca0da466d82df2ab924ae17f80ad298e168448588ab24023f7c4569285125e0bfc05694c72eea4f144d5892b19ff271c1e987c49257242c45688ab250a48042d0892a99f74d8cb78813e8bcb179445588ad24024a1430d8b8e98772a6409f4add8dae2e3a442c73511092a2e0918bea93f31d3ca31448f891e14124d2c36b0e6a07fcb6c825b05be512a497c61b1b7d24ae69c861b8efe11ec36b925925861314298837f0fc9173e6d6899d1cbd171e1eb8a8c85ff034c545977513f2348c2df82ff0b8e24ac1d185cf1c9e186c6ed492b81a6335467d861b86c635922e7c5cd2612167c8fb8e448b8f0efc2e287850b7e065c272968b0e662bf49818d7b0a365374360868b0a2e171c2f0892f0b9d0bfe4fc80d3151630ec69182ff1c9a16fc4958e4b1c9e172c30d492b934a0d8c4528cd485ff4f144fc8a8b1a460bfc2dfc3cb078a376a17fc9f91516348cbba968b19e6034c61d83e510a6222417f8e57125a392a17fca8b13f25dd4b458cf301a630ec1f28853111221443ed884d241e20cc425920112561dfc2e697b90f3e1d0c36485bf0e262b746ec8baf19fe368472482db0f7a0fac17f85ed0aee05fc3f1826d0201364659981d49acb159cbd84d2392562ccc9e249a587ca214c44489a4925f5a2c67983e51096481c9008d231b2220ec96a8c8e8b9f29dc64b8ddb0b9e24ba679c3651ac929de1e583c9192d08063af83d9032e0edc1b5834105ca596c6798a772776064c0ad82ad2d2e0804013831d04c60c226c9c6d72c1d3646635945d1ba536169a982d29af70e8c1d08cc49ab30f244974a8baeea27e449593c5166636f45458e0907a23564bce8ae91aeb1b5c6ff4d59877e4c0c6ff869527fd2a2e4fc80d31ab116fe2f083dd09ca)) (q (ReplayFast.packedGroup 6 0x5194b2e80a1022e55da4e9c73b03b92746bff8e1a84bf097c78849ad89d204bca0344bb822e06ac26f84ba933717344d646bb8b9a32e2317cc3d125a30ca2ced60504b50fb63ac862e87733adc4e9859d073f1a54bdd433b8232549c19d839f16a6254c59d8b67074647dc5ae439f8676549c08c83c7073e0ee461783bd0d7615849818b7116f2167c1f643b9878e354c1f3884b24023aec5bc439f878e04642e089532f761a541dc80ad0b9215844fc839f16a22c841d18a75260e02842cf95a517850e7e2b085c9078e1b6412b8921073e4b741d18b0b1ed22cfa1dcc1190b82254c1dc81990bc2253c4d8839f171227444cd439f8b9a515c4908915074622244f18b488677549c08c839f067630bc1de86bb103e254caa493030e2622b469087f32cde2fac5f281172b890cee1cf9527067632b41d18d2723ee347a19dc1190b821e140cc83b90e6a5eec34a8a3d015a1584aa497b1115a22dc1ae882310aa290465e833b07465a4a520c5c12f761a541e593ff177928f608c85c12f761a541dc81990bc2253c4d897db147a214c44485ed0ace358c9ff8d56947b5a9c8f18cae873f549c08c898b073e30bc4a985c92a9222ac90094571b590e7e4c59527147a36b42e68eb723ba24842cf8695073e0e8c9818cc8947b0f1c4c581190b825eec34a89d3147a02b4aa488b710aa5a9c6854a3d823217041dc81990bc2253c4d8833b10a6222462385ec944757143f5922493f316946b744bbac5e12ea4f5c56b0bd9275e2d897e881cb1a54b00403381ca01740194985896e4ba420a8984938727048024115871204521e0c3c107392706533860c9377401cbbf84491ff526ce027841c935701e40b349a5934a26ac0c081831f9126ae855817d202926968bd909102fe3fba4d0c1092669225628388952c51008ebb4802320de05e47df4981ad7237e24bdc52b0a6a0622283c5d30a0d259e34796d292a30e2462d49458aba2632497c7e10325242e0a6960e91cb17844d848078376481c42596a68e3b239438e4305900e0c12473c55d2d3523461b18884914b0d9491f8a1c80930efc2e2947d0091226e23d882891230e9c490488587965d0243bcd312be1212623d887690531744a4f4809874e26cc424948a8fc30f64107836d04b65c123d3c5b30a3d1bc61d9889a89ff13fc21b46a18e26520233cc5af0d5202d4a708fb328e918368c691b908a2401a27fc69d09fd17a612e83d913d51796bd084d315cd13fe33592a3059912661d68e9a83d30ed40f4431590a62224aa442ff8c66183213ec151029a31aa0abc12b17e6048c612412b823a047c6ce411980120bfc0ab8e530ac2382408c899b1bb50466004815705fe394ca9387851c12046413e8c2b062a04ac24c431582ae002417f8e531c1215843db8da284fb00240ab82ff1ca6549c70485a513de0e9445687f3034a43c408b8a471b460ee439f827c8233325c53b8427062a2a346d18c2b023226020abd52702ae002417f80ad0ac2095c6de83cb0bca2ffc2f484ff0b3e3754b65873f0bda5ec445b835d10aa572cb538cd489ff002412b84fe8bd333ccbd845e58012169427fc7cb1ba5095e2b085cd07a21d3c30d85712a8d055ea93878509fe17141df85e50bd219e40ab82568cf3549c00484ff0bca17a42b083bf0b9a19e41e586a10b3e1b942f688b7176a215468e96a719fe3312372c5610f6d1adeb5686d7174d1a8618187cb116e21544c88d9a8cf315841df80090cf25e7498186950bda22c446d8d750ded19e60048d7f060622b421586a11c025cac38986791cf51a861df93030cf31a54bd48dfe8bd3158400485e9079619e408c8a5913421bc496e87430db215f46284679801219e462e814d2c1e1b5c6cd46798b9a002421383a106ca5ab436b8c8e8bd331d40a68d752c1d179617f80ac89ff1a842b095270f0a002427f819907b617941dc82e52b220dac0ab867919665e2c52d89c10de117962e680090bca16946058bf307420d94b5686d71845179618188ab115a22dc90087f310aa17a44c883cb2586366a27fc4ff110a045c2f285a514b22f4a2f2c5e50b8e0c0c7778c7489ff13fc2d28bd31816109c5f944ff8bca171c63a84ff18b91a8600482ff1c061a843e58e468cf35b2c39f868d063a0a0c954464d8e26077230dcfdf02a227e22f4cd711815179e1b587e08bcb30ac2e38bd2865b0cb40da45a182a20534633450782a21d3c91c4497938637920eec3b503320f6c1b582e528865b6418e960503fe0c2412d81dc88ff05444a840a7814e2242181c5c9144509f61b4944284f30f1c50e41ef85aa0b2208cc2e506d24d82036cb1b29c22d22004c2ff001204640f780ad00da09f413c83630606337a200c2b707d10cee8f1833a84fb002417f80ad0ac25dd40cb85e304fa0f6420082e5076e4eec0ea97b106ba336c1318d0d000a0ab418e447d84c63432200c06d001207bc08c847f06ca0c0c668427d80da002417f80ad2a9222dc42a88ad241e168413e97750232100423e8497093317143c283b704ad125e64892e1173e346223ec47d0cf6349a036c00903de0bfc05695491162236c2b085c92eea046424b84990a0e34bcbd8835d06c637bc39a82d5093601b2283c561056e5ec224cc0ad2a9222ac942827906c634cc4bd8de4892f002417f80ad2a9222ac94285a104fa) (q (ReplayFast.packedGroup 6 0x4a143ed970f0b1a036a03fc5e303ae0c549e2805300fe389c73983651ac901fe9e2805305e6262c376856700fe30bc02482d70bda22c445b87db10aa09e46778e130e7e248cb3c8273220d01fe091811909be2fac4ca856100fe167c3db8e1a80ff158418188ad116222bc45b88230856236c3f5885504f2386c677812317d6141412a83a90e261c5c03f8e7b0d2a029413b86f705ee1b3c36a8189000705240014315a78a014c18a8b0b12f10c564cd8119278a2f3c5cc83bf062a15c40824315a78a014c18a827892f32c844bc8b9893374f14029899b17322f0c1e38bd0944b0f1c51242e385c625a45f748bf85c635040c68d3a8f2b2cdc5da8c54873f2a7c1cf45bd82862a5a06dc5bd0bc659e436d80db01422b5c204899708f21e5243fc0a1018a02fc43f80fc81b71b6cb3c8ad70dee028423c86952c1a166a03fc07f01b622fa4b7d70f0db625ba5dac0e301be32725cfcb1901ce2c325c1d77319c52dcea0996131b912d2e98294b9135d0e7e1cf8b649677419c830852b20bd2c760358166960b12c47884aef881e56aa573cb4b15c304740918c0e923f15fc262463d894218f239fc6d90e7d1e5e2de851f0f2e146a2acc74f123d134e2ac84d295af172caf0461b8ba6186a3f0c5ab2cd117a630487e08337066c2f44a3f833228fa387c2e31a49097e089870e8183030412f47bf8b3e1efa4a4c19912911a4e349813e863f080418f47ed83361fb232ec5d70cb926c62dd89b085ff00e417f4aa19986101a17bc2f705ea2faa547d8051b2d2a36819915a85730bc415c414182822a8253dc6a71cad287e09a816d143e333a53bcccf0e0a334253ac74703cd25ce5dd8973179d299e1c481b494c3389c70d96431b15254e4a9961294b7427417d91be94a314bc8624a4f99c61a946764a4d8cde4e9a523c43f14f52906862914f0a5a452251ed0eb238214b48d6498b9cbe358c4c58e1a942b1b5c58349f99a1e52fc72f49f5878e0f2c5f749ef9fbe47cc55345f18dae17c200fce271c26007c67749d19d762e0c5f449cd9be620d46dd49939a7a33ba48fc91f1fbd00661d8801890930f444244953a4122b8249dcb1d1a012476172955c91cb591c6e045798af21de2446ca4907cd1b7e03896ae88fb067423e4317ae9a0b4a14fc317053d184e6f38fdf1ce517967048fdf1b7901b60368ba889a7167c50184df111904d609a93c489a3158448e439589d2293a192d3e7096908e62f786e6826b046409a82390bc65622132d7a10bca134c2688a14826b178c3d282392d961cec17982e307ba09941b783250c261b7cbba92a72b4a04d4b4c935f06420e54b6f46138472184cbba426584725b2c39d82f305c65dd4ad286130dbe033c953836f064a0a941328abe8c2704d444545718b7a0664472453d842619f412742398472046229ad0191faa14d47fe42b58b0a4f7211cc2f305c6178c11c81d72cf6264a11cc2f305c6254c2f181d70c26170c3d2836f0e6a27d4733828b2d7610a410897bb0d6a1abc05683dd0332158429e83770e6a0dbc2f184d9226a418411c839505d20b4c56b819284731cd43c2836f076e0e7449d831d056a06ac11c8237237a40e43bc91b9200a4cc48b097a28a7b170c2f187a52f761a5439a836f015a1a0c04487790e86576421185610b9217b445588930a7a14dc0a8857109be3774bd48de89353382c36b8e1a92a70bcc17185e32eea399c3d287351352178cbba87a50b865eec35787351cce0bcc17183dd2d760dbc21495c3042227344a98aee939b093c33e86e692a708cc11f8952935303ac076836f08510b3e13282ce8737438429a91a4860f399c1cd41f983f25b5c183498fa33a14d486c4819903208324a9d5dd05911e761318f10826f139409b461387ba263c733828b2d76001a2e0c6090c0a1d8a25dc6131fa900262468008873f039c06f8bb8867732f4c028d6a85c74f14029c39f0676346c6a181190b9a2d5c25d80ad0ac2095c2f68d29115a0dac0298be7298232c44a996071a81014e5ab84bb015a15842f688ad241e10ac12b8d29076e170c7b48d3b0b3e0b8c02997bb0d2a5ea469c44bb8b9a034c4a78cb10f3a60146a085c12f761a54a388d3884d3085c02b405386d60b941ed8d410b4617340cc8cb12eb6530474a805317ce1c4c34a83b70b863da4a218269097634ea387c70f05e1240634a8900873f0e7c19d8b6b1b02255c6c5496b99a655f46e349238db62b2a480c4792e1d21fe06a800689973844c028ce48773222443f896a873f0e7c19d95270772305c08c85c12f761a5426580ad0ac22b2c39fc6db1c25132eb458e1b0b3e132c70943b98772549a356c8ab24023aea265c5c12f761a5436d97a684d3165c134439f86760e7c08c85a50996248c5cc44cb899624044ab895319dd132e08c84cb1732449c48a88890b4a0faa265c5a507d622c446d87db115a483c3f988ab250a255c0718901091a172c2f1873f185e158436d9295297613342658acb0df2028423c84810d2a188c9bd970f118a2744356473f8b4a34641d98a61135259743c8878f252a343c05081170d2a1c4c67b84092d9112ce259828d26250e7e08c85a51d6e2eec4f78e690b821cfc6858255073e273239fcc2f103e1c4c39f8e5f023e2faa4f7cbbb076655f46858c2f0b9215844f7951524fe22b434a87130fe6) (ReplayFast.packedGroup 6 0x34c076803b178606345e7403b8f6e159c01d81271ce503b613880a506ca296416e85e1003e0f7406983a10232170c09a81970bc61e141df82f701da212c426885110a620cc3ed88890bda159c01d83911bd22f0c72f83c505b621fc1f589970aea15dc08b88430f7a0bf4129826d0e262a940808e7b0d06166ca9a807d127e11da16ecd65194909c6052836509a25ec2137c119003e39ec07686af0d6a096c54b40ed826a100206dd6b72e4657e2052c5e30c16036c2e682dd01da02941378dc704ae0d8416d80ad09ca384407b86d7106a31fc57489130bc215cc3dd84c508463042137c119077e4f141378571015909be1df80db0ac204946df86d713062b2a052c0ed05ba036c1718c2f015a02946e3935106062ba2052c0db0efe02942b38dc119ce26a470583d106c20b6c1d48ae9106a4ffc2bb890f0d2a1f8c41188331cf609c413786a0814b04d49e2801f0092036c2f688ab2402264c052814f8d2a39ec3b282b8814b0ea42e685ed115e1fac45888db115a208c37b80a50df6193c4d486d70d96167c6df8a5d07a20d8416d898d2a8e1efc0a7814714e90ae61ee83bf0f0a065c73d87270ee21cc43b989fb05e20ae41ce821304c6092412682b3144e001a171c0ed01b604946e38dc10b3e2a2c3898e7b0d2a5ea46df40ed85ba036c08c801f05c60cec05683011c2203dc63f95f701aa03b407581eb2d6e37ec2b58baa8603046400f85e3134e0754afb80ed01d60c0219dc2e301b6046400f856102623b1c2f68c7f1156480470892590e860f642e1820f00fe5c54062813314cd04c608c801f077e269c39e813127890b8e16e80db0b9a04d408c801f278a0b8c61780ad2bee058406a82f726a2386467684cb0ace0ea436b85f11d465ea497d8743293a09cc1bd835d0f7d0bdeafb80ed02c2170c2f1875f29b64fa44fd94b109d60c3c4cb92e32c1a12d435a86af07f21362171d3c50bc61e9400f8119026a250402482e305ee007c1ec81350eca1dcc3b88cfb062b289c68a42e3803e04642b08135128201244cb80c5017e0b7c1718e7b0956296c20342e3803e1d9454b42dd85ba0b8c9e286cf02310c0e36b8e1085c70b8c06d8b7b17220f442cf856715ba4b72171c2dd003e0b8c9e2430183d62b3414542e39666041216ec0db024a2dec08c801f05c60c045cb83bf05b90c0606d8ec716550b8e09a8119003e0b8c5c88a8b0e262e5c4a0804905ef39ec35a86af04b6083c03f836d125e289c52b42e381b60b8c63c814d1352583a171c0db0b3e171c59540db81b60b8c6e4836105ee168c08c85c90ac20c0c0a88afb115e288c67742e381b60b8c17bcc2f19de3544c0242e38b46007c2f185c90ac22bec6778cff03a9036e5cc8119003e389c4a08a8119de0efc1d480db1b920d8416d82e3015a296464085711c36159c09185ed115a22bc41188330fd60c0417e898d0e261c5c0a781471cf61a547098acb014a1b3436981e685c7372408c81350ac205442f688af0fd62c0c0c481171115036e00f85e301b6364405640db877e046400f8a591902036c70d82dd934e1cf4098d3030d5e096c03f40db8ac217b445888db0232007c4a0813500922a2c3898e7b041e0db435a86af0936093412d8a2700ff0db41e984912939014eb238b7a803f4f1402980db003e264442687f309de01fc425920113a1007e03f801f278a014c69c8be70b4a13bc3f988ad07d5036e03f801f278a014c1718d431ace2fbc6af85a509de35a42e587f32fb622b40b089e30ebe5cf46b1407f81b601fc08c93c50bc630bc05682d705ee007c37693c500a604c42cf856703c60b7206dc01f1abe172c9e280531a860d9403f8d67023230bc19d97b104aa5e4203fc0db00fe1584376801f278a014c16b85ed116e21544c882dd804a457206dc07f0232178c16e80db0f490b7608c801f278a014c0988a03151622dc3898855103e264445f41319a765cfc6ab407f8ac2007c9e280530f6e350a012c6d71a71007e00f807f12ae17349e280530262009416e8c0c804b4f14029801f0b9a01fc4ab86ad13c60f5408c85e3004a158418a4025804a007a1eac2dd1c1509e61b6824c82630f5427787f10db227fa03fc131003e0f542e693c500a609e403f84ef1a62257a098c119003e0f542e693c500a601fc4af8915122e222442a899113c617ac2f681310b461584367cb970c5f0954056427985ba2c4a098c2dd1721036e2f1894280ff1b8c583401fa78a014c08c807f0f1606341d68279003e036c617801b026218bc27789350fe622b44f5892d1c6d18be2d1878b023218bc61988ad1162038c90787db252a1e3c44c8c20826327e461b40db831a25a406d8c36803f09e49e2805300fe0eb42d1878b026230bc00f8959024e342a098c27900fe4f14029818d0d9e0eb42d1878b0232178c2e48303144a22ac7098131003e4a14b72951501922402367ce1b078e049c687930b185d09e603f85a30f164f140298b9904f2214c4448303077325cc6178b5081b704642f185c912d2158461985ed01c61b6c45594bb15964a14050869512dd01fe2f181d700fe04649e285e301b60c5605682f78f4a09561df857081b701fc18a93c500a6158406d87b71c4d036e2b093c500a61edc2b087850b9204649e281990bc6384c098873f0bda52ec56583b9115622c4050869511be)))) (q (q (ReplayFast.packedGroup 6 0x1bfa004c00913011b5600487208d9f002441646cb80125bba35dc00917091abe0048b628d5b00245ca46a380122eb22b6c0090ad91a860048d768ccb00246e6464f80123712317c0091bd918360048bbe8c17002465045f18012385a2f6c0091ac117ae0048e708bc7002471d45cd801238722e5c009191117260048c608b8f002463e45c380122cd22d2c00914e5168e0048e228b3f0024702458d801237e22c0c00916e915d60048d868ae300246db456b80122d322b3c00919d515860048bde8a6f002460945258012307227dc0091cb513be0048de089a7002470744d180122eda265c009179512d60048d3e895700246d4449180123892200c0091ca90fe60048bcc87d7002468b43d5801239021dcc0091c650cfe0048ba0853300246ca4247875e285a095c5db07920d8c0a5883b26220dcc9ba40b9982a02c47034073a4ca0b5412380b907220e2416a87c5041e0db434180731d1a0f4c1dc40b9848e499416a839107760e2412e92410f8a083c1ec80b909aa0f541f5867715b20c0420e829906da0f4cb92971500761d9c11f86c70a420cfc1fc812b1d050cfe12e82d52482028c20084910ac60cfa248ce591cde385473686a50cc910062b4833e87d70b541ea825d07d504ae0958c2b181630a45f98e8b18490fe660c8e2d1be2363447a8e2a87d70f641f5966b01190fae107836d049d0f56932824705aa07d4b8e82988773083c9b883d900764bba19fc5252c6e0f8a147c5f90b35091e1238cff06da0b543e2934900e201cc3b58a96848f1f1419f828f05aa083cba78246867f0b5493287c5041e097404a8aab2dfa4d3ca86833f03ea3c5431b824a87230974b899250870303dc70843778ba21e8448889130f721eec48f85368677153c9fc855086674c5484e43038b5e11ec26285310b010c0631b8f1485fb1e1c3c48192806700cc0dd42f7ac925b32178cc6718ee32041e887b2826b04d463f4271a3ee3422137c9c313825de4306426d801233320f6c3bb03da148c14a42579bfa37cc69a88871be105061d0814084ab36e48fb8daa83c716a4bf441c985aa5a8a0dac75914a504d663a8c772b3e3102093c3cb06650486b2a878e823300240e440d38d4e2d42052c5d514d100ee3af95ce804b49bc1c2401f8db20092004d775003e04649e282dd007604d400480a501a617341e581270ac215ac61780ad0bc204c450f8121151d04c60cb83bf1361049e05280d300124f1408c8127036a18bc05280d3024e06d401d813504ae04c46b992d5197d06d61e585cd007626f450f413182620022093c0a501a60f2c00493c5007604d408c801f185e250412b81270e0a35e2093d563003e0464ae2812d05160b740f5825d07ba086c16985ed0d9227fc45540d38012007c08c93c505ba00ec09a80d30ac215ac0568d990bc20486b5b882709f604cc1a440d3807604d45bc80a50012007c08c93c505ba17b4bd888b7056e215467f8cd1024e36e44d3873305be09ba052c009007604d408c80a50b9a034c2b0856b185e02b46608d7d300a57e43998d8881a7002405285cd278a00ec09a811901a630bc0568cc1300a09546c440d3814a095c00485cd007604d46b685ed1162236c0698cc1300a36241df8d8126061b5c94340d38012029409a803b0bda22ac900801f02324f1416e85e312820324ae295631b1204b416f8d8106924b0c2c68371116a5c3a004c03b026a002406985610ace30bc6d88cc925aa3692069c009278a00ec09a8119003e04841e585ed116e2154b5381b501a629dc17b91e3197d06d609085cd00120f2c2f688ab24021e7c36488b710aa5a9c01d8135015a095c0da95f1198d06d601d81350232007c4a089df24ca35e2090c1210012007c08c93c505ba00ec2e181350bc636c42f697b10b3e22ac45b835d056e215467f8b3319a202b409396a70b92137c6dc837f070201244238479031a36641bb84d929422d2a0c6c20f0d060934aef808b05be5cdc0134121801200ec09a8b7916e2167c3e58b6e801300ec09a80090ace360a004c5e30f4a04d401d93c5003e362c2f688ab2402046400482f71ada20d46c04009831a04d401d801f0232250466083bf1b06167c4fe8d8b0b9a17b445888db0b8600240568d810dae17c4bd486f90e961d1434a869b0d46228473d92c70e262fac2698117024254640da80a11695063601d813516d503b663180f71b55029601d81351b1500ee01d8a59014a03b413689911096214c9008889031a078c13842e38bc213ec9ca41e3803e046416e80a50b9a2644425920128d21d0c42988892be227ac0f185a32e7a13ec71a42dd81d65aea138c5cd0bd6168c682426d81da034c01d852714b202940c683b904da149c1dc80d309ca0e841b297b107d2213442988331112536c13885a3024e1aec2f54271823232a46f782db01b509b6625812719550636076803b02320efc2b893c481db02b437280a48077029401d85cd1322212c42992011112278c07695f10e0a3972076c03b0b9a02944c888531112278c0c6884b240204d408c801f0bc6075417b80ed003e04641ee878b014a17341b283a12d5a2644425920128d2195c429888913c621443ed884d106657c43658ddd157621fc16d8747132e045c3de82fd0c661ea438e418d807602944c888531112552405640edabe22eca01dc0a504e2) (ReplayFast.packedGroup 6 0xa6638181b328060822095c22f04620f840954205883a603c20d412ba5460d0c102814302560a6419f412b867204ac2f0837304520d0c117835d0eda153421d84dd03821304364819f0b9637f46dd8b8b1be637d41e88f370bae02843cf8d31034504ae1b9834300ee0ce4102814302561d0c19e8c6905ee374219ec35d067a20fc41e8805109e178c1e796cd0376196e2ec8e368bc714fc6394373868601dc19c820506e61db4095437386e62c5419f437386720d0c102814306ba0dcc14cc11905310dce2f081cd18422ff46048c1b0bae172c2728c1106e647da2acc22f067208c41a18077040a0d74b5e86730ce219b43db812b0bc2153426e84e5098315640e681c10b9637f46dd8df51be630241e885ab031e175c3bf86d72586243c8d5906509821f922e5c5a50b96308460d86ef2585172e2d283a510d638e48fb8e2e8b4b0f141e58dd08ab30ee42c683d52e7e1b3a095c165022215342ee85cb07aa1994095858c87c34a8c3db42998cca163453682988673446c1188343040a050c1ae85a5045e11d42f193f1039a1694118822f08ea0d0c03b820502860d7432d85591c7e2e946108dfd078a0e941f0884b109a20e43f983392a720b6c7168d9902d61dcc4d688e71c7115662ac80ac8cb7374432d87a31b9d196e0e68bfd076636ec30cd1f71b95178e2f186650ab20f522d2c231045e1eda0d4c3a52c3e542438986950ea64a9408b81a912fd168e2d883a507ce5a1442687130a6f1fcc742875289c71bf4342874d113d123eaf884d085d307cc17443798b5e10ac3f9966d023e157426f8379091e1f92240c5db065d0eae2d8873e8607134c07184b483eb19f40fa824c85570f6c1ab835303821c920f7c2df1402009a0cdc0030ace1e940cd894103ad066e248859f0606000c2b389c70d5a046415580030ace1e940cd83bd147e07bc73d93030e1205745094347824a193a0f7c69505560704001856709221e9451f83dd09a607bc0b096d10c9d07be12e834703dd0aae356859f0922066c001856707ba0c0c08c8575138e0a2cb4385cd024a0aac327430389a61ab429b830302320eac2ba4303831e1b5c2eb877f0fe21fec9009285106a1e6490a864f06060354afb85cc8337000c2b387a50f0a0f740cd92290c9e15d424085e1092204942e6448183ae0f7400185670f4a28fc08781cb01aa134c0cd864f1282167c424849088b3098ca66809f05924984931896688af05340a88c6c84fb1ecc13e8dd687530bd44f0437b8cb64f8a0e8ca8503a241bc0bd907e862b079c5c180af18150c165738ae117e10bd61fe804f2fdd0b769f2942084f709ec86f916b02ee3ff213dc27b219a05e47f4427b82f6060c7e8427986c60d94350427587765c82135c8f71e6d079e05880b30ac1053e1d1861907c903f670080b1181d037635a892881b30e9440b8ad480131a0c204847280071f8c25a86ad09a6075c08c857504d61e9424880490006193c09296d1029e02b2001c4d309221b5c13581d70d5a04643d2804901fa036406e80d50fc612d42ba83a90b4a57dc05680030f96244c961925900120df41bd87450e961f5c3ec87d5104609ec13a869b05ea079c27181490f0100264d781010b1a01f43418278800703f406a95f7015a134c24885d70dae09ac0eb86ad02321e9402480d901ba1f8c25a80a101f202cc4cb859f022e0b742c6800909b2109420382730dee235446c9201250a1fac4389259098a061c22c84570ca21d14240800285bb0b7413586ad02321e94024818d86da063207ec7e3096a1ab426981d7023215d41358315252a03f407f858d00fa1a0c3d2849100920c1413c864e860b1b5c1b0883524020c1218ac31509a61b5c24843158fbe23843f184b50d5a134c0eb81190aea09ac3e086f70df2168c34a86a90cee012473d859f0faa0d741b087650c9e0c5403f47d583ae1f7c47086ad09a61bdc34a8e7b0e260efc3eb88330faa480408c857507524c0c24885f12586048ca3b47e38d5a134c90c8490860b02844cb8117075220c446a86f70d2a09cc18247cb8fb6236c080849b00fa09e610782788e671ccca3847bf86d2217a395d0cf1fd605e48b642e9876a0ba4395831c8d731ae4205937c8f6f26ecbbf84550896469a301c6fd0c051ece13e814b19251cfe35288fb12f916de32285b6803f007c39f8d4284c30ef435882608f530f2c45c47a189ca13b409f43cd8e765fba134c74f06ed07fe1b482e507b606641da81dd2c0a07fc395825b04d20f323c7c8350c9d1e1e6fd8df112fa30222e7ce650b9e39a23b3c7430eb31b24b6742718eb21e1c3d1876717c209c23b3c7870f46344c3b381cd1892591c4998cdc8ecf1d9c3c3c1190ad51d9e3d18d13197658b40e6891518922014bab47598eb202b41d3949323ee1d3c66b475987961d6496180ad2c5a174ca3487430afa32d23acc3a7079647d23a3c55d0e8d15862b08bd717c61e8c5f091f717b51d1e1b2812314611cf61b4891c8e671bdc1be96e08e630ec4aeb4383872e1e143c48f572d620c72129c253070636120d0c10123d20682390c6052add12ee39084bb030606047de47219f9e43440bf907084734a9c11c471d92761aa453d4717990e31143538c9486370e5c002831a8e0b256c26841f983f2099c01346ff8d4a2272372c46b008a2192371c5d5029a)) (q (ReplayFast.packedGroup 6 0x63c1da922f139a243c90781b71be21e1c3cb85af08f6407a0dbd20f0fe602940668d7d0b1a0d6c2d982f7051e1fbc6fd85b12a121a5437894650bf6028415a40cd814a0ee405280cd1be606dc6fb85d7014a2e2c17b828f2afa03dc36b8ce118e6563c08e87f10fea480494287eb258649649368743078225ec26680d50f890f061ae82d52cfd033606683d105ee0a3c2d880a5036e37dc3a7847e867b029419e83b9877237ea1b9c1612bee107c477973c867b02940db8df70ba60bdc14785b107662e2c815812113d223f448380cd19c2481c90087f9067a029417b828f0332563ca2b8d7d051234d20dbc35b014a163417b828f09ca06dc63994db10ea243c4e6435b85ee0a3c05283b91bf60ecc1b98df71bea59b43f888930a0e033417b828f014a37d408f83731bee0d6c6398b8b133a57ecabe8d7d0e260774670437386e60ee605287a30b190dce17b828f014a37ec1d9835b18e637d4b3687f12402590c6be894f13990d6e17b8582836f02940db8b8a867b0cf46f9433f8e4220943b1433d814a246c63942f7814a37f46f98b8b0b1a073490241b781ee37ca019c3c913ae212c42692070065029617b81b71a9a0f5472192e1078e21345d280a5077238dc475833119ee32340e6828f10ea168c1f14323874a0c8a17bc1b7067a0bdc71b895317490cf60db83b9191a0d6c0db83d51c86029464682f7174a56fc1b18b3301990bde0db8cf7067e0cf40db8c8d05ee36641e481b706e6287217bc1b7067a323412e8001067e0ed41e0828f032e343406682f71c860e9c32d8d5885ef06dc1dc86d105ed0dce425920706e50f060cf833d039d0dceb098e36806717641e480332b310cfe0db8ba4867b104c19e8199036e0a3c19f83d51c850cfe0db80a500020e941dc85b12e32366491780cd0b4a0d8c4e2886b109a21d471c433d836e33da171c3690c390b3e1e58a1d109648041b285db084e54dc1b98a90836f0f2c0db828f043e212c90092c3059e0f541714339882e0822171c3cb1c6a275c67842cf851e0f541e5821f10964804961884d241e1fcc71a94652cba542481580a1022e1a54389957711ea363a10fc3a52d1106de0db83b9043e1b44171833901ee0b3c678433988260ee4368833d18850b3e1e5821f05c65a9c4259201240e4b542ed96452c4656640dd9537291a351c16780cc85c70ee436883391685087e1dc821f05c6073459642e3843e2e8c1d385db12422d645ce95f107822454b1b88052c46033210fc21f0826322c07b8e34843f0ee40e6821f019a5e5c4259201240e0e9c8fb83cb190a176c1fb9599037654dca4682e3059f03540a18766843f0e9c8fb8413107632120dbc3cb07720f5419f828f07c206dc71583a7043e033441d82ce843f5e5c42592070796104c641821f0bb60fdc0dd875f0b7a3512209c1cd077106de1dc83cb036e0b3e0e682ce87c30f2c2098ba2867f0f541e583e1067e104e0dc8b9a87c30f2c5d195e91c550f563d183b8878333d48fb43b98d9e0f541d091f707710e661b183cb074e233443584e115461ea427196ac86e7050c3a1886d01590d6e0e6828e867f0f2c1d2819f07ce21343f9828f2c2a38b442687f3051e58541d291f71c510cf696a8c8486734b545ce40a5814a0a3c19c8e431bfa0f540e6821e86731e8c1ea40a587aa02943d18e42814b37f40528e3e864705441b188e6814b2e942d880a5191a0ce42d291ef06450ce65d28a0906723662191c32319ed0ce600081ff2afa33da191c0010b625c646cc8323109a14fc0ff80cc864716c4b8c8d9907aa2e941d987f3241e59bcb0a94652cba1e4471c8e2d0142045c34a85b32a9e17ec15a40a58b620ecc1e497c91536109c05291ef0ffe0d746cc8d4d19ee0b5434f42f79c5a06de0db83c90372390c1e481b90d8a38d20dbc1b713b10b8e6a58c4f16b20d6c6a342cf991606e4641429984be0f02147c525051e1e8c60f428f981230843c5922d23ee306a10fc3a7043e32348fb8c84843f02b4095c3c9074e579cbe440cd9b7603346e78dd1074e1862066c7a30cc901de117833904620d0c03b8559254208a4111812b08ea11dc2a48543019a0e5c3c28589071a165c1cc878905fa1904205840f08261914562821f253e05949768323019e3cdc44b86dd13ee2d245a78b3d0e363b9a10fc1590dce2afa0d9d5b3054e1454bf7414f8d1628aa066c34300ee03340b2814f046208bc09584750672152c2a484770ab206cc2da840b145612140c9877305dd06ce118822f025611d419c80cd068601dc0b292ed253e053c2a48559044608a495081b3039e00742dc97f114560e1c16741b3957a06cc06781b114560a9cb3b40cd829e0d0c118822f025611d414c83390a86152423b81cd05c6087c38180cd01320a3a10fc339025608bc118847708ea15242a183430532053c17180770ab24a8410f822905ee00340e082cf051d0bde1a180770ab208a419c92a102b2087c104828b08b10b8e20685b5095e54d49d58208829f0d0c118822f025611d414c83390a86152423b80770ab24a840a7840d095e07540ac820905161e7214cc199270a543a0a7c1d7046208bc0958339068601dc2ac822925420d740ea821f02b211d42a1854b0a9211dc0e082991e6e1a8c1fc86ad0796116401382e3138e21bc2b5814f09950b3e245868f059d) (q (ReplayFast.packedGroup 6 0x4e542728aae840715a405241f98eae27220d9c3fb0a5a14ac8644139a1860fec297914c813b1a442cd4085810a04240da80790bf611dc027802702724c54a1385b9039a4dbc06b85dd013a1de209cc085036a01e408485fb08ee013c01381390a3206cc3bc41b58bf6095a0d9c00d002a1b1c0e680d68273021497385fb087e095a042c109008201ac013819d010a544409c836f0e764b9c06b85df069a17ec0e081b328620ff4b2d875b081e0bf40c984890a2d06ce035836f25ce035c39d81090082009c0ce894f05ca07741a781b3046e0b5caee831d05a60e34930819d04b6122428b899e83670d3c1b7810926ee07ec18481f904b5035e08481650ebe4dba042c109010a0db406b40858212021406bc1cd2ca10216042875f039a4e6a042c1cd0ef216e403581090082009c0ce936f0bba035c09f87a1036a10ec39b842f05fa02140c940d780d64dbc2ee87790b7204240208027076e080418c809d27ce163c06b824905ae03d453740d7833a085c1a5826715fd027639c819d085e150c57f82fd010b12242cd407b810a0292028c6730c920144113950f04420014951845b04160a0c9ae807b04fe015c9ab811b01ae2184148842103661a2c0c9929109162b243b0809d0e5e52c42268202836706cc2cd4291a6ae4a440f08193090a28ac0138267160a2be20f0cac90ec21c1ca58848703c10a0e06b86730dd60a0c10580570236192402893572a1e4a8c22d80d710c209fc339807b090a1a24a6a84b9252213b4afb830f039d0a0e10580570236192402893572a1e035c339807b08421baca6a81b389ca4a4206bc0d72a5e0014028950f041609fc06b82830ce601ec02b811b05220a4c06891ed03664a42148c22104fe083c339807b05224a441318051003a2afc324816508690a461058057023619240289357000a543c13f80d70506108403d802709d252ac2cd42838ce601ec25884a1095a1e7402b83e1004d035e10580570c920144113950f04424a8c141867300f64d5c08d80d708424a4427294d50dcd035e9518227044209fc14182c5058201ec06b80052b2a5aec183910c81af19cc03d9291023619240289357000a543c95182270442088c13f8283058a0b0406b82c7221a0c24148859b0a860d6a148c48705210b1e0608291800e073a141c45b26b909fe951845b0442089c13f82c726ba19cc9d3828327d612b413f82bf0586082c00280512a1e088c324867301ae107c212858b08b20b9c101829114f10b9e173830928dd109625684a1000a166c27586b3221a0c241ad43e1a522046c515427f85064fac1058223000a0144a8786730c92218421283e104fe128423a93d501ea1784a0d859b1432080a23ac673274d09fe32492a304160a0c9f5842507c2116c33993a710c219cc03d827f056a510425c8551090a2b42212c8610ce610940ad93a6884b0144a87828327d6082c00292a308b619cc03d8027012a0f849d593a7083f150c2a4953487c316d402b42838416001402883e1083e1444141810908b10a0e20f851107c20014028950f2546082c22d82230c9219cc06b8221044e109416382c3057e0c24101828308b3543c03d80270136015c08d859a8507042c14183d526d9109603d800500a2543c1f0841f0a32088c11380f30ce601ec948809b27aa1de220fc2230ce6035c1ad800500a2543c33983e100f60704212841e87c3082c2d9805686b70d6c1f0444d85220d2a20fc51f283a107a212c4e5274d107e95a8514823719cc03d811a84174a8c111867301ae0884113841f084a082c3964425884a088c33980d704423f8c8a181792181109620f92a308b6088c33980d70442089c8a7818103063efc1ea820b83564ec410584092aa2034220fd2a308b6088c33980d7044201ec79b914125220f5440a881286b70d6c25d441789ca4f9c2cd4413942a2c1c36d8b6687f3411c0ba904c867b011419e43f78db230ca1d7c3af182d0f8e0a68d9287c312ec683817502f23f021ead64f030605dc8634347868e060c56943b994fa0ee40ba817f1fa50f068dd9171030242821dcd09d20e605e47e1426f84de11dc05243af823e386a1adc17302f605dc7e24347a00a05ec7e9433da46616dc20e403380661882196c0310c4e114c42b431f884a029217bc6ed0daa4512156d4f327321132147c58b09d257ba132c11d023e33220dac7290369095e23a87b70149086ea9a9232836f1bf417f41a78aea17341a3849082bb099405240bb8232015e35683f9036e075c0d38f690c1a075402b87130e6a02ec26540578d5a0fe41e580570d5e06dc0d381dd0e0a15aa02bc1b7034e0dac17281d7076e065c1ec93bb055a5b640db81a706d6075c1db82e5063a00147b4860d08fa0c7c1ec8429020a2a1c0ae821b0aba137c0a185c3140a015a0d3c3f90d5a069c12b84cb0d5a1f2435d425783ae17140db97bb07f21a54356947309a106de356858106ca0e841fc83cb07ca0fe435681a79096480424740e5876e0cb2066c5bb0b620ecc3f9920f0de2069ca84859101c902960528dfd014a37cc05280cd1afa0cf4389835b17160bdc14783af19c206dc69a8257224e1fbc48785371bf50ebe0528b8b0dae03346be835b05ee0a3c1d780af121a37ecb6586950e6506de0528b8b05ee0a3c07b8c730332175c00080cd1afa0cf4389835b0efe) (ReplayFast.packedGroup 6 0x16ac08f84df0ba6063c0a683d71d325fb441087cf0ffe20043a287f308561fac3dc81a30a0a061c29c83790c6200dc1a684050f621c7a275c3d70dc5113622685ea83671db409cc1b30271138e3bb822089c316d49d544d1864225fc95244cda2ca45b42128fea899706fc98e44ad8cbe12b2264c4c923163fcc1bd917e89931324212834d234913267fd8335200913069ea9160897705440c54343a0aa0d0c1dc8ff328a60cd47fd4415882a39243548d08894f26cc28b839b8c0a0e6c00a92b087eb16a41fa448b86c247da236c54d0ed6095a234c76b0415119e4348e0888c710fc88d835288c3181433f8aee88b70e94bc34445a546458488f87c324ad0d7e221835f0459110e63d8dd90d4e335220fc41f23320c748cf441f883e10948e944158d4e1a9467c43d3a376470c1a791a88737181c20a848a86c30e941d1856086b330d408e83459b5e047c5fb426584ca15821a1c17f084a0c7484a9055213d062e1f0807b03150cb62678409104e11bc137806f01160c3c013931301361e72189c25d07b248bc61d430d893a145a184c2d506da1f14184820f07a65bcc746867d0d650b8620482e10b76169a0e2c59f038a134a185c2790c9e0d842ba426b8c4e00dc22241c5910e12420d7c4e90a3d065605d86a082f30444b2841558bf609ba05bc0cd121d02960a58de480bf017c830409d947a0e6c297852b21b90196296916880bf417c296904e80b740e47dc831d207501668309063069e417a018c4df02a900b679b8056805701947ec802b216605e4880402b80ca3f64880817f030641e487c802b00620162015c05f21fa00ac88191010a5600b2018c05f21fa00ac881823121e619840328fd900b6440401890fb084a10b4431886725064adc05b8443221213cc189897080b344040328fd900be43f40159103046243cc330805b006243ec212809d25b2149c02c409d80be43f40159103046243cc33080651fb2016c880803121f610941a28059885a01644314087a49610b202fd10100ca3f6401890fb084a00ac8818461080d016694180b70eea4422018c02b220601947ec910100620deca2990fc806300ac8818467080d00b63b7910a805700c4016805f010e230c464921d00560162043c031005a01947ec9101063a017cb1a8623220a129c203402d80ca3f64880831d0cee194c32a90fd21e6116c03b8250805701947ec9101063a1024016802b06b241e202cd3870062017c0328fd922020c7402c90f3081201947ec910102fe060c83c90f902124b8c03b84cf017501660328fd922020c74204805902fe12f49d9808720f20a84193810913424b8c0d58119099e09aa018c05f091a01947ec9101063a43ec0e280310c4e4c5c937840480bf01947ec9101063a19dc02f90fb08e600c403c81c5262e0c449d288c51186442483c9283243a0654279809d21e601649d9832d064e4a7c9d881c1205203e4829409d80ca3f6488080a500f22ad47838343290e0c4c96c8861061617841ee9427027a150c18681af0139071633b80651fb2440418e84730ca210fc885405f80ca3f64880805f27da05fc83c405f80ca3f6488091090c4a017c052c18321f1017e02f90fd00f201947ec9101063a116c03b90f300b21954b1a88c3118e487495b93b302fe0c9c83c804f25b24a7c293844309e6070498a93b11e6e073402b405f80ca3f64880831d156a3c1c02d865302fe060c83c90f92c6a230c464921d26424e1c88880a5085a442c293834510262374ad8816920a643cc0e2805f097a441c07190b7010e145c0158359a76240a2032c40706b24404236846321fa12ec87c818120f20194295852d0982442c9bb90b280cb44041ac846d220611a487d846321fa194c98b835908da440c23190fd0ca6230c990842d00ca019c03090b321e6414c960820f1025130688085270a5a50c485944bb86b211b4881846921f6118c87e822f21e6440431382ad27150d16880852b0a5a0d148854359a9ae440425d90fd069e440c19a90fb25fa0b1c203849d156a3c1c24783590159123e2ee905686b3440425d90fd066a43ec0228359091d12ee9eb806f2202199c88183fb27f643ea1acc52706b244021a2c345216512b603183371175123e98e90b288ff06acb6e447d80162192134c39f063e09a223ac3e10a691166117823104ad115663c84538c161e8c6518ca5074e47dc64c445190965e1a226c5ed224e13ea151c257054644d4115914e8547469412b914f054608dc20342a3a372194c31482a30899113e90e844d918658d2151c44d237a487447882a2889b019c32c921d26420a8c36d80a4889711ec2ff4449984606e461844478b66191a220c98f23010d66296930106b243f2043c441010d100e2208402888b11049e3440588821012221c4410ad910b6220842c814b110499e408381060292212c4510149107e22980a487f7113c0524081810202921f0c56301490e7e2ad80a486f7112c052434f889202921a6c44701490d2e22280a4866b110c052431d88aa029218dc91b16e50ab622482ac83df0f6c0f7403b87b200ea05cc0b9172d0c660cf8ae680bf017c1bd43098c2e17a2183c54511d10b9e1c6831a858f18ec37242c58f4602ea160c3a111490a4e00588f885230bf419a4283873e1e5213fc4cd0af61322133c46528a608861a3872a8417))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd208cc73b2b7503ce0ec86330c06513a05dc00b25ed01fe066884c805b07d48a740039e260464001802d0b8e01fc0d3402d805a1e92024c07b020100b6016811901e60fa442787eb109a21ec05d8003015a07540eb83bf132e028402489ef02a2062c0c485eb224204c4981852108021a540f2418982a22512098d1212afd01261f4884b24020122016c11901e60fa44259201000602b42e4807f005903ce185836500fe172205dc1d5023201fc18581d7022e000c05687a5034e1e2c1f4884b109a214442792011066236c3f5802d0092054445387bd03121d243a887130aba39ec34a818b0df618949a59634809301fc31780bb09dd00b60ca8fdf0ae1000e00181d50bc201fc08c87a50616075c2b2802d1226245c3ed87bb11b621541f4819b003e134c25a83030936071407f827f13f604c4ae2807b08461a4a016c7a50232075403f802d022e2bf402480bb0a310126255812309f500b60ea811900fe1e940eb85c50f0a000c02480bb09de12ac01684d2817757c43c7404983aa046403f87a503ae17143c280030c5e15c4248802d85b60f1455382c110a21c4c46d8e7b103e1a5435886f70d921b541ee89c712924a72001c1d500fe000c05d86cb04f209b41f2884b2402012401681950ae220d425540498f4a02ec0ea800304da01fc13c86cb07ca214446d87db03ae17142f0819909ae126c02480f304de289c3d08cfd049103ce2e283bf0f0a21bc2888517260653746a440498b8a0efc4cb8afd014214ec080807d08ee01ea016c7a501760754001826d00fe09e436583e5109648040eb85e1026200b44cb80c5017e012406a800707ba141c091844c809302843ee402d83aa17843d280bb00fe075c098800304da09e436583e510a2236c02483bf0f0a0664a1389710492003c513802d038e0704079828703de1ddc38682bf04950a1e159870c805b07543d280bb00fe075c001827904da1b2c1f2885111b617840988249009e289c00781ab022e213c3f58049005a0b5c1ee81cb0286061403d8683148e09bc3498287057100b63d281ef005a1dcc3bb84d91cf65764143c42f050d09263d280bb12e2509c02485e10f424d8c09f8af10a9e0924b4383dd05ae0bda124c3bf0f0a071c0798a9905660afc0f7846504910a1e3c9893f050d1496341846e8a3f1dac09c44db80ea4ad2228ca83229d101604d809525110fae16a9662875b1e8c2f843ab80f614a21bcd67328c90bb626f855d12610b7e276809281472a34051892685034034b6d831d238d09868e3919307f646fa054cf8d1f220c7474e40618766522c48288db10fa23f494292010d4a1df42d7818f08f6517436b85d70756496432e9127242a4de442386f5098a02a41a5853100c203a43e9842c842b2e345d8828116da0b145d783a704c22cbc41d8b7d05ca0dac16f92070f9a542c1ec821485bf0a045b682c5175e098459783a708a10a0616f8baf04c22cbc5c683a105022ec42ed86b685bf2ec41d68261165e015c5c683f3059e2ea2130cbb100ae1e8c1304281971a0d94140426180ae2e341e5826116fa073458b8baf11ea2db417189d71689098602b81cd162e2e3449b83c506c62ec41308baf0f920e64435884d0ba62ea443a810484c30984140c2c516d909865c68261175e1e8c02b42619762015c47a81cd162d09661e4880684a35b749f74217919a2de417189d716a1039e5bf80e716a908565d380e716b507d68a383fb22a1063664d826e81d70c2403940dda7ca096203fc0eb22421e9473f80ad07da075c73d836d00fe03740c68a0b0d621bb43ae867d042e19d42bc87c306ad063605d800304da08541b285d312421c3a06ec1d700fe0db405d80eb1cfe02b40cd8cff041e0854136840523e60b7a03fc1d706da015c3d280eb224239ec05d8e7f015a0fb40c6819b19fe083c1f4826d10962134428920110461f6c46d840507d62e4c20089a701ba1d7403f418d86da03ac3d286d50dda451416b969f09ae45ca075c0bb03ae0f6c075818d03ea0944001c0030acd07d60eb87a50b8a0efc1b683db033218041bc8a27018607d4026826103260bb414041f586da085c0fa42818f4a075c2e2860104c2096c1df878506da0f6c0cc839d06aa5c540e0821703261c9c73d881f05022b9426d802c86f304fc1bc8cfa84a31e941df878506da02ec02482d704da0b7c42888db03de289c09f8cfb15321fb43b28af683df126c128418d817603ac4b8942703ae1e941b6819b19fe083c136804903de0b7c51388511a2a236c24d40eb83ae0db405d80eb031a066c5998cff041e09b405682df1096480420285198bd6048c2b844058ba60f2c0d1879f0e861b2415542df87ce0fa41e5821586ca15c20c6c0bb01d61e940eb89970142015c1b682df00920b5c0c6807b02021f7c470849b0492094410a8c5285bf1e940eb89970b8a0db4ae28275017a0b7c36a86ed09ae45cc0b990e6831b075c3d2899706da012416b8ae5144e063405f86d50dda135c8aa40eb8f4a075c202804901d5063616f81d081d710143d281d7132e0db41ed850703362ccc10785190d060634aef80bf04c603ac43784d705a6101c8459095213e4e4c1b292cd2131146605683e109b24272283c2d70daa1bb4842440583ae33fcae284d70daa1bb4851437985d616720d1c5d3079647d4a3441878aba) (ReplayFast.packedGroup 6 0xa13ec2df000509ee4b1800284f31384001426dafee000a12fc32d0005024e049800284bb111c001424fa71a000a125c48f0005092619e8002847b0b3c0014233879a000a042c085000508c63688002844f20dc0014223a6ce000a109c7a70005084617a8002840b081400141f58752000a0f7c6b9000507b643a800283cb21b400141d7939e000a0eaca7f0005073621d800283930ff400141c7afde000a0dfd7f1000506d69be8002835f4a2400141a78bba000a0cac5b30005062e2ef800283130734001415d899e000a0aac5f90005053e2fb8002825b17d4001411b8b72000a086c5b5000503c62ed85d91cc9035e00185dd08d102d600185b50cc608e203bc533000501c64728e1a80a7014c5cc4051816a2c4a011c0030bba1542009c0030026084c10783bb0b72065c011805100e21d8c2e0861700ee0a444b2811b0be6089c112825680ef000c0098213041e014401187630c2e17043d183bb019201dc1128ada80ef000c1088523039a083c0b48213077616e403b822304621da4b3b81952b6604b40d7407180060734009820f00a205a40118213042201c429193db283101de9ed835a80e3000c2cb859100261e8c16a83bb04ba2594928829b044e089434586bd0942062c13740518006008c00982130f46084416a89c7077609743ab807700e2035c028925105361acc54940518006004c03b80c90bf60142038c21304220b541dd800505fa25945628ab90c8221741cb8aeb0a9601c206bc0030bba0eec2dc81970b3628ac3d085232fe101de00185dd0426084416a89c7077609740e685b9032e08944b2967703da13b495382a72fba547a011c0030026084c3d1821105aa083c4e383bb039a16e40cb80230bba035c03b822f046608943bc967703da18fc27682fd1529035e00185dd0b72065cae28ab9253e1e84a58859a80ef008c026805180060b5400983bb039a035c341927704ae01444b28ae527b6057403b894681af000c2ee85b900261e8c10882d5138e0eec12e8297000209bc11386812cee07b40a786bc804703c40098023009a035a011c00301e2008c00982130f460eec2dc8197046608943bc89652cee18fc06486bd05fa1a2c0d340d780060734107816904220b541dd825d01ae03244b2911b044e095a06bc35b021a09bc93b922301ad043614b93ed2ba503c6001802300261e8c1dd85b9032e08bc111823112ca59dc06480f108b209bc08d923502b903c607895b3223601c2078c003019216e40cb85f32469008e00181cd0026083c0b48211138e0eec12e81970b22164c12f839d058629bc08684e92fe257140ae8023045e08c404d402380060d6c119911b0abe0232009c00301e2008c0c480132b8a17ec16a815503921a043b883a90686453a009c003031217740788013039a06d49c291d90f4217ec23641b58006008c07885fb04410626001802301e204cc00981cd02d202b40da81bf031205442d08c5918de31c41b289891fd906d60a68189038e591c74c83d7240e212c0da89f116f5071e0df81b5038b2de42138b98837f06fc0da8b39165627bc59341bf965206d60e4807a833709f40a8814d0b4231bc52481b883133f540e483e08047000c0788013031217ec011877704dd008e00195c507765fc416a81cd02ba000c3b997ef02d2008a0c4c00305aa0eec12e81cd03124f6c14a823d000603c4137825705aa09741dd81cd27b60a5400289c70b72065c0cd92ed00ea04fc95a8511034f17d42cd419b84ae0b541dd92512a5e0b320c4c00303121a0c267800301e20b5412580051582271c09983bb039a16e40cb93db0be649441c88aa90d7a0b3434592ed0b3604fc3d08511274e01c20c4c00305aa271c07883bb04ba07349ed829524a20014a89823d00e213540c587a109fd0576ad993eb2ced03c616a8003002605741dd81cd01e24944b3b93db0476074209cc06f272503c60788133077604e44b280c92e3904e60788189015a004c0ae819b251653f409c419b800608fc11d800501e2062409985b9032e02249c994fd0ef217ec2fa94670c7a11ba078c003138e06241dd825d039a0b3416596a907265fc414a823b047e17d4001806901e2509c99592b50b72065c28b859b0a26157c52687788313000c009815d077609740e685b9032e17740c480410f42153c2a8806f290a2bac16a829524a20014a7e859b256a0b320c4c2d500060eecbf881cd2d52004c0ae825d05920e3c575806f0aa61db40e8415d80060eec12e81cd02d205e4b2882d50bba042497697f1059a0b241c98a8882ab0b5412741338f46000a06bc55304f602b41f08475069a1102009c0030f46004cae2807280e311cc0ae404d8bf6000a009c003032e09741ec83bb136e07342dc80130266030c0268041009e0a74ba180710eee026e0aa800280e3000c027804100160f6404d81bf01ae1de42fd80711552199c192407184ba1acc038409b801600341ec825d06ae4efc3ae818900160654038c301062d004e001836d032e09741ec83bb136e069c9b180730f8a0b54064819b002601c404d85fb0a7a4c4c9f7403d807a51220d3c36d032e09741ec83bb136e0d5c1a8875d072e0c4c039819b8006032435985fb13090656959843d02b9062e00185b9032e127c460418984ba1acc078866905a5015e0da80038006015a098c06f00d6)) (q (ReplayFast.packedGroup 6 0x5ec8a740878cc2021a1fbd321243a19849d9815108590cae32a832b089e4e0209cc26f027211ba065c0472faa032a1f7d3d525250f964cc87e0879b0fe40c0817b2089093e274824e877f013414343bd81920d9a1d4d60f16550e7680790050a563fea1cdc1cd00ee5e7c15a4113822613c21c9c5530159000e001920c872304b4a9a438f87d247f431a4017825a005a1bdc1a72d7a10c417e8ce886cf04340c986b330050d6e096819c86b30e9c1d28c0486a3453c528915884ab0bf4205800082270444089835481db36246dc80ed04aa2fda076c18901d909561d28254869f080c84e42ab8d92083c155431388e2132206fc0df06250d3638e841507ae58821a5c655097a487446196350c4a18a43b990b8802f043417e92910326005c242964a868b14bc0db4343aaaa005ca44433585122fb218acd411c22389c7038887172d0bd603c8256811f023c1fb8be885a72fec6df8dc70eaa36f214bc297009a088214bc04d052e309c16980930b22161402282c9287e0cec1f08315011a433c25c817508fe422417a908e862b0b1c16480ac852f0d0c1fd8335052e05d418a846521990a5e1a183fb052e01bc9f78465211d0d0e8658175210e4fbc0378297809a0a5a19bc33716350cf6b988ae303250cee164802e817709bc05d8256820f18444ea81f8807f12dc111803f2fce514c083433797222f045e188f516e10cb6535904920b606048304325979e32ac7348d1907de36e218ec8052f910c5e2d885ad18550c4632a831085ef0bdc1414315a2f205d486942f785ee29aa028c315042a01445a04313991e038c628430b821a12e217bd49314850bce09685168553069c19d429b8b6216bc7244127971e049c5a3420587a60a443799369234e14b487141f583122c3a0e5c18b039507c6590874f1621074e70886a719c905c61a282f302460d620a7c84106cd03a67f58adf2009023e36b86db17dd020eb61927b03e10206086866b0471018e20581b480ab0154026806306f646ea02ac055009a46a2031c04d2011015602a804d201210948dd405581d20204047808303ea0814951913b021a074c8e991c3093a053c02a80630f8602b429790ee80c7197c0e981a70b36150c877833700c6206c45181710c2a42bca2a91da840b07d40748081011e074cbf392bd28a6002cbc98107049507d6040919f28a6436cbf38527254644c4074810d011e074c08393d500aa12b437e87712341041e3b594b081d3020404781d301d213548c740e993ca069c1858205001a002c95881070c0a106428a81f4811f3e9c7b8863b011d020e0408ff9203618ecbf392bd0016035c432408183a602047fc8eab20264024041901d28aa3f1c14d810d093a053c02a80e9034e166c2a181751fad0a6e3228883083a003400589e5020e0a6a041d0091d56074c04180550a8e053c337916106164ac40058204829f043424e84c08107404c8048eab03a61bf4041810d093a4a8c7f080e90a4e069c2cd8543036e3f5a074c0ad0f8614bc7eb40839d56074c42d8fdd12ea13cc17f8fc713ca069c185408185ee0c7403d8081010646ec07481a71f3e074c951913905520c2c10290a9001a002c0b88107029e4b3c876430b894e1eb2154c1a70a4e0c748dd8f9f03a6043424e859b27aa150c02a90ed095a05c437e90a928aa475a074d231227219543e189e50d3a447c87684a920d2475482082a9012203a2181c439086e181423e4301887210dc00b977685ef19dc20f42f5869e427216fc72127ad0b4e1f080ac859f198c9534261874a5ab212ec4e52f5d092605d92f704ad083625c84850dcd076ea9a8028836f1bf42564147832a29920a2d09507f6427a074c0e9028a051c40c40e983b61ebc3d5881d0fa208340a580e8812f0bbc564816480871a947044029805209743b58043009a073482a8244808700a40268097099248cc9d4881104ba0554099877706021b0c13a80ad0442003c0e780431c7a26941f080eb2db6104a04bc02904ba18dc3b5812d02aa013400092fd02661dc435e86170d1654042cd80ad013a4f340888a1080530b3c026809700521e4c55493d680530b3c02680290c0a19049eb826e80530b3c0268029012f02ec1374043812e0ee2014cfb1059e013403782d30d7a1b041de8249011a09840148043008206dc20342d38c1e4f5a0dbc1b7238242748c586fd0a020bfa0dbc2030c3e0fec8ca81b721290b3e02687710eee0b3c23284cd28a60d1a167c6372efa48cc0fa800b2445097602682871466015a122c4c9050e034612280d08177097405d92bc84bb0b2c4f2800109ca069c0ca80a90b360e6c20e89b300160972165d055083200bc20d86052a52095a164c1a7032a147214ac3e1063e4692143c2c9050d034614a914e807f132401f80d1011a01ac0b740d189920914264803f015a0234035851e8133032c068809904450b2616482cb2319037e07080df1a9d0b368b2916f07f645b2165c335234d0b26143834f07f645fa161cb9f1611029e2d580a70a150b064f98bce857f535457c425d832a0974054800d09250676086819d2499054e0d3815285730f2ca388c9c8567139412742a784da25dc0f2429da0c60c747dd4153832a054a14dc1a70a290a5e8b2833522d10a568a48335228d0a468e291bd069e46aa143d18b234a0d2c8dc4003880a) (q (ReplayFast.packedGroup 6 0x11e408986ed024e0b0c0cb859b06020f848d84127804257c448787f3024e59bc22a411381ca04142e986d7063e0084af889130f7613142bf847912221ee40f880d501a60c440868113024e11541cf826906ee14e4594874302860f64222800b06aa3df41758396824f57c448b885508b5044e09681050ba6039436b831f004257c448987bb098a15fc23c8915100a07c406a800101a60c4408683e10c365f241bb8b2916121d0c1ec8445032e46c42cd800b24c6044a072c0210002034c0828b3117660c8c0728fdf16fe002c0c38b19032e109c093922f16dd039659880e502090c8e082841301ca523210bc04d234907c618f95f10dae244c3dd827e81a706640828021031204cc10b81f101a62c645908b1b163e4b5436b889507e615841e88b1081a706641d281a317862f3c517811f06460a24069889c842f2f7420983a9089e085c191444f874a174c3cf8921121e2d94be68b5e87532c645908b0d163e174444841f183320ea458c8b2116362c7c0f892d507e615841e8c289161d0ea63a183a906461d3c5bf8877088d0c8e5e1832317110ea61d283a92d1247dc4268bb92f9a2eca1d4c57d145d0c760c48b1a81cb0c7448a4021804204145cc83a901ca2cac1f18b8e81cb00841e883db020a2e3c072844d809a0a521d4c133172e00840828b99089e2d5c36c962d0752243c59587f303122c4c1f6844c889f0f440998b97089e06640c48b1307da2e4451c811f051222743538b40889f2e645958add07530084082890b173100861e88b99089e2cac5c786d700420ea47768b56889f0f440c48133129e39fc51c43a9828605841d440b5a37246f406b82cf016a198cbcf820c87a30f445cc4031873e00c21e8cb7b171e175c36b83d102661e7c5cb890f122a2014b118b2b089e062458980cd809a0332227cb8f0bae0f4436b879f122a2014b118b2b121e1fcc5cb8b912abe0624589444daabe2e42223cb111702557c5c344419652364c5bf42179642085c5e7443d83122cda21dc3b725e910e61c381be886f07a4009442d825a28ac5374425825a25721cbc12d072e1dea20fc3db01c901a6034806b039506a61b781a88533164c14c420d821a083220ec195158509a61e88268851f139414743f782ba21621f6c15d10d10fae0ca891880971394025406780ce0fda1e6c77d09310cde0f984d085c305741704005800a0cda149c15d0525021e0338086871b0574a92403b86da00ea1c2c15d09650e0e0ae96f6868715041a1437188de0a1a174c36f05d103c62ea80f0869704342f74275823609d21a2c1950a3506a62d881a88533165414c425386fa094a19cc195155908e60868238866f0e341c1431186220f5c1e48b9886232cac1e58b3885e70fcc213845285bb36c41718d0e84e71b5c352947106e23f6a0b9c3cd04e6412c0b9905c850304b42c9855705f909ce1e6905084d71b5c851418789d6061a132d28b200908a60c0907283d70db40b441db8d06097a0dbc365120506ce02683b8834f30ac4688bfe833b37fc07b821483370e941e591f72bd2374a0c5c3e10d0615740bd818106ba05d405990e321ae09ac01e9283080e23141128385217d05d68138085204901c6099818908aa01c4be49207100a212c48a8613074e2232098cb811806379c5228dd480eb514c95e8075039503963e1869d039502ee08d80e48147389c2338e1a8097062c0ce833880730fb4207851103d6064c91a82be80370db43b6826f04ae0044099801b00723f4c871804b04520d42025c04b046a555a025d0bf0caa002ca7284072fca18a41a596350542231416b880b2a4500e60cd801a8023069c0088af515e21dcc3b6800b08be149c1b7822f011608ec3d08407005a012c01c80a321c244d48df81b72381028e0ba90bf21d20c4486b404b8146429a016d09f237205d48714011834e2bc413783b9009e0dbc3d0400b8eee002c0268257002202b41438045011a01ac12081b280231ddc005804d04ae0a1c02281310119002e0268777005a09bc02580bb094202a400887c30872002ca1f800105e60ee205dc011015a0f8401680550eee447c8dc86f32379012e3bb80bb005b4a2c008c777009a00441208c27005900460268777017601343bb80a904de012c0d3836f021a1db43b98001002228ac2cd92e30a860ee2051d073213a42941a2907c8097069c026813306da0dbc3bb85910b32165c3b6877315e201e414080a30136012c13281db00a9012e2cb85990b2212bc067804b0a05099604d910d00f2165c09980bb00224ac43028865009e4e140c4840700b609cc66c826500f63f0a051c0790482309c164823b011a4f949f7938503120b7c25b80a3028a2a841324281834e164402685970b321ddc14080292a6a09bc120802c8503069c2c8804d15e201e43b9876d06da0dbc3bb828104820b7404642818176026c03c85870b2e04cc00884a310264ac488e8faf07d61814432804f04ea107c47f82810dfa107419b904905fe101a20ec281083a412427e9060883f104c4fb90a2883b0a0402d96db01f22ada19bc33711fe0a0437e805b080e03e417f8fc2802304340d384e503ca292c0ce80111231106e6e4814b1901106626a80ba882b022c0448026880b33bc68786e10ac1100623d84c487fb137c2ae850484b3053412c43fb84ba024a1fcd141218a) (ReplayFast.packedGroup 6 0x176c1eb80b3239a200c36480d506da083c392961083230674099802101ee37fc0c881a519a63304b1187fd2de9067601080f7058a06740c88ce5034b008407b88b311fa481cb118dbe83230e0401041778d52293a061c02100260b140618113008603dc0ce86a51c21010e0218e268187044c00982c5032e0a2421b93db009a052c0bb8169288a0dbc05e80c30026046c17383c12e3a52ac14686df0859061e014800b078105de872828d2189052e010841b029603dc6df413198ee31fc640827318e9049e01083c92c32378c0de8dd2820b0084abe8835121e1fcc0f6955f19cd03c64b5802080db0084af4806c81b3298c010407f85aa410a036c1b9187901861d289e701b1014e1ff8344804301b4093806d00a62c4c03f8021042a01845c740538312540401080f1020a01fc036821516560c440e780532a96053409987ff146e483c5ab8d110512004a078c02100fe01b410a8b8f01e22cac0c48b1300c2049e0998b9681e304b403f85d70dae008410a847b0efe01b40c8945d1b26243c48981430f761004211826d0a9e2e4426e949680ff2e64036c13300da23b4078406d82ee01fc18e8021042a061cad1890910aa241c3fc8177033e14fcac781bb02620b8c036407f804208540c395a312122154482887d0b5a1a940d28127160214fcb04889d25c2028408b8021042a1cec29083ff26f22d1c0ee807e834b06940fa81bb804208540c395a312122154580853f25c22cf45b4807316a506960108215030e568c48387f92b1e049e0c48126830f05dc5e08187170e2f3c0d28b1f1ed22ddc21e83a1047906960c38b87179e0f2c0bb8bc1004208544dc8b0116ee2d3c39d892a830f05dc5e08021042a0f140c388cf163e16bc4dc853f16ee212c426873b24021fcc0d28117038e04147ef8bce830f062459b814b179e0d8c0bb8bc10bb6591c54880ad07425a2c5bb417780420854078966f0ff62424ad187f3109a0e94b448bce81e303c4093c1271612008410a8b1f2b46242442a88cf138a4b845888b0d01d62c846958560824f008410a81bd163d03c607881770796049a0bbc18901e2065c0108215166e2ee416094991b262d3c0a5801305122e1a078cbcf01e2049e01081b9042903c60c4831081cf10bc33380e585921062069c68f0dcd0256026917280ff07a45aa40418c0a18e4ad54033804e258404a8278806349ac9b28370804304cc020803300622f3c010818907da2c82010c041177600cc018802106e6041420f844c804301040198189164200845e78031171214fc026807e808300cc0c4802102660f2c0188041127a2ee458c89d7168e23d45b7808305c62dfa041c53f073221342e981ed0159010601095f1122e2154bcb8b1f074a47da019c1cf062200cc5dd8b390bb2010401080310bb20cbc7b48b8880832de4096802100622874213884b015a481c98881bb1712050c3af9394806700c4010803300820e8c96a8b31047a2dba020c0410026104c073836515da2c9a020cd53164608f459e40338042561c019968b04e100ce96a8b3109023da45bf403181a600cc01881ce806700840208d530066020c5a389871679020e0698021006634ac96a884b1662481c900883b2a165b34a9b948f291a2dfc06a81430e861d645ae40318082034c019802100620b5c07a84130dda4164162976305060f2c8fb8bb303c62d1a018c041004200cc01882c504025d8c04186d725aa272c1b18b3e8083010406981268083010401080d3006605dc0e795010192104c0738e6701ca58c4078417781a60084019841302ee03c60788b3082ef00842ed917d13b60984b568b0d074e08c414140e781ce176c4ed96ad07422d4a073cb31164e0e844e540418042034c019803106ca0d8c020812708261bb4073818702ee2c9a0c3c0f500420d8c07381771662115459285d704060b14490906b074e0a0a0bbc35d2c1e050c0bd817727d22b3c80a4127839e044e0648436808300841b180d3039e5404ae280c9008210dc072404182ba1034020927681cb04b401980d30062104c07380f503de057408680e503c22f241b340e79652039c8be40e58286295422040d38312008401983cb01a60394078c6ef2be103965d9886b1631034e018802106ca0d8c0698b7f129e2dba069c13300660084af8891710aa244c415890f0fe61b5c1b18365031200c422381612bee0354157894f0ebe2a5c5a9408397662ee45bf8b470b52077a019c133004200cc018818917862c84b378a2f0fe6253c426853f171100ce5e1831100662d4401081e302662f3a019c1331786020c5908b3900422f3c5dd89550065020e0998bcf01922ce401083f316f207a45b38331177500c6082802101a600c407285d301e2065c041964702260c8c5bf8259168e2ecc3a3828916dd044e1f1810481070084188848d16621154af886d725aa5a742ae890f122e2c8c594842b10aa57140648a1d022e2c9c172836903d207cc95286ed224a1c4c041850881e3034c0e740e581a6041459c8bc301e22ce401081cf038a09642ae8b51022603240f4403181a603945e18bbb167203c4082839f0226049c06a831f00622e242228216824f041418f84df073e2ce4188959b10021ee4286411381ea104c3768a6b20d5039609680210002034c082810d0ba6039418f95f10dae07c448987bb098a)))) (q (q (ReplayFast.packedGroup 6 0x1d0c0568371081204cc02f82d700d602ec20a816d0216068caae83250256332a035c279284e10ec19f405f8eca1db405681970236044c02f80ef2e96190c24383972549017e3a18133055e017a015c743009a0dc42048a5f04ae4f6c04480bf019202b4214816d03464d242e7832502e603841798c64802b00ec0e7800d0ed6013400784650076073c006804d09c5003e04e8392801b00ac04b804d001a003c088931d04d202ca006c097001a0a1c2418056801b065c04b80a90b22003426582c9058e01ac9f28226801b1dc40cb80970152164408d80010626040c0068015017e5e4c0b381e9038d040e04b83130ed600040cb811b249202cc130839b2f3e5e4c09182cf02c64e14ae282b105ad02ce0a18191015902a6000835b249202cc3b58077015a132c18981bb015102ce0fe828700ae011401340978016000408d80791196025c4d5830f0a860d6c05d94532562041c02687790c0a04cc02d82c90e81025e000800f02224c74a29804d00b500ae08d815d0d0605944138109021e0444ae2802b04de095c205809702d2040c12d836d0165040e0cb811b0f120a72059c1970ef217f40dd843908c5025e0ae826f0816095c088800f003a07f4099815b0a9610bc1bd80d3090a0bac0c98773012d00ae0b281092b8a0444087882702060074341813302ba065c0cf811b05a6309c059815b0a9610bc015821504461e24ae382431e7d00ae0ae823902661214175835d0ee60dbc121823b26ba455c0158695094a408c840941f05f6203c07687e9071e04a2175c7792b8e2bfc9b6816d056e22344258131036d02ce099815d015a05a41b682eb0186267c09c84852b8e4d7405982d685d7165c3c482e704465ac40b695c705f21d0c07681a302563192169c15d032e046c1b8840b050205a41b682d30f1217f412d877885a7046c0cb815d06e2102c140816906da07f40998391018606ec24280bb037e096c1c38e9306a61d04115926326b90a0603b82810f8e0a7624280c282cb057434181fd0266065c08d816702ca0c3c3af8231053a0dc42c7826127ce102c749836d04b202140eb429d861e05746138227090e1052118c15d03fa09bc12b96bd081a150c12a835b004d07f603582f481530e7459d81e104620374295903680b709bc05482d3072206ec24284db00b6078414e80dd2a5a07f20cdc207092d0196867806522d9008655880208317066c010412d8316008201cc12d00710b56096833c85a704b43f34107825a041a076c0ed0041086e096821a8587588401042c1869a008206fc0df00410afe1698020855f0bdc01042a1825a0afa146c12d06190a1625d802084ef0de40104049809200820c6c12d031909a6096846c848f091c01041f9825a07e2105c12d04150986096841680f701ec01041e783ce008207ec0fd004106860d0802084b304b4b8d423d825a2bc2118c8ff0041085e81e8020842b04b45154207ac260082100c12d143507d6096834883e304b44f641e9825a0a120f0d6db0041077e3aa802083b723ac01041c5abd2008207dc0fb004106f68f78020837704b425741a5ac0600820ceca45004105dea4a802082c73cdc010414fad2200820a5d503004104d6abe8020826304b4ab44123825a54ea080c12d29a903fe096870681f304b444b40f781fe0082057c0af00410386070802081c7038c01040b181620082079c1010041037607c8020818704b42cd403f86de1de402686832f2600fa055c04d1fd500ee0e7803b015603cc06e80c281e704cc09a802081bb004c1628130815700ec0e780c30226008401d8c8118ee1b5c0618133188231fc35383b10f82006417886bf0dee15cc2d4837d11aa235c46c868724024a14411920f0fd6496432e88e304ee1e343a186fd015603e407982ff2b4e2a5a061c021189a03d437680dd18ed00ee010803b0186350c70980f50dda0376026936a81870084b2280f71a7102ce1588329152d00ee01081cf01ba03dc01d80ad2c8e36fc0e780dd0076030c01080ad01ee04cc6728e1103a6053474c83b103221ffc402920f122a1e34a9b87130e863a4a01dc02101ee030c05981330076052c2728123152e008407b8ce51b7e38440e98e0b2c460ec4afe414b825a1544091c7430ebe54dc48a880502965b3201dc13302865b343ff8805241e2454a9b874300764e140a78163104e048a0b1c12d0266046c000800b263a28ac24281d32b8e01520a7c12d02ca292c091cce51c22074c3988e0a8077050cb668805122a54dc3a181330402058c0ad830f03a600ec40289152a6e1d0c3ff920f1c22360440687131d2500ee09981d3007503760e780c3016604cc0bb8cef1c4e1a9c091875f1dda056c0a78163061e00ee00080dd071200ea06ec12d0016065c08d80dd037e0154ae3868b009a0a120a7ceed04021d7c0ae836d0d063a4c042825f29460f02091c0ad029a06440ae812321c215740ed8e1a824702b4091855d1c36209c58e83828247057419382a106da083c341808522da44d412f91b9213a19541038e1b1036048c0a74191804201ec1f0804d200a132c8704177832233bc01083b10d4e37241e78e1301c2176418d967107561ffc03e920f07061e442d48e1a8167030c0598e0919de05dc0c8c1331c4d05de010959f1c2502ce0618191004204cc07b8dff004203dc0bb8ce50042) (ReplayFast.packedGroup 6 0x5c3b687770026006c613800e8027004c1b6938480271db4012814306ba0fa442787eb10a21f6c42592070ee604cc011836f0eee1db4012825703fa1dcc005813300520eec009802d037e02f4291810f022200bc2288783042605fc2108d5b26d100be1dd81bf0026065c76e908106da0f7a016c19702364d8c94f936f085e00e2014c77703fa050c3b98133221a1b0c2038029005a42841b6929e805b1c5cb66871c80531b0c08b817f2376296c116402386ba06140798fe5022e02840eb81bf077608d40118406804b309c0f5836d02f201da011c6c32012403417d822c802f073c01d8133001a000c00b807b0052008c012802b809e01140744025a63a0922011c221005e0cec97e9785184e011405686090c0a181c322800f00ca0f4c102932b0ec60a941b286e90f8a08b200bc6830006073c01d8133001a005404280170046453c0c09080804704cc0428017004642740be80e9184e0a8a011c133010a005c1b1836503fa060c0c080e9005a00ac84f8c27046e08ac03987bf2132101c83e92c101da0cb431482ad2926021a00bc3e922da422c428817f0fb600b407983bb014206fa00ac221184e003c3b283f9046e08ac203801522de433c8b6912922d245d403388d2802b0d8c02b90e121ba438c85f90e92a364452006c1cf000600ec026802300820fe4001803b039e003400a804d06e2008c020802504de01bc03e8133046e08ac20393bf149200ac0d581ad006e25943618059002e45c202cc6c306c6015c22190e4806f03d401b80df03720a0a01bd05b00ae413a015c02d077606fc0158522804b00ec05681cf000601340208023002a09bc03e83f9046e08ac01283e910a21f6c8b781a5219e101c894916501e6017404881510292076432a93b3006e1a62012c03b039e000c0268023002a0034203802500ae4f6c11490e0804b09bc203805721c2435c87190bf0aba04b431380250805015e0bd91b9226a18a4195404180460054137876d002202b4120835080470054137807d06e2046c099800d0286008c1ae83e910a2213c3ed87eb030a045c0f58543085e03cc05081bf01f20eec06986c304864d72011c015001a0214137807d06e204cc21f877900462c741598041037e105405e802d8d8600b2020c3b707760b44016c0170781008e137807d02360444127802311022b3401581d7037e03e416883bb01a60f041af936c8057028406780f318721f6c42883e923c6049c0db4023849e043c1b8826f02d256ac09c804108c61844554935d0e820e1c11b9414802f0b0438b40158d060036026800d002a002c1334015809a0344189400d877e0134005813304de0b3403784f706ca4fbc04681d704ea08b40c34003839e00ec0268133002a000c006826f06e201bc27b93ef096e571416f400d8006002c000800d026601340cb811b002e008c613805b0b2213941a18779031a0edca5a4023809a015c049826d008a16444a6886506160f4c93093db05221bcc016401780160004099804d015a005c3a1916100ae0194022932b00b20a540c88365055e115c0a6873d18bd005e005800f0ef2130c181850f00b5000e006804d032e046c015800300c601ac011840b0942017c219843104aa005c06180ff0e161de202fc4a10962102c22f806b0266065c08d805f00e210bc0fc825503260fbc0c6868d0ef2075c04f829f01ea0aec1ea914080e30074099929122364a4c39087792b8a486c126405f894212c4205840d08be01ac099819702360dec05d825925261de2011c00d009a00ac03180030266046c137806f00464f6c06484a5061e1c840f895aa804709bc037807d00d604cc1138591090e02ec0388097022e008cad5899f0c2218144d140238d2a04cc21781f900461acc3a1875f02da2234425884f24021fac04e9207030a017c10381310149017e22a805f1995027615b9537036d025e08a81be80e31054137406b88120e34413806f061e089c4b681d480c700ac026877300c610241c688272ff226d4113406386de0d741f4884b2402481c006804d00221db43b9813300c5017e1c782b880070034099804d00be01c400187730eda00441b783e910964804903827b00c73a4c52480ad00c64b0c7ef806a80e304cc0fc926326da1dcc3b6827b05de01c415a81b52baa1c44206813f071206fa038c0ad07d2212c90380c91d260dbc0b68063110a47dc035d7c918d9018e0cd8cca80bf00ac0068133009a065c08d835d00061824308861703f202b402f806303624f6c923816d00d61de407f84a32b5501ae3a1825b03460ada031c1b508be0d1a02fc6170c220324ae282e125220ba44b84003805604cc0268003019207bc1de8279036a19bc21980bb0812268a001c02b001a013402f86050816018c137800327b6031405f806f2b5608e4013935d28de08ac39282d680bf017c217866f0ce619ac056835726ba0b5c12f80710aba4da202fc1970236064c1a584850812117c206830b017e0dec00b402b801a013412b802b04fa017c05f841480bf0dc420585530f8e1d0c049827d27d2095c03e82b50d2a1a3420a843501aa0694524836300be51cc1618c7080bf37948d18c6c805700340268133015a003c3b68765005629043b68743015a095c099822b00be57140eb81bf02da25440d191b7067e0adc9b6405f84ae08dc04487650eda)) (q (ReplayFast.packedGroup 6 0x2b201cc15d03120d1c0e0815d068e0d8c1f6811f2bf622743898695004602b4149855d0665008e0b0815902be337c15b80c712c1006600a85b12e3204d41d391f7003201340c4836300f6066400780ad00720d1c80281610406337c15b80231bd100e61648251005a00de08f834e805b0b746f4401980f609dc050800b07d2213490795090d2a01348b68feb096e120c14b4015874e47dc0c48015180e0d8c3e4884b10a2213c94287db11b61fac01683dd00322fe41f98c37006e002c03d8049050a03dc05080ad009a03541648216806f0b6c3e4884d241e20cc4258839250a0d8c1e283a702ba036c1fb8409015a15cc2b7857702a20f3401b84230102131c06a8252805b023c5f786f901c619dc0d2827f00fa01ec211815d04ad00660c483a723ee301c3e4884d241e0d8c1ee8019186e1cec45489ad03ea0a2c004816b051e009c439800106b50026034815f00f2002422680ac803316a41fa838f2c3e158434a871300fd00561d391f7031200542b086a703b62fbc0168bf906d6253c1728341015a5acc94885d1089a057401b8c370b52078c2ae84df06fe469442284bf003100de0ae84090a4900b61d391f703b62fbc353832706ca19ec4268851241e236c99186f70e2a1c6436686d313ba0db4107804d225100560c4801517f20d94184836d0dda023c04a401583320a240ee89f5011e2fbc38980e3105e5a12009c003031200140998199006e004c61e802d23ee57c401c837512260a24415817717d9004e00283a523ee00dc00180290266013400a80a10026011c73986e100ae0d941b18f8f1b7207fc6f7404780fa011c1f481a5109e035407187eb1ad60f7421280690286061408b961b2592002c015808c808f0d941b18db913a637ba009c04d074a47dc0998013200a3f9402b8e73008e002c00780551fd5015e2ae86e100ab02b41b283631459011e1c68409070a1dc4bfc401381ba01ec00986e1070639ca00ac3a5008e01f400a807a808f1aac6dc83a50342045c08f8e7300831cec3a94037800a000c0c4802902660d842458d19187a02bc3558db9006e0134020801500fa068408b811f2b4239ca00ac04d0006062461e86ab1b72011c1b78683070649dc00a80851ce6047c37081832139011e0d080f3200a06043ed885107d10106005807b137e068408b80e8806f0dbc0269039206a060c0c081a08053000c0028133031200a424580371cae1c7468c8cb7187900de0018189091600dc61581351a0100de23d81e7101100a60018005026606240cc802923ee00e41ba83a1074e0e945ec814f066a2fda014c003005202b40c48a3b008e010401b806d03be0f1460340378006062418b81a70b7e5c641f380371b45011e0cc80471856395c2d897191b460774144871317aa5a12023c06d078e011c03989f4808f077c0588d6b0d560a246dc402980060624014894f007201040238ddb03be301a023c3c506c6478c0dc884d18561b840f68e4e807347dcaf8894b06b100a60148e7f007200b41d291f70083395c6f783c500d900e61d391f7056e0fa4426920f03da568c615402980522f648fb8e4f1b460fcc72b4029805200b41d280b123ee1aac6dc402d97ee5cfc61e402983be09cc61b83f317f1009693192610e81006e85291cb02ae1a940b840058006062400d800518660f2c0998448800b06246198005004a0b144a78c31015a0e9c2e981a312421d0c2be8be8804b00141b6818918660f2c5fa8a1d109648041b283a1000a00a40c48e7f015a58b40d183f117d21d0c1554005831230cc1e58c0106c6478c425884d240220cc9078fdf015a00145fa82db005a002c012402d874204cc06d8c3107e630b2012cbf507420094014cc2d07e604cc618402581b601ec16480aa800b06641628c3106de00942b081e30d4e30b400284e5026e21cc0a3821b05920152012c36f058a30c40cc83b503e6008c61685a9071e587c34a8713066e59dc3a997b7008e29c409d402386de1cec272823310e6051c952800103760e444bf401b800606240cc83a50036008c0128133005200b410f884d0fe659bc01c8de31cba0d8c44280ad10e608cc0a382c90002002c146803b8096088201cc3a52d1200de426802f8fe6483c0d4402d803600b447a8a0d1ae60d8c04186e11b4900b6099810d074a06646f18dab06c6221408e86e1015a050472e84e50e2608041f58a208053006c0998023074a5a2442687f32cde00a4016811d11ea01840758d5c805b36ac0668da480530ed40ee85e70e763972012c003004600941e583a5038a5a2454e884b109a48043f9966f1c8a04cc73f829b1c9202b46b4978d057a174c0d187450c561a5c3cf86570e4500961e583a5038a062cb448363110a213437080ad0fe6483c722833902663922011c01b0266008c7348dad033a392c01282e31bc900961e287c906c621ac426884f1cbe1fac1f681ed050a02b2011d7190b6239a200dc01b004a008c16286ab1b5900960578d0a8047342c09a8e6880370f2c099801b004602bc0de96a70b6216ac14d884d10a236ac72e87f30fb61cec12395810091008e1e5801b1a12331cbcb8271109a07b43f9966f1a05006e49c88cd015e342200bc3ff0445004e03e8183068e0704830400f87c201ec2938265089900360f0817f2ea203748244003809a00340e780030076) (q (ReplayFast.packedGroup 6 0x1400181890012003400c800f0022001c009840b081a0574086813d004204ecb2d842f08ba00740c9848506f5004e00180230365001e00180050012003400c8011081610341ff8133001e05740868013031206642358c270502137427680170dda0f7414581f500d257dc4b08007060e00c4078879d04c6028414c803f0e26006cafd80a71c31006e08f83af020a386200bc10d0006066414084ed031205740078133003e105400b802d075d005e44e95fb0d2a1c4c57c87c705aa08bc3bc401180060014004800d0032003c0ae801300361a0c1b8801700060044304815d06e210bc2188133001e0624045801f004a06d404c81f70066281c32540258d2a1acc0a58b611139007e0018189005a389a008c15d06e210bc007810d03120bf4045801f03f200440c9848506962b1c10a81af019607d4b9a81d0803f150c1ad82088037057493b4019801a066400080190592092c2428a0f1442082c025809a80330134005800d0026062409980150032009400d862d008a0c84432830514c24984135401b8016062400a80190266009c9f284b7044e164415481c1038600a4143808100360b7c94e801f005500a603a8a34804f057c037816f050d009611f8237044a3ebc143806f15e5006603d80e8802b0944b6e801513424cd427682a8802b0c4c95e826e801b004c0c4800d00160134099801500320b2c122801b04a25b7495e8418803701ec074909d08ca051200ac0d701c900360098189009a003400a813d09ca006c0e483eb054e08f4110401b8ee61d943b8808503c900560998199003613940a981c70566107439b8729082227ec00a81cc8037063c00c8a611db6427413585d72e3a009400d80271c32381c05c85ab09ea13e422540278dfe3804b218d7e8033047c1d78e0101fa21e470c400d8332013400c8189004e00a49f5868306de0c8455993fd077203a438181c1001900a60c4804d03320064013802f0d0600a2017c15909da4b42014c189002601340cc801902aa00a4013826f06e200bc00882e70ef20c849ea81fb04321052017c371087e28a2014c02703321c4c3b987650ee20b9c4fd826f06e210bc57f8415005212249e040298266022c0fa801f062a1bb401595fa804f00bc0138a07005100be01089a108ba309c00882208053249408b802713f6042c3b6876b254a014481c903502f605d2013d51124ed008629289a1009e0fea00cd65b0266054c39d814704660844207812f002a0734136876d0ed6021200ac4e5032a039c21881930542009a009c189182e004c60582730031004e0c48013181e305c36b801502ba0084014802d8dae46f4045802b04d604f498a836f21ce05ec8b9402ba37a0c140c0836f22e500a60ae900b2ab2008e0ac8683046100860998c1502ba303c376868316662fec3da8bf106de008411081590461008634192610dda057408681990116022400b828106e21644276825d004e0a2c131809f018256cc2b086a70781005e930855501010056101804d00f6002c05a91bd200a19dc37683dd00d2023488e802b06e1004e0c48c170dae066409984e5182a09cc605800f00020b2403d824b009a402c069866b04d1003e00987652bf100260028003031202b400a8021001e04cc00b815d0812305c23086d700460c9c0a8812517e21cec1ca811904f6139c1c590e7038600240b5402388120574246868308de04e44cf911b237a46448e291d1226e23ccaa24017982a005c6054021826600542798003015a174400281890042003c0118e07017211ec33c85af19da00a46c497550fee21f4341849501f600f4071879b1a8201cc15f40299c0e16bc05c818f015a1cec0ee82bf01b21dfc7ef890f10f61f9424a84dd00a5008e0018005002a008400784f303121234204815d1c4e118436b80231b121cec08c827b09ce0e2c8e7919105b218c43d884028047389c0ae8409015a04740928dc707b61a0c1c1836d133e0dc409c87790116446c13588bd2e29008601083ed001d00860ef813519c60084b2e958f022e01046bf402183be04d467180ad0fe21fec90089092a121794021962d01d634da00ac003015a00140c48015004600841d9813503be338c70096432abe0f946bf87f10e2648040ee85e4804300841d68e188043063c08f85ab0aba04cc70380b900421fc444d8ebd124a3b7a011cc0b002e00660998c14802f09cc60b4015800602b400281890332043400a8c0f001e157426f815d0266305c30d8c150dae2fec4ce91bd17e2498c376926106d60b9410e81010e025c9200ac003000a06240cc8015015a003c0ae81331c4e386436b969d023e15746e3909d237a04f493186ed24c20dac172821d05120d0434480cb0419005600180ad000a062409a80152cba045c18c955f075e339c00b82e31b81005e2d883b302421c4c3a940158ff62424a8486950fea223c3f89201026a1e2c2468003015a0014007815d002a339c4d480a32c52449c6e080eb1a7500562d8877d031e047c4148479002e0ff2007c0ad009a003a009d5f92d6e07943b98771010900160018189000a00a400983a723ee005409a85b12e3200641f6802307d21b84202884d005e36c2011c3ed02ba16c4b8c83a706c600b408f966f2bf622743fb87f30e261a543ed884d07ce0f0c01c807d04ee03dc05080d5036a072c1ff802305da) (ReplayFast.packedGroup 3 0xa000c0c48007181a0024000800f001a0134606800b1c16005401b400b80160b2406b803b04dd00360068189015a00241f08e130022303409a8ce500260c2469c80cd121e58b2009cdbf1fbe013405b4011981a382c08f84df2d3a04cc6df8e11026a00d4afd801319c900260c48c0d001202b400881331c2638441d983ed026a382c672969d2c860f946df80138c9a3602008c189001e3032004cc0d0012003e6ff819d001b04cc7084009981a057400781331c16384408f96432bf622746c087130d2a074c063836f0ea64a94085813a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36110 : (runProg 6 (evenMask 217) (s36110,get4 s36110 0) p36110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h72 h76 h80 h84 h96 h103 h108 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z6851,(R u1 Z3 1)⟩,⟨Z929,(R Z4427 u96 96),Z929,Z929⟩,⟨Z1723,(R Z5130 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2502 49),(R Z5718 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u12 Z150 12),Z3679,(R (R Z7230 u24 24) u40 40),(R u12 Z150 12)⟩,⟨Z1125,(R (R Z4549 u96 96) u127 127),Z1125,Z1125⟩,⟨(R u45 Z1885 45),(R (R Z5267 u96 96) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z5942,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3875,(R (R Z7505 u24 24) u108 108),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1330,(R Z4708 u127 127),Z1330,Z1330⟩,⟨Z2156,(R Z5480 u127 127),Z2156,Z2156⟩,⟨(R u49 Z2907 49),Z6284,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4187 u127 127),(R Z7734 u108 108),(R u12 Z581 12)⟩,⟨(R u29 Z1476 29),(R Z4842 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),(R (R Z5600 u96 96) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6580,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,Z6890,(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),Z4463,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1763,(R Z5156 u127 127),Z1763,Z1763⟩,⟨Z2522,(R (R Z5742 u96 96) u127 127),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3737,(R Z7267 u40 40),Z247⟩,⟨Z1148,(R Z4592 u103 103),Z1148,Z1148⟩,⟨Z1956,Z5293,Z1956,Z1956⟩,⟨(R u56 Z2746 56),(R Z6001 u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u12 Z474 12),(R Z3979 u72 72),(R Z7543 u40 40),(R u12 Z474 12)⟩,⟨Z1357,(R (R Z4767 u72 72) u127 127),Z1357,Z1357⟩,⟨(R Z2186 u108 108),Z5514,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2969 u60 60),(R Z6404 u24 24),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4230,Z7760,(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R Z4863 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5623,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z6640 u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R Z7017 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z1032 84),Z4494,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1818,(R Z5211 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z5782 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3774,(R Z7332 u24 24),Z283⟩,⟨Z1187,(R Z4625 u103 103),Z1187,Z1187⟩,⟨Z1990,(R Z5432 u96 96),Z1990,Z1990⟩,⟨(R Z2783 u120 120),Z6092,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4022 u72 72),(R (R Z7635 u24 24) u40 40),(R Z511 u76 76)⟩,⟨Z1386,(R (R Z4802 u72 72) u96 96),Z1386,Z1386⟩,⟨Z2229,(R Z5540 u96 96),Z2229,Z2229⟩,⟨Z2997,(R (R Z6468 u24 24) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z755 80),Z4344,(R (R Z7801 u40 40) u108 108),(R u80 Z755 80)⟩,⟨(R Z1552 u96 96),(R Z4887 u72 72),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2363 109),(R Z5656 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3341,Z6753,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R Z7145 u40 40) u108 108),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R Z4523 u96 96) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5242,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z5823 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z309,Z3832,(R (R Z7370 u40 40) u108 108),Z309⟩,⟨(R u29 Z1267 29),Z4668,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2095 45),(R Z5454 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2804,(R Z6208 u108 108),Z2804,Z2804⟩⟩,⟨⟨Z557,Z4142,(R Z7680 u24 24),Z557⟩,⟨(R u12 Z1416 12),(R Z4820 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2249 12),Z5567,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3041,Z6536,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4394,Z7846,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5100,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R Z5682 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3403,Z6813,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z6858 u40 40),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4434,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,(R Z5138 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R (R Z5724 u96 96) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3686,Z7239,(R u84 Z177 84)⟩,⟨Z1134,Z4556,Z1134,Z1134⟩,⟨(R u109 Z1917 109),Z5272,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z5964,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R Z7509 u24 24),(R u65 Z434 65)⟩,⟨Z1341,(R Z4751 u72 72),Z1341,Z1341⟩,⟨Z2160,(R Z5486 u103 103),Z2160,Z2160⟩,⟨(R u113 Z2928 113),(R Z6356 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4206,Z7739,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z4848 u72 72) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z5606 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6596,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z6947 u24 24),Z35⟩,⟨(R u84 Z1020 84),(R Z4468 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1786,Z5163,Z1786,Z1786⟩,⟨(R u49 Z2526 49),(R Z5753 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z256,Z3756,(R Z7273 u108 108),Z256⟩,⟨Z1167,Z4599,Z1167,Z1167⟩,⟨Z1963,(R Z5302 u127 127),Z1963,Z1963⟩,⟨(R u56 Z2750 56),Z6008,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z484,(R Z3998 u72 72),(R Z7580 u40 40),Z484⟩,⟨Z1362,(R Z4772 u72 72),Z1362,Z1362⟩,⟨Z2191,(R Z5521 u96 96),Z2191,Z2191⟩,⟨(R u124 Z2975 124),(R Z6420 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z696,(R Z4250 u127 127),(R Z7771 u40 40),Z696⟩,⟨(R u29 Z1505 29),(R Z4869 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R Z5627 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z6676,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7045 u40 40),(R u65 Z67 65)⟩,⟨(R u84 Z1037 84),Z4507,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1826,Z5220,Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R Z5794 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z3799,(R Z7341 u24 24),Z293⟩,⟨Z1195,(R Z4631 u103 103),Z1195,Z1195⟩,⟨(R Z2000 u40 40),Z5436,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2787,(R Z6140 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z516 12),(R Z4027 u72 72),(R (R Z7652 u24 24) u40 40),(R u12 Z516 12)⟩,⟨Z1402,(R Z4806 u72 72),Z1402,Z1402⟩,⟨Z2233,Z5545,Z2233,Z2233⟩,⟨Z3015,(R Z6484 u24 24),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z759 80),(R Z4366 u127 127),(R Z7806 u40 40),(R u80 Z759 80)⟩,⟨(R u29 Z1556 29),(R (R Z4893 u72 72) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R Z5662 u96 96) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z6760,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7153 u108 108),(R u65 Z115 65)⟩,⟨Z1091,(R Z4528 u96 96),Z1091,Z1091⟩,⟨Z1857,Z5248,Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R (R Z5837 u103 103) u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z3847,(R Z7374 u40 40),Z321⟩,⟨(R u93 Z1287 93),Z4676,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5458 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6228,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4148 u96 96),(R Z7697 u40 40),(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),(R Z4826 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u12 Z2257 12),(R Z5580 u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 Z3082 124),(R Z6542 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z901,Z4404,Z901,Z901⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5107 u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5692 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3417,Z6830,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z6863 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),Z4442,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1753,(R Z5142 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2512 113),(R (R Z5730 u96 96) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,Z7244,(R u1 Z195 1)⟩,⟨Z1139,Z4568,Z1139,Z1139⟩,⟨Z1943,Z5278,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z5984 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R Z7523 u40 40),(R u65 Z447 65)⟩,⟨Z1348,(R Z4756 u72 72),Z1348,Z1348⟩,⟨Z2171,Z5494,Z2171,Z2171⟩,⟨Z2942,Z6368,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4212 u96 96),(R Z7744 u40 40),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z4852 u72 72) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z5610,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R Z6606 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R (R Z6974 u24 24) u40 40),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z4476,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1800,(R Z5170 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R Z5762 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z262,Z3761,Z7285,Z262⟩,⟨Z1175,Z4604,Z1175,Z1175⟩,⟨Z1969,(R Z5420 u96 96),Z1969,Z1969⟩,⟨Z2769,Z6024,Z2769,Z2769⟩⟩,⟨⟨Z502,(R (R Z4006 u72 72) u96 96),Z7592,Z502⟩,⟨Z1375,(R (R Z4776 u72 72) u103 103),Z1375,Z1375⟩,⟨Z2203,Z5527,Z2203,Z2203⟩,⟨(R u124 Z2983 124),Z6440,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4319,(R Z7778 u108 108),(R u80 Z711 80)⟩,⟨(R u29 Z1509 29),(R (R Z4875 u72 72) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),(R Z5637 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,Z6683,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7061 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1041 84),(R Z4512 u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1833,Z5226,Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z5802,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3818,(R Z7346 u108 108),(R Z297 u72 72)⟩,⟨Z1199,(R (R Z4646 u103 103) u127 127),Z1199,Z1199⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5442 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2792 56),Z6184,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4042 u72 72),(R (R Z7661 u24 24) u40 40),(R u12 Z522 12)⟩,⟨Z1407,(R (R Z4812 u72 72) u127 127),Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z5553,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3019,(R Z6504 u40 40),Z3019,Z3019⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4371,(R Z7813 u40 40),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5063,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2393 45),(R Z5671 u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3384,Z6770,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,Z7177,(R u65 Z125 65)⟩,⟨Z1105,(R Z4532 u96 96),Z1105,Z1105⟩,⟨(R Z1866 u108 108),(R Z5257 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2616 113),(R Z5846 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,Z7390,(R (R Z348 u72 72) u103 103)⟩,⟨Z1304,(R Z4689 u127 127),Z1304,Z1304⟩,⟨Z2133,(R Z5465 u103 103),Z2133,Z2133⟩,⟨(R (R Z2839 u103 103) u127 127),Z6252,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z567 12),Z4162,(R Z7707 u40 40),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R Z4831 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z5589,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6552,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z908,(R Z4418 u127 127),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2469 128),(R Z5708 u96 96),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3451,Z6839,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R Z6867 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z972 84),Z4450,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1759,Z5148,Z1759,Z1759⟩,⟨(R u113 Z2516 113),(R Z5736 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,(R Z7257 u40 40),(R u65 Z227 65)⟩,⟨Z1144,(R Z4587 u127 127),Z1144,Z1144⟩,⟨(R Z1948 u40 40),(R Z5285 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2737 56),Z5994,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u12 Z463 12),(R Z3942 u103 103),(R (R Z7539 u40 40) u108 108),(R u12 Z463 12)⟩,⟨Z1353,(R (R Z4760 u72 72) u103 103),Z1353,Z1353⟩,⟨Z2182,(R Z5508 u127 127),Z2182,Z2182⟩,⟨Z2964,Z6384,Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4222 u103 103),(R Z7749 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z4858 u72 72) u96 96) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z5616 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R Z6616 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7009 u40 40) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),(R Z4483 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1813 u103 103),Z5181,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),(R Z5773 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z3765,Z7317,Z270⟩,⟨Z1181,(R Z4620 u127 127),Z1181,Z1181⟩,⟨Z1974,Z5426,Z1974,Z1974⟩,⟨Z2779,(R Z6072 u40 40),Z2779,Z2779⟩⟩,⟨⟨(R Z506 u76 76),(R Z4014 u72 72),(R Z7613 u108 108),(R Z506 u76 76)⟩,⟨Z1381,(R (R Z4783 u72 72) u127 127),Z1381,Z1381⟩,⟨Z2211,(R (R Z5534 u96 96) u103 103),Z2211,Z2211⟩,⟨(R u124 Z2987 124),(R Z6452 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4334,(R (R Z7797 u40 40) u108 108),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),(R Z5652 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,(R Z6723 u40 40),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7114 u24 24),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),(R Z4518 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1843 u40 40),Z5235,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2587 49),(R Z5817 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z304,Z3828,(R Z7355 u108 108),Z304⟩,⟨Z1254,Z4655,Z1254,Z1254⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5448,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2796 56),Z6200,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z551,(R (R Z4047 u72 72) u127 127),(R (R Z7665 u24 24) u40 40),Z551⟩,⟨Z1411,(R Z4816 u72 72),Z1411,Z1411⟩,⟨Z2243,(R Z5560 u103 103),Z2243,Z2243⟩,⟨(R u124 Z3029 124),Z6520,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4386,(R Z7825 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5093,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),Z5678,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3394,(R Z6794 u24 24),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R Z7203 u24 24),(R u65 Z129 65)⟩,⟨(R Z1118 u24 24),(R Z4536 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,(R Z5261 u96 96),Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),Z5874,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z354,Z3866,(R Z7501 u24 24),Z354⟩,⟨Z1323,Z4702,Z1323,Z1323⟩,⟨Z2150,(R Z5473 u103 103),Z2150,Z2150⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z6268 u108 108),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4167,(R Z7712 u108 108),(R u12 Z574 12)⟩,⟨(R u29 Z1472 29),(R (R Z4837 u72 72) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),Z5596,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6572 u40 40),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4423,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5126 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5712 u96 96),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3456,Z6843,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3464,Z6853,(R u1 Z7 1)⟩,⟨Z934,(R Z4428 u96 96),Z934,Z934⟩,⟨Z1733,Z5131,Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R Z5719 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3680,(R (R Z7231 u24 24) u108 108),(R u12 Z156 12)⟩,⟨Z1128,(R (R Z4550 u96 96) u127 127),Z1128,Z1128⟩,⟨Z1894,Z5268,Z1894,Z1894⟩,⟨(R u124 (R u84 Z2674 84) 124),Z5946,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z406,Z3876,(R Z7506 u24 24),Z406⟩,⟨Z1332,(R Z4730 u127 127),Z1332,Z1332⟩,⟨Z2157,(R Z5481 u103 103),Z2157,Z2157⟩,⟨Z2916,Z6288,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z585 12),(R Z4188 u127 127),Z7735,(R u12 Z585 12)⟩,⟨(R u29 Z1477 29),(R Z4843 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z5601 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6584,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,Z6907,(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z4464,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R Z5157 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R Z5745 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3738,(R Z7268 u40 40),Z249⟩,⟨Z1160,Z4594,Z1160,Z1160⟩,⟨Z1957,Z5296,Z1957,Z1957⟩,⟨(R u56 Z2747 56),(R Z6002 u108 108),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u12 Z475 12),(R Z3982 u72 72),(R Z7544 u40 40),(R u12 Z475 12)⟩,⟨Z1358,(R Z4769 u72 72),Z1358,Z1358⟩,⟨Z2187,Z5515,Z2187,Z2187⟩,⟨(R Z2970 u60 60),Z6408,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4246,Z7761,(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R Z4866 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),(R Z5624 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6644 u108 108),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7029,(R u65 Z64 65)⟩,⟨(R u84 Z1033 84),Z4495,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1820,Z5212,Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R Z5788 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3793,(R Z7334 u24 24),Z290⟩,⟨Z1191,(R Z4627 u103 103),Z1191,Z1191⟩,⟨Z1996,Z5433,Z1996,Z1996⟩,⟨(R Z2784 u120 120),Z6116,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z512,(R Z4023 u72 72),(R (R Z7636 u24 24) u108 108),Z512⟩,⟨Z1394,(R Z4803 u72 72),Z1394,Z1394⟩,⟨Z2230,(R (R Z5541 u96 96) u127 127),Z2230,Z2230⟩,⟨Z2999,(R Z6472 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z756 80),Z4350,(R Z7803 u40 40),(R u80 Z756 80)⟩,⟨Z1553,(R (R Z4888 u72 72) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R Z5657 u96 96),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3351,(R Z6756 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R Z7146 u40 40),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z4524 u96 96) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5245,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z5826 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,Z3837,(R Z7371 u40 40),Z310⟩,⟨(R u29 Z1273 29),(R Z4670 u127 127),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u45 Z2096 45),(R Z5455 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2807,Z6212,Z2807,Z2807⟩⟩,⟨⟨Z558,Z4143,Z7688,Z558⟩,⟨(R u12 Z1419 12),(R Z4821 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2251 12),(R Z5571 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3051 u127 127),(R Z6538 u40 40),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4398,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5101 u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,(R Z5685 u103 103),Z2435,Z2435⟩,⟨Z3405,(R Z6818 u24 24),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z6859 u40 40),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4435,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1750,(R Z5139 u96 96),Z1750,Z1750⟩,⟨(R u113 Z2509 113),(R (R Z5725 u96 96) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3688,(R Z7240 u40 40),(R u84 Z183 84)⟩,⟨Z1135,(R Z4559 u103 103),Z1135,Z1135⟩,⟨(R Z1920 u103 103),Z5275,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z5968,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7510 u24 24),(R u65 Z440 65)⟩,⟨Z1343,(R Z4753 u72 72),Z1343,Z1343⟩,⟨Z2161,(R (R Z5487 u103 103) u127 127),Z2161,Z2161⟩,⟨(R u113 Z2933 113),Z6360,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4207,(R (R Z7741 u40 40) u108 108),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R (R Z5607 u96 96) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R (R Z6601 u40 40) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z6951 u40 40),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),(R Z4470 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1788,(R Z5164 u127 127),Z1788,Z1788⟩,⟨(R u49 Z2527 49),Z5759,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z259,Z3758,(R Z7274 u108 108),Z259⟩,⟨(R Z1169 u24 24),Z4600,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1966,(R Z5312 u127 127),Z1966,Z1966⟩,⟨Z2754,Z6012,Z2754,Z2754⟩⟩,⟨⟨Z491,(R Z3999 u72 72),Z7583,Z491⟩,⟨Z1368,(R (R Z4773 u72 72) u96 96),Z1368,Z1368⟩,⟨Z2197,Z5522,Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R Z6424 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4251 u127 127),(R Z7772 u40 40),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R Z4870 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R Z5630 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z6680,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7046 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1038 84),Z4508,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1827,(R Z5221 u127 127),Z1827,Z1827⟩,⟨Z2574,(R (R Z5795 u103 103) u127 127),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u72 72),Z3800,Z7343,(R Z294 u72 72)⟩,⟨Z1196,(R Z4632 u103 103),Z1196,Z1196⟩,⟨(R Z2001 u40 40),Z5437,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u56 Z2789 56),(R Z6144 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4030 u72 72),(R (R Z7653 u24 24) u108 108),(R u12 Z518 12)⟩,⟨Z1403,(R Z4807 u72 72),Z1403,Z1403⟩,⟨Z2235,Z5549,Z2235,Z2235⟩,⟨Z3016,(R Z6488 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z776,(R Z4367 u127 127),(R Z7809 u40 40),Z776⟩,⟨(R u29 Z1557 29),(R Z4896 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2384 45),(R Z5664 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3372,Z6766,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7154 u108 108),(R u65 Z116 65)⟩,⟨Z1095,(R Z4529 u96 96),Z1095,Z1095⟩,⟨Z1860,Z5249,Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z5838,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z3848,(R Z7375 u40 40),Z340⟩,⟨(R u93 Z1292 93),Z4686,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5459 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6240,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4154,(R Z7698 u108 108),(R Z562 u76 76)⟩,⟨(R u124 Z1443 124),(R (R Z4827 u72 72) u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u12 Z2260 12),(R Z5586 u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6543 u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4414,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5109,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5697 u127 127),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3434,(R Z6831 u40 40),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z6864 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z969 84),Z4443,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1754,(R Z5143 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R (R (R Z5731 u96 96) u103 103) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,Z7245,(R u1 Z207 1)⟩,⟨Z1140,Z4572,Z1140,Z1140⟩,⟨(R Z1945 u40 40),Z5279,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2731,Z5988,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R Z7524 u108 108),(R u65 Z452 65)⟩,⟨Z1349,(R (R Z4757 u72 72) u96 96),Z1349,Z1349⟩,⟨Z2172,Z5497,Z2172,Z2172⟩,⟨Z2946,(R Z6370 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4215,(R Z7745 u40 40),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z4853 u72 72) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5611,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3195 128),(R Z6608 u40 40),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R (R Z6975 u24 24) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),Z4478,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1801,(R (R Z5171 u103 103) u127 127),Z1801,Z1801⟩,⟨(R u49 Z2531 49),(R Z5763 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z263,Z3762,(R Z7308 u24 24),Z263⟩,⟨Z1177,Z4615,Z1177,Z1177⟩,⟨Z1971,Z5422,Z1971,Z1971⟩,⟨Z2770,(R Z6056 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z503,(R (R Z4007 u72 72) u96 96),(R Z7598 u108 108),Z503⟩,⟨Z1376,(R Z4778 u72 72),Z1376,Z1376⟩,⟨Z2206,(R Z5531 u127 127),Z2206,Z2206⟩,⟨(R u124 Z2984 124),Z6444,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4322,(R Z7779 u108 108),(R u80 Z712 80)⟩,⟨(R u29 Z1510 29),(R (R Z4876 u72 72) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z5638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,Z6684,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7083 u24 24),Z88⟩,⟨Z1042,(R Z4514 u96 96),Z1042,Z1042⟩,⟨Z1834,Z5229,Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R Z5806 u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3823,Z7347,(R Z299 u72 72)⟩,⟨Z1200,(R (R Z4647 u103 103) u127 127),Z1200,Z1200⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5443 u96 96),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u56 Z2793 56),(R Z6188 u24 24),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z528,(R Z4043 u72 72),(R (R Z7662 u24 24) u40 40),Z528⟩,⟨Z1408,(R Z4813 u72 72),Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z5557,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6508 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4374,(R Z7818 u108 108),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1567 29),Z5064,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R Z5672 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,(R Z6771 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R Z7180 u40 40),(R u65 Z126 65)⟩,⟨Z1114,(R Z4533 u96 96),Z1114,Z1114⟩,⟨(R Z1868 u108 108),(R Z5258 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2617 113),(R Z5852 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3855,(R Z7489 u24 24),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R Z4690 u127 127),Z1307,Z1307⟩,⟨Z2136,Z5467,Z2136,Z2136⟩,⟨(R u56 Z2841 56),Z6256,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z568 12),Z4163,(R Z7708 u40 40),(R u12 Z568 12)⟩,⟨(R u29 Z1469 29),(R Z4832 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),(R Z5590 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6556,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4419 u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5118,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),(R (R Z5709 u96 96) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3452,(R Z6840 u40 40),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,Z6869,(R u65 Z27 65)⟩,⟨Z979,Z4451,Z979,Z979⟩,⟨Z1760,(R Z5149 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2517 113),(R (R Z5737 u96 96) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3729,(R Z7258 u108 108),(R u65 Z233 65)⟩,⟨Z1145,(R Z4588 u127 127),Z1145,Z1145⟩,⟨(R Z1950 u40 40),(R Z5286 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2738 56),Z5996,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z465,Z3946,(R Z7540 u40 40),Z465⟩,⟨Z1354,(R Z4761 u72 72),Z1354,Z1354⟩,⟨(R Z2183 u108 108),(R Z5510 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,Z6388,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4223 u103 103),(R Z7751 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R Z4859 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z5617 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3233 u64 64),(R Z6620 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7010 u40 40),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),Z4486,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1814 u103 103),(R Z5182 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z5774,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z272,Z3767,Z7321,Z272⟩,⟨Z1182,(R Z4621 u103 103),Z1182,Z1182⟩,⟨Z1975,Z5429,Z1975,Z1975⟩,⟨Z2780,(R Z6074 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z507 u76 76),(R Z4016 u72 72),Z7618,(R Z507 u76 76)⟩,⟨Z1383,(R Z4799 u72 72),Z1383,Z1383⟩,⟨Z2212,(R Z5535 u96 96),Z2212,Z2212⟩,⟨(R u124 Z2988 124),(R Z6456 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4339 u103 103),(R (R Z7798 u40 40) u108 108),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z4882 u72 72) u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),(R Z5653 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3335,(R Z6740 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7120 u40 40),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),(R Z4519 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,Z5237,Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R Z5818 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z306,Z3829,Z7357,Z306⟩,⟨(R u29 Z1255 29),Z4656,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5449,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u56 Z2797 56),(R Z6203 u40 40),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z554,Z4123,(R (R Z7668 u24 24) u108 108),Z554⟩,⟨Z1412,(R Z4817 u72 72),Z1412,Z1412⟩,⟨Z2244,(R Z5561 u103 103),Z2244,Z2244⟩,⟨(R u124 Z3033 124),Z6524,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4390 u103 103),Z7834,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5094 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2398 45),(R Z5679 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3395,(R Z6798 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7207 u40 40),(R u65 Z130 65)⟩,⟨(R Z1119 u24 24),(R Z4546 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5262 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u124 Z2662 124),Z5886,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3868,(R Z7502 u24 24),(R (R Z375 u16 16) u40 40)⟩,⟨Z1327,Z4704,Z1327,Z1327⟩,⟨Z2151,Z5474,Z2151,Z2151⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z6272,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4182,(R Z7714 u108 108),(R u12 Z575 12)⟩,⟨(R u29 Z1473 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R Z5597 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,(R Z6573 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u84 Z924 84),Z4424,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5127 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5715 u96 96),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3458,(R Z6848 u40 40),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3465,(R (R Z6856 u40 40) u108 108),(R u1 Z11 1)⟩,⟨Z936,Z4429,Z936,Z936⟩,⟨Z1735,Z5136,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R Z5720 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3682,(R Z7234 u24 24),(R u12 Z159 12)⟩,⟨Z1131,(R (R Z4551 u96 96) u127 127),Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R Z5269 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z5956,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R Z7507 u24 24),(R u1 Z408 1)⟩,⟨Z1333,(R Z4731 u127 127),Z1333,Z1333⟩,⟨Z2158,(R Z5482 u103 103),Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6352,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4198,Z7737,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1483 29),(R Z4844 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R Z5602 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6588,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z6909 u40 40),(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),(R Z4466 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1770,Z5158,Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R (R Z5746 u96 96) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z250,Z3739,(R Z7269 u40 40),Z250⟩,⟨Z1161,Z4595,Z1161,Z1161⟩,⟨Z1960,(R Z5297 u127 127),Z1960,Z1960⟩,⟨(R u56 Z2748 56),(R Z6003 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z476,(R Z3990 u72 72),(R Z7548 u108 108),Z476⟩,⟨Z1359,(R Z4770 u72 72),Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z5516,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2972 u60 60),Z6412,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4247,(R (R Z7769 u40 40) u108 108),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z4867 u72 72) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R Z5625 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),(R Z6648 u108 108),(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128),(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7037,(R u65 Z65 65)⟩,⟨(R u84 Z1034 84),Z4496,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1821,Z5213,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R Z5789 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3794,(R (R Z7335 u24 24) u40 40),Z291⟩,⟨Z1192,(R Z4628 u103 103),Z1192,Z1192⟩,⟨(R Z1998 u40 40),Z5434,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2785,(R Z6124 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z513 12),(R Z4024 u72 72),(R Z7639 u24 24),(R u12 Z513 12)⟩,⟨Z1396,(R Z4804 u72 72),Z1396,Z1396⟩,⟨Z2231,Z5542,Z2231,Z2231⟩,⟨Z3011,(R Z6476 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z757 80),Z4352,(R Z7804 u40 40),(R u80 Z757 80)⟩,⟨(R u29 Z1554 29),(R Z4889 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),(R Z5658 u96 96),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3352,(R Z6757 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R Z7148 u40 40),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R Z4526 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z5246 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2603 113),(R (R Z5827 u103 103) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z315,Z3842,(R Z7372 u40 40),Z315⟩,⟨(R u93 Z1281 93),(R Z4671 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5456 u96 96) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2813,Z6216,Z2813,Z2813⟩⟩,⟨⟨(R Z559 u76 76),(R Z4146 u96 96),(R Z7689 u40 40),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),(R Z4824 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2253,Z5572,Z2253,Z2253⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6540 u40 40),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z883,Z4402,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5102,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5686 u103 103) u127 127),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3410,(R (R Z6821 u24 24) u40 40),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z6860 u40 40),(R u65 Z20 65)⟩,⟨Z962,(R Z4437 u103 103),Z962,Z962⟩,⟨Z1751,(R (R Z5140 u96 96) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R (R Z5726 u96 96) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3708,(R Z7241 u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1137,(R Z4560 u103 103),Z1137,Z1137⟩,⟨Z1924,(R Z5276 u127 127),Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z5976,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7514 u40 40),(R u65 Z441 65)⟩,⟨Z1345,(R Z4754 u72 72),Z1345,Z1345⟩,⟨Z2162,Z5488,Z2162,Z2162⟩,⟨(R u113 Z2934 113),Z6364,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4210 u96 96),(R Z7742 u40 40),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z5608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),(R (R Z6602 u40 40) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z6960,(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),(R Z4471 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1789,(R Z5165 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R Z5760 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z260,Z3759,(R Z7275 u108 108),Z260⟩,⟨(R Z1170 u24 24),Z4602,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1967,Z5418,Z1967,Z1967⟩,⟨Z2759,Z6016,Z2759,Z2759⟩⟩,⟨⟨Z492,(R Z4002 u72 72),Z7588,Z492⟩,⟨Z1369,(R Z4774 u72 72),Z1369,Z1369⟩,⟨Z2198,(R Z5524 u103 103),Z2198,Z2198⟩,⟨Z2978,Z6432,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z709 80),(R Z4252 u127 127),(R Z7774 u40 40),(R u80 Z709 80)⟩,⟨(R u29 Z1507 29),(R Z4871 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R (R Z5631 u103 103) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z6681,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7057,(R u65 Z69 65)⟩,⟨(R u84 Z1039 84),(R Z4510 u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,(R Z5224 u96 96),Z1828,Z1828⟩,⟨Z2575,Z5800,Z2575,Z2575⟩⟩,⟨⟨(R Z295 u72 72),Z3803,Z7344,(R Z295 u72 72)⟩,⟨Z1197,(R Z4642 u103 103),Z1197,Z1197⟩,⟨(R Z2002 u40 40),Z5438,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2790 56),Z6172,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4031 u72 72),(R Z7658 u24 24),(R u12 Z519 12)⟩,⟨Z1405,(R Z4808 u72 72),Z1405,Z1405⟩,⟨(R Z2236 u108 108),(R Z5550 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3017,Z6496,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z807 80),(R Z4368 u127 127),(R Z7810 u40 40),(R u80 Z807 80)⟩,⟨(R u29 Z1564 29),(R (R Z4897 u72 72) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z5667,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,(R Z6767 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,Z7165,(R u65 Z117 65)⟩,⟨Z1101,(R Z4530 u96 96),Z1101,Z1101⟩,⟨Z1863,(R Z5250 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z5841,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3850,(R Z7378 u108 108),Z343⟩,⟨(R u93 Z1293 93),Z4687,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5462 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6244,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4158 u103 103),(R (R Z7705 u40 40) u108 108),(R Z563 u76 76)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4829 u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2263 u60 60),(R Z5587 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6544 u108 108),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4415,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1659,Z5113,Z1659,Z1659⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5701 u127 127),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3437,(R Z6832 u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z6865 u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z970 84),Z4444,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1755,(R Z5146 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z5732 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R Z7249 u40 40),(R u65 Z221 65)⟩,⟨Z1142,Z4583,Z1142,Z1142⟩,⟨(R Z1946 u40 40),Z5283,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,Z5990,Z2734,Z2734⟩⟩,⟨⟨Z455,Z3885,(R Z7531 u40 40),Z455⟩,⟨Z1350,(R Z4758 u72 72),Z1350,Z1350⟩,⟨Z2179,(R Z5498 u127 127),Z2179,Z2179⟩,⟨Z2953,(R Z6372 u40 40),Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4218,(R Z7746 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z5612,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3202,(R Z6610 u40 40),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z6984 u40 40),(R u1 Z41 1)⟩,⟨(R u84 Z1026 84),Z4479,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1811,Z5176,Z1811,Z1811⟩,⟨(R u49 Z2532 49),(R Z5766 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3763,Z7309,Z267⟩,⟨Z1178,(R Z4618 u127 127),Z1178,Z1178⟩,⟨Z1972,(R Z5423 u103 103),Z1972,Z1972⟩,⟨Z2777,Z6060,Z2777,Z2777⟩⟩,⟨⟨Z504,(R Z4012 u72 72),(R (R Z7605 u40 40) u108 108),Z504⟩,⟨Z1378,(R Z4779 u72 72),Z1378,Z1378⟩,⟨Z2209,(R Z5532 u96 96),Z2209,Z2209⟩,⟨(R u124 Z2985 124),(R Z6449 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z722,(R Z4326 u96 96),(R Z7780 u108 108),Z722⟩,⟨(R u93 Z1531 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R Z5642 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z6692,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7087 u40 40),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R Z4515 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z5233,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R Z5810 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3826,Z7351,Z300⟩,⟨(R u84 Z1228 84),(R (R Z4648 u103 103) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5445,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2794 56),Z6192,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z531,(R (R Z4045 u72 72) u127 127),(R (R Z7663 u24 24) u40 40),Z531⟩,⟨Z1409,(R Z4814 u72 72),Z1409,Z1409⟩,⟨(R Z2240 u108 108),(R Z5558 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3023 u60 60),Z6512,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4378 u96 96),(R Z7823 u108 108),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1568 29),Z5067,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z5673,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3392,(R Z6772 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R Z7181 u108 108),(R u65 Z127 65)⟩,⟨(R Z1116 u24 24),(R Z4534 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1869 u108 108),(R Z5259 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2626,(R Z5856 u127 127),Z2626,Z2626⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3857,Z7490,(R (R Z350 u72 72) u103 103)⟩,⟨Z1321,(R Z4691 u127 127),Z1321,Z1321⟩,⟨Z2139,Z5471,Z2139,Z2139⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6260,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4164,(R Z7709 u40 40),(R u12 Z569 12)⟩,⟨(R u29 Z1470 29),(R Z4833 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),Z5592,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3093 124),Z6564,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4420 u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5119 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5710 u96 96),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3454,(R Z6841 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,Z6875,(R u65 Z28 65)⟩,⟨Z980,Z4452,Z980,Z980⟩,⟨Z1761,Z5152,Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z5738 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R (R Z7265 u40 40) u108 108),(R u65 Z239 65)⟩,⟨Z1146,(R Z4589 u103 103),Z1146,Z1146⟩,⟨Z1951,(R Z5290 u103 103),Z1951,Z1951⟩,⟨Z2743,(R Z5998 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z471 12),(R Z3970 u127 127),(R Z7541 u40 40),(R u12 Z471 12)⟩,⟨Z1355,(R Z4762 u72 72),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z5512,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2967 u60 60),Z6392,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4224 u103 103),(R Z7752 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z4860 u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z5618,Z2329,Z2329⟩,⟨(R Z3234 u64 64),(R Z6632 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7012 u40 40),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),Z4487,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1815,(R Z5192 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z5777,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z281,Z3771,Z7323,Z281⟩,⟨Z1184,(R Z4623 u103 103),Z1184,Z1184⟩,⟨Z1976,(R Z5430 u127 127),Z1976,Z1976⟩,⟨(R Z2781 u120 120),(R Z6075 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4017 u72 72) u103 103),Z7625,(R Z508 u76 76)⟩,⟨Z1384,(R Z4800 u72 72),Z1384,Z1384⟩,⟨Z2214,(R Z5536 u96 96),Z2214,Z2214⟩,⟨Z2989,(R Z6460 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),(R Z4340 u103 103),(R (R Z7799 u40 40) u108 108),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R Z4883 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R Z5654 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3337,Z6748,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R Z7121 u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z4521 u96 96) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5238,Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R Z5821 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z307,Z3830,(R Z7362 u40 40),Z307⟩,⟨(R u29 Z1261 29),Z4666,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨Z2802,(R Z6204 u40 40),Z2802,Z2802⟩⟩,⟨⟨Z555,Z4134,(R (R Z7669 u24 24) u108 108),Z555⟩,⟨Z1413,(R (R Z4818 u72 72) u103 103),Z1413,Z1413⟩,⟨(R u12 Z2246 12),(R Z5564 u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3034 124),Z6528,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4391 u103 103),Z7835,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5096,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R Z5680 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3397,Z6801,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R Z7219 u40 40),Z141⟩,⟨(R Z1121 u24 24),(R Z4547 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1879 45),(R Z5263 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z5902,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3873,(R Z7503 u24 24),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1328,(R Z4706 u127 127),Z1328,Z1328⟩,⟨Z2152,Z5475,Z2152,Z2152⟩,⟨(R u49 Z2895 49),Z6276,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z579 12),Z4184,Z7725,(R u12 Z579 12)⟩,⟨(R u29 Z1474 29),(R Z4840 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),(R Z5598 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6574 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,(R Z4425 u96 96),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z5716 u96 96) u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,(R Z6849 u108 108),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3467,(R Z6857 u40 40),(R u1 Z16 1)⟩,⟨(R Z958 u20 20),Z4431,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,(R Z5137 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z5723 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3684,Z7238,(R Z164 u20 20)⟩,⟨Z1133,(R (R Z4552 u96 96) u127 127),Z1133,Z1133⟩,⟨(R u109 Z1906 109),Z5270,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2705,Z5960,Z2705,Z2705⟩⟩,⟨⟨Z429,Z3878,(R Z7508 u24 24),Z429⟩,⟨Z1336,(R Z4732 u127 127),Z1336,Z1336⟩,⟨Z2159,(R Z5483 u103 103),Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R Z6354 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4202,Z7738,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1484 93),(R Z4847 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z5603 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6592,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R Z6924 u40 40),(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),(R Z4467 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1784,Z5159,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R (R Z5752 u96 96) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z251,Z3741,(R Z7270 u40 40),Z251⟩,⟨Z1165,Z4596,Z1165,Z1165⟩,⟨Z1962,Z5301,Z1962,Z1962⟩,⟨(R u56 Z2749 56),(R Z6004 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z478,(R Z3994 u72 72),Z7559,Z478⟩,⟨Z1360,(R Z4771 u72 72),Z1360,Z1360⟩,⟨Z2189,(R Z5520 u127 127),Z2189,Z2189⟩,⟨(R u124 Z2973 124),Z6416,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4248,(R Z7770 u40 40),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z4868 u72 72) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z5626 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z6656,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7042,(R u65 Z66 65)⟩,⟨(R u84 Z1036 84),Z4506,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1822,Z5216,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z5790 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3797,(R (R Z7336 u24 24) u108 108),Z292⟩,⟨Z1193,(R Z4630 u103 103),Z1193,Z1193⟩,⟨(R Z1999 u40 40),(R Z5435 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2786 u120 120),Z6132,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4026 u72 72),(R (R Z7644 u24 24) u40 40),(R u12 Z515 12)⟩,⟨Z1400,(R (R Z4805 u72 72) u103 103),Z1400,Z1400⟩,⟨Z2232,(R Z5543 u103 103),Z2232,Z2232⟩,⟨Z3012,(R Z6480 u24 24),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z758 80),Z4362,(R Z7805 u40 40),(R u80 Z758 80)⟩,⟨(R u29 Z1555 29),(R Z4892 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R Z5661 u96 96),Z2382,Z2382⟩,⟨Z3357,Z6759,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z7150 u40 40),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),(R Z4527 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,(R Z5247 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z5831 u103 103) u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3843,(R Z7373 u40 40),Z320⟩,⟨(R u93 Z1286 93),(R Z4672 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z5457 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6224,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4147 u96 96),(R Z7690 u108 108),(R Z560 u76 76)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4825 u72 72) u127 127),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u12 Z2255 12),(R Z5576 u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z3080 124),(R Z6541 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z900,Z4403,Z900,Z900⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5104 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5691,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3412,(R (R Z6822 u24 24) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z6861 u40 40),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),(R Z4439 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1752,(R Z5141 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2511 113),(R (R Z5727 u96 96) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3710,Z7242,Z194⟩,⟨Z1138,Z4564,Z1138,Z1138⟩,⟨Z1931,(R Z5277 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z5980,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7522,(R u65 Z446 65)⟩,⟨Z1347,(R Z4755 u72 72),Z1347,Z1347⟩,⟨Z2170,(R Z5493 u127 127),Z2170,Z2170⟩,⟨(R u113 Z2939 113),Z6366,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4211 u96 96),(R Z7743 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z5609 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),(R (R Z6604 u40 40) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R Z6971 u24 24),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z4475,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1799,(R Z5166 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R Z5761 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z261,Z3760,Z7278,Z261⟩,⟨(R Z1172 u24 24),Z4603,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,Z5419,Z1968,Z1968⟩,⟨Z2768,Z6020,Z2768,Z2768⟩⟩,⟨⟨Z495,(R Z4003 u72 72),(R Z7590 u108 108),Z495⟩,⟨Z1370,(R Z4775 u72 72),Z1370,Z1370⟩,⟨Z2199,Z5526,Z2199,Z2199⟩,⟨Z2982,Z6436,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z710 80),Z4318,(R Z7776 u108 108),(R u80 Z710 80)⟩,⟨(R u29 Z1508 29),(R Z4874 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z5636,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,Z6682,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7060 u40 40),(R u65 Z70 65)⟩,⟨(R u84 Z1040 84),(R Z4511 u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1832,Z5225,Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R Z5801 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3811,(R Z7345 u40 40),(R Z296 u72 72)⟩,⟨Z1198,(R Z4643 u103 103),Z1198,Z1198⟩,⟨Z2067,Z5441,Z2067,Z2067⟩,⟨(R u56 Z2791 56),Z6180,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4032 u72 72),(R (R (R Z7660 u24 24) u40 40) u108 108),(R u12 Z520 12)⟩,⟨Z1406,(R Z4811 u72 72),Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R Z5551 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4370,(R Z7812 u40 40),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1565 29),(R (R Z4903 u72 72) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z5670,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3375,Z6768,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R Z7176 u24 24),(R u65 Z118 65)⟩,⟨Z1102,(R Z4531 u96 96),Z1102,Z1102⟩,⟨(R Z1865 u108 108),Z5256,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2615 113),(R Z5842 u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3852,Z7383,(R Z347 u72 72)⟩,⟨(R u93 Z1299 93),Z4688,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z5463 u96 96) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6248 u24 24),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z564,(R Z4159 u103 103),(R Z7706 u40 40),Z564⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z4830 u72 72) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2297 45),Z5588,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3087 124),Z6548,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4416,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5114 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5707 u127 127),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3439,Z6835,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z6866 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),Z4446,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1756,(R (R Z5147 u96 96) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z5733 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,(R Z7250 u108 108),(R u65 Z226 65)⟩,⟨Z1143,Z4584,Z1143,Z1143⟩,⟨(R Z1947 u40 40),(R Z5284 u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2736 56),Z5992,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z459,Z3886,(R Z7532 u108 108),Z459⟩,⟨Z1352,(R Z4759 u72 72),Z1352,Z1352⟩,⟨Z2180,(R Z5502 u127 127),Z2180,Z2180⟩,⟨Z2956,(R Z6376 u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4220,(R Z7748 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z5615,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,(R Z6614 u40 40),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R Z7001 u40 40),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),(R Z4482 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1812 u103 103),(R Z5177 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z5767 u103 103) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z269,Z3764,(R Z7312 u40 40),Z269⟩,⟨Z1180,(R Z4619 u127 127),Z1180,Z1180⟩,⟨Z1973,Z5425,Z1973,Z1973⟩,⟨Z2778,Z6068,Z2778,Z2778⟩⟩,⟨⟨Z505,(R Z4013 u72 72),(R Z7608 u40 40),Z505⟩,⟨Z1380,(R Z4782 u72 72),Z1380,Z1380⟩,⟨Z2210,(R Z5533 u96 96),Z2210,Z2210⟩,⟨(R u124 Z2986 124),(R Z6451 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z724,(R Z4327 u96 96),Z7789,Z724⟩,⟨(R u93 Z1532 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),(R Z5646 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3331,Z6696,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R (R Z7110 u24 24) u40 40),(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),(R Z4516 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1840 u40 40),(R Z5234 u127 127),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2586 49),(R Z5816 u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z303,Z3827,(R Z7354 u40 40),Z303⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z4652,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5446 u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2795 56),Z6196,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z550,(R (R Z4046 u72 72) u127 127),(R (R Z7664 u24 24) u40 40),Z550⟩,⟨Z1410,(R (R Z4815 u72 72) u96 96),Z1410,Z1410⟩,⟨Z2241,(R Z5559 u103 103),Z2241,Z2241⟩,⟨(R u124 Z3028 124),Z6516,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4379 u96 96),(R Z7824 u108 108),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1569 29),(R Z5091 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2396 45),Z5674,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3393,Z6774,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,Z7185,(R u65 Z128 65)⟩,⟨(R Z1117 u24 24),(R Z4535 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5260 u96 96) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,(R Z5862 u127 127),Z2628,Z2628⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3861,(R Z7493 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨Z1322,(R Z4692 u127 127),Z1322,Z1322⟩,⟨Z2144,(R Z5472 u127 127),Z2144,Z2144⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6264 u40 40),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4166,(R Z7710 u40 40),(R u12 Z573 12)⟩,⟨(R u29 Z1471 29),(R Z4836 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),Z5593,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6570 u40 40),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4422,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5125,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2476 80),(R Z5711 u96 96),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3455,Z6842,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,Z6876,(R u65 Z29 65)⟩,⟨Z988,Z4462,Z988,Z988⟩,⟨Z1762,Z5155,Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R Z5741 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3735,(R Z7266 u40 40),Z244⟩,⟨Z1147,(R Z4591 u103 103),Z1147,Z1147⟩,⟨Z1953,(R (R Z5291 u103 103) u127 127),Z1953,Z1953⟩,⟨(R u56 Z2745 56),(R Z6000 u40 40),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u12 Z472 12),(R Z3978 u72 72),(R Z7542 u40 40),(R u12 Z472 12)⟩,⟨Z1356,(R Z4766 u72 72),Z1356,Z1356⟩,⟨(R Z2185 u108 108),(R Z5513 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2968 u60 60),Z6396,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z671,Z4226,Z7754,Z671⟩,⟨Z1500,(R Z4861 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z5619,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R Z6636 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7014 u40 40),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),Z4490,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1817 u103 103),Z5208,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),(R Z5778 u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z282,Z3773,(R Z7324 u40 40),Z282⟩,⟨Z1186,(R Z4624 u103 103),Z1186,Z1186⟩,⟨Z1989,Z5431,Z1989,Z1989⟩,⟨(R Z2782 u120 120),(R Z6076 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4019 u72 72) u103 103),(R Z7633 u24 24),(R Z509 u76 76)⟩,⟨Z1385,(R Z4801 u72 72),Z1385,Z1385⟩,⟨Z2215,(R Z5537 u96 96),Z2215,Z2215⟩,⟨Z2991,(R (R Z6464 u24 24) u40 40),Z2991,Z2991⟩⟩,⟨⟨Z750,Z4343,(R (R Z7800 u40 40) u108 108),Z750⟩,⟨(R u93 Z1536 93),(R Z4884 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),(R (R Z5655 u96 96) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,(R Z6752 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R Z7137 u40 40),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R Z4522 u96 96) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5239 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R (R Z5822 u103 103) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3831,(R Z7363 u108 108),Z308⟩,⟨(R u29 Z1266 29),Z4667,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),(R Z5453 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2803,(R Z6207 u108 108),Z2803,Z2803⟩⟩,⟨⟨Z556,Z4138,(R (R Z7671 u24 24) u108 108),Z556⟩,⟨Z1414,(R Z4819 u72 72),Z1414,Z1414⟩,⟨Z2247,(R (R Z5565 u103 103) u127 127),Z2247,Z2247⟩,⟨(R u124 Z3035 124),Z6534,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4392 u103 103),Z7844,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5097,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 Z2412 109),(R Z5681 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3399,Z6809,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3677,(R Z7227 u24 24),(R u12 Z146 12)⟩,⟨Z1124,(R Z4548 u96 96),Z1124,Z1124⟩,⟨(R u45 Z1880 45),(R Z5266 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2668 124),Z5938,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3874,(R (R Z7504 u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1329,(R Z4707 u127 127),Z1329,Z1329⟩,⟨Z2153,Z5479,Z2153,Z2153⟩,⟨(R u49 Z2901 49),Z6280,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4186 u127 127),(R Z7733 u40 40),(R u12 Z580 12)⟩,⟨(R u29 Z1475 29),(R (R Z4841 u72 72) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),(R Z5599 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6576 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z927,(R Z4426 u96 96),Z927,Z927⟩,⟨Z1712,Z5129,Z1712,Z1712⟩,⟨(R u49 Z2497 49),(R (R Z5717 u96 96) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,Z6850,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36110 ok36110)
