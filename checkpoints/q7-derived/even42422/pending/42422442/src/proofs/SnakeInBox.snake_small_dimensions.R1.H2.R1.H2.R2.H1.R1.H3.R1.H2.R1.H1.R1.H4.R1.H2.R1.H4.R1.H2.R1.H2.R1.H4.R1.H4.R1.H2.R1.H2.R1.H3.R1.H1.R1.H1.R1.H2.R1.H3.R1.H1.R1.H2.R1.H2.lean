import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s21450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (node (lf 95119165653132) (lf 123158724870216) (lf 95119165653132) (lf 95119165653132)) (node (lf 990906280989769924) (lf 81372987424776) (lf 990906280989769924) (lf 990906280989769924)) (lf 9224480056519836713138)) (node (node (lf 1188989884648439812) (lf 1135014318951071772) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633258007) (lf 1116991671687872552) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 90170020102166) (lf 65426915254295) (lf 65426915254295)) (lf 66528440164409)) (node (node (lf 46732801187861) (lf 900827140743299136) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 738675560435449868) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 13154222148) (lf 8523603999) (lf 8523603999)) (lf 3211529)) (node (node (lf 1351717) (lf 11543085096) (lf 1351717) (lf 1351717)) (node (lf 126457260597442) (lf 936856482887630916) (lf 126457260597442) (lf 126457260597442)) (lf 16577847527) (lf 3424585))) (node (node (node (lf 1597579) (lf 12080930868) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 16912449622) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 663629) (lf 107761266884616) (lf 663629) (lf 663629)) (lf 136905641320629)) (node (node (lf 95118293049483) (lf 98966985670696) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953558581) (lf 1135019264605519912) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 107763145932836) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 136905641238713)) (node (node (lf 30238650327047) (lf 1144026468625399884) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309023) (lf 1130517865209397262) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 130855843250256) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 30239724216359) (lf 105564659515436) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 1130522267014070342) (lf 48933703852101) (lf 48933703852101)) (lf 128108541542600) (lf 3539287))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 91268860657676) (lf 16309199059) (lf 16309199059)) (lf 9298276040563618382004)) (node (node (lf 3154370575) (lf 900827139401121836) (lf 3154370575) (lf 3154370575)) (node (lf 1116998273120780468) (lf 9298113871936450363438) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810587) (lf 107763280150566) (lf 1810587) (lf 1810587)) (lf 2072701)) (node (node (lf 1286173) (lf 139651063988310) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 747687708499165220) (lf 12953559225) (lf 12953559225)) (lf 1925315) (lf 3227943)) (node (node (lf 2751782921) (lf 123156980039726) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035271) (lf 1130538760359821392) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 3309923))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (node (lf 103916265447589) (lf 864777995645616158) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771155) (lf 107761669537806) (lf 134704738771155) (lf 134704738771155)) (lf 140204444672183)) (node (node (lf 1155209) (lf 1144021519413788718) (lf 1155209) (lf 1155209)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 127555697705016) (lf 16980353237) (lf 16980353237)) (lf 1148555359906676926)) (node (node (lf 15100797085) (lf 138548935098396) (lf 15100797085) (lf 15100797085)) (node (lf 97926681079912863791333380) (lf 137999850242086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3408193)) (node (node (lf 11745468587) (lf 116560447045686) (lf 11745468587) (lf 11745468587)) (node (lf 630859) (lf 16846225512) (lf 630859) (lf 630859)) (lf 1144045712696983726) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 10940039198) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 13690912844) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 6789149491433807593480) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727329415221)) (node (node (lf 13490004101) (lf 878297595452440606) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957927) (lf 1135007169977434152) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 118757322850326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 66527500640313)) (node (node (lf 99516339626117) (lf 1135014321366990912) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980123837) (lf 936833944040112140) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 936857581392625734) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 88255274414891845003001860) (lf 12885426216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126457193447558) (lf 1130531062973005892) (lf 126457193447558) (lf 126457193447558)) (lf 16577781927) (lf 3490125))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 385069) (lf 139653010145376) (lf 385069) (lf 385069)) (node (lf 53331750395977) (lf 108860778528776) (lf 53331750395977) (lf 53331750395977)) (lf 139104933028069)) (node (node (lf 13758603405) (lf 112155286634531) (lf 13758603405) (lf 13758603405)) (node (lf 66524816023607) (lf 138546787303464) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930377) (lf 114360215797796) (lf 136904298930377) (lf 136904298930377)) (lf 1121531563521933496)) (node (node (lf 100615985488019) (lf 1117009263874179139) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 1130534357884059662) (lf 8523341855) (lf 8523341855)) (node (lf 942147) (lf 1098997064119713880) (lf 942147) (lf 942147)) (lf 3440927)) (node (node (lf 88859811120685952352403462) (lf 11543429164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1130534361642156102) (lf 48933166948361) (lf 48933166948361)) (lf 16040943819) (lf 3391835))) (node (node (node (lf 11074183301) (lf 1335382) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864371) (lf 7379562406379015110684) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 9396125708) (lf 46734814781461) (lf 46734814781461)) (lf 69827109511283)) (node (node (lf 10671480967) (lf 1008900885470511148) (lf 10671480967) (lf 10671480967)) (node (lf 1007677) (lf 1144014369366655030) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 127554489745446) (lf 1826971) (lf 1826971)) (lf 139105000128700)) (node (node (lf 10537312397) (lf 10469310492) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 1044925283906158628) (lf 581699) (lf 581699)) (lf 8929278100447367282850) (lf 3391797)) (node (node (lf 57727112241161) (lf 100067638165556) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1130531064315183192) (lf 128107132035269) (lf 128107132035269)) (lf 1040495) (lf 3309929))) (node (node (node (lf 10134560903) (lf 17047249022) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 900814488306286632) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307415701) (lf 7305793440084505690132) (lf 119311307415701) (lf 119311307415701)) (lf 1144050661371822310)) (node (node (lf 114358739894408) (lf 98966985949236) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056347) (lf 1130517864806744072) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 135252279214136) (lf 16980353181) (lf 16980353181)) (lf 3195139)) (node (node (lf 1843357) (lf 95668115193886) (lf 1843357) (lf 1843357)) (node (lf 125907840344261) (lf 882806692436803640) (lf 125907840344261) (lf 125907840344261)) (lf 1099005867796758692) (lf 3178821)) (node (node (lf 15772016811) (lf 138550679928886) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 2056300) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449944145) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 1597480) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 139651667968076) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747471) (lf 7305739390291907379208) (lf 7449747471) (lf 7449747471)) (lf 66528305913909)) (node (node (lf 7453250302387237781643) (lf 918841536971112478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 954873077803057192) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 8560036937906308562980) (lf 48934106603593) (lf 48934106603593)) (lf 13872496542763149099064)) (node (node (lf 954848892909928580) (lf 1117002671837872200) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 1130534357749841932) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 127556637229126) (lf 193520556818512) (lf 193520556818512)) (lf 3244303)) (node (node (lf 125905692565637) (lf 704552) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 1130537660042870852) (lf 57729259987013) (lf 57729259987013)) (lf 8121032777) (lf 3342675))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (node (lf 368681) (lf 6346391615862070296604) (lf 368681) (lf 368681)) (node (lf 123709085556937) (lf 118756383326216) (lf 123709085556937) (lf 123709085556937)) (lf 136905641205941)) (node (node (lf 112711552966797) (lf 138549404860456) (lf 112711552966797) (lf 112711552966797)) (node (lf 66524279119913) (lf 7379562415175108132908) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454554312) (lf 8781695104366632828964) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1121530463204868280)) (node (node (lf 100065692762246) (lf 1144030866671910996) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819292335) (lf 1130531059751780372) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 135254426697816) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 16845946950) (lf 57729796874249) (lf 57729796874249)) (lf 7315742797) (lf 3375457))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 1134992876326535196) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 7231862345302922264590) (lf 64327403610133) (lf 64327403610133)) (lf 66528440148023)) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548467) (lf 9371846814931498893376) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 8560172056890246201400) (lf 2056395) (lf 2056395)) (lf 2089087)) (node (node (lf 10551816850382935736334) (lf 100066027552796) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 16845668388) (lf 1630403) (lf 1630403)) (lf 7047258181) (lf 3178809)) (node (node (lf 31338833158153) (lf 12080300084) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 1130538760896692312) (lf 128106595131529) (lf 128106595131529)) (lf 7449960495) (lf 3178869))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 1135001672419213352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 7969885233938512265236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144050661371723958)) (node (node (lf 14161191059) (lf 1144021519816441908) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 1130534357481406472) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 108864805060676) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 303139) (lf 109961766567966) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1130531062167699512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719) (lf 3293509)) (node (node (lf 3020251149) (lf 116561118134336) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 16846274670) (lf 44535388872717) (lf 44535388872717)) (lf 893033) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (node (lf 855780147877691534) (lf 138552693194836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879407054862) (lf 7305793433487435923464) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 112434528969722038816768052)) (node (node (lf 9887797112474035109892) (lf 1144021518340046878) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076626847213796245654) (lf 1144024264971190312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 101166076067876) (lf 66526426882121) (lf 66526426882121)) (lf 136905775456473)) (node (node (lf 954862087519248516) (lf 1008918479804039244) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592303) (lf 828747553117241358) (lf 4362592303) (lf 4362592303)) (node (lf 15101305049) (lf 972891875969794128) (lf 15101305049) (lf 15101305049)) (lf 3375389)) (node (node (lf 1026915284114751620) (lf 17046683688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 16845930564) (lf 44535120453641) (lf 44535120453641)) (lf 136904835915977) (lf 3359063))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 900805692213231644) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 134149546344456) (lf 123159329734856) (lf 123159329734856)) (lf 139104664330421)) (node (node (lf 2080497675) (lf 878297596391964716) (lf 2080497675) (lf 2080497675)) (node (lf 106115288719541) (lf 9298023798844391161900) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 134151425392676) (lf 1827037) (lf 1827037)) (lf 2072827)) (node (node (lf 1286299) (lf 138549404860502) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 738675561106538518) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 134156391448686) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 31338833174565) (lf 109962840309806) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 1130531063778312272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8389500973) (lf 3490145))) (node (node (node (lf 4764803079) (lf 16644595832) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 1116979577059868702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 8781388847497343172622) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 113039213253971786519593014)) (node (node (lf 14026924173) (lf 1008901984982138926) (lf 14026924173) (lf 14026924173)) (node (lf 1564851) (lf 1130484879457419272) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 114361557975096) (lf 15101305037) (lf 15101305037)) (lf 115457101795695841518534718)) (node (node (lf 86441664369572064459407374) (lf 116558702215196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 1130512369261789222) (lf 46734412161093) (lf 46734412161093)) (lf 7852564517) (lf 3391803)) (node (node (lf 7046766601) (lf 139650057355316) (lf 7046766601) (lf 7046766601)) (node (lf 7969930299079227113608) (lf 138004279427176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139654017663206) (lf 3252619))) (node (node (node (lf 13356032135) (lf 900827138327379996) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 900818886352863272) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 114359142055956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528440393817)) (node (node (lf 1220629) (lf 1116992774085738550) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 16845438984) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 8560262135479863541828) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 1351843) (lf 123155906297886) (lf 1351843) (lf 1351843)) (node (lf 5839069255) (lf 1130538758749208632) (lf 5839069255) (lf 5839069255)) (lf 16040927463) (lf 3260743)) (node (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531386380) (lf 8559928836122088685576) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7986913395) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 10940022812) (lf 548869) (lf 548869)) (node (lf 103365704237196) (lf 136352864600136) (lf 103365704237196) (lf 103365704237196)) (node (lf 8117504253868195217548) (lf 6125057697579801018376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157)) (node (node (lf 9740205152082650513412) (lf 1144021518205829148) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 900819985864507432) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 107762206408726) (lf 65426781003799) (lf 65426781003799)) (lf 66528306077785)) (node (node (lf 10182981059645083369476) (lf 918841539252813888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559221) (lf 1130494775330652172) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 130855037943876) (lf 17114603743) (lf 17114603743)) (lf 3293449)) (node (node (lf 29140078370853) (lf 11677319208) (lf 29140078370853) (lf 29140078370853)) (node (lf 109964519030918) (lf 1130517868833275972) (lf 109964519030918) (lf 109964519030918)) (lf 16040911047) (lf 3457353))) (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 17046683734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 7674737322161552801800) (lf 6510223433) (lf 6510223433)) (lf 139104664576213)) (node (node (lf 11610988677) (lf 98960543219752) (lf 11610988677) (lf 11610988677)) (node (lf 31339772813353) (lf 1144026463994478632) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622493385) (lf 7969885242734605287460) (lf 123709622493385) (lf 123709622493385)) (lf 136905641107641)) (node (node (lf 47830836371463) (lf 116554004594755) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341879) (lf 1044920335231418382) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 134154378182736) (lf 827459) (lf 827459)) (lf 3522845)) (node (node (lf 88858040197222780681601030) (lf 109962706092076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 1044943975603830854) (lf 57729796874309) (lf 57729796874309)) (lf 136355080093896) (lf 3211609))) (node (node (node (lf 10000375941) (lf 14228414548) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 7084324429206577840156) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 107761535320076) (lf 14295916691) (lf 14295916691)) (lf 9150688575524852891828)) (node (node (lf 9961448981879698046982) (lf 918828892922937388) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136352328261814) (lf 7379517383576880857140) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827027) (lf 8560226090190170095654) (lf 1827027) (lf 1827027)) (lf 1711436586065756220)) (node (node (lf 1279038238836817932) (lf 1144050655733727352) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624304824) (lf 828752501791981604) (lf 106115624304824) (lf 106115624304824)) (lf 1925283) (lf 3309863)) (node (node (lf 7046766631) (lf 136351119769646) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906183) (lf 13959913552) (lf 128107668906183) (lf 128107668906183)) (lf 909419) (lf 3342691))) (node (node (node (lf 4764917767) (lf 17046683683) (lf 4764917767) (lf 4764917767)) (node (lf 101716973625493) (lf 9150449838557864919070) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 118756785979406) (lf 134704470319301) (lf 134704470319301)) (lf 136905775440055)) (node (node (lf 14026907785) (lf 878307492533633076) (lf 14026907785) (lf 14026907785)) (node (lf 2056371) (lf 1130504670667014152) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 12348915768) (lf 14832803997) (lf 14832803997)) (lf 9408965512754617893054)) (node (node (lf 1581215) (lf 139648446742556) (lf 1581215) (lf 1581215)) (node (lf 97926681115941660810297348) (lf 1130534359494672422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547845) (lf 3506497)) (node (node (lf 11611234443) (lf 12214517814) (lf 11611234443) (lf 11611234443)) (node (lf 614411) (lf 138004682096748) (lf 614411) (lf 614411)) (lf 7449976937) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603749406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468879) (lf 123158993305676) (lf 3154468879) (lf 3154468879)) (node (lf 990906280989720716) (lf 8560036922513145774088) (lf 990906280989720716) (lf 990906280989720716)) (lf 68727597867093)) (node (node (lf 109960357789828) (lf 819744752982736926) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 900825483422728232) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 6789149506826970382372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543863466164312)) (node (node (lf 117110136348821) (lf 918844280247222339) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 1130531059214909452) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 114362497499206) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244301)) (node (node (lf 88255274414894044026257412) (lf 13422362664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 107762542280772) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3359055))) (node (node (node (lf 872488965) (lf 12214362166) (lf 872488965) (lf 872488965)) (node (lf 385065) (lf 138555109113976) (lf 385065) (lf 385065)) (node (lf 5436448841) (lf 8560226073697495678984) (lf 5436448841) (lf 5436448841)) (lf 139104933028053)) (node (node (lf 13758734477) (lf 112163272884264) (lf 13758734477) (lf 13758734477)) (node (lf 66524279136297) (lf 139646433148968) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159866671304) (lf 8560262117887677497380) (lf 123159866671304) (lf 123159866671304)) (lf 1121531563521802424)) (node (node (lf 100615985488007) (lf 1117009268907638868) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 16845488142) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 14496399448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 100617059360903) (lf 123156845821996) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1130538759688732742) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 3490139))) (node (node (node (lf 13221666949) (lf 704579) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412501) (lf 7822284264148849655836) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 6051198666989325418510) (lf 64327135158293) (lf 64327135158293)) (lf 69827109511255)) (node (node (lf 11745222791) (lf 1116987276527599660) (lf 11745222791) (lf 11745222791)) (node (lf 516147) (lf 7527172407557188288576) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 130853024677926) (lf 1728715) (lf 1728715)) (lf 1139548161054572732)) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 90170356236324) (lf 614467) (lf 614467)) (lf 1876069) (lf 3424565)) (node (node (lf 3825541157) (lf 105565196386356) (lf 3825541157) (lf 3825541157)) (node (lf 114912455598217) (lf 138003205685336) (lf 114912455598217) (lf 114912455598217)) (lf 8523735087) (lf 3285391))) (node (node (node (lf 11208302727) (lf 711654507528044572) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 918828887084204072) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 7674728321559367811092) (lf 134704738771093) (lf 134704738771093)) (lf 9372063017957968363702)) (node (node (lf 1543675923) (lf 98961818411060) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 1130522262853320712) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9298167940976408625308) (lf 7674737355146901635140) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3219847)) (node (node (lf 1843393) (lf 98966650126366) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 1130511270958104632) (lf 125908377247941) (lf 125908377247941)) (lf 1892455) (lf 3195205)) (node (node (lf 8633859947400709554314) (lf 139650191573046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1130537662861443182) (lf 1679437) (lf 1679437)) (lf 909417) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 11544059948) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 14227783764) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449698319) (lf 7969822176946659196936) (lf 7449698319) (lf 7449698319)) (lf 68727329169461)) (node (node (lf 1155085) (lf 107212987613214) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 109956934729768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 91270471270436) (lf 66526426882133) (lf 66526426882133)) (lf 136905775554793)) (node (node (lf 954862087519248530) (lf 1135017070347386952) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091053) (lf 1130537656284774412) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 13288439878) (lf 193520556769360) (lf 193520556769360)) (lf 3195157)) (node (node (lf 125906229436549) (lf 15033172008) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 1130538759554515012) (lf 40136939708425) (lf 40136939708425)) (lf 8121032745) (lf 3391829))) (node (node (node (lf 1409392645) (lf 12885450816) (lf 1409392645) (lf 1409392645)) (node (lf 532525) (lf 9297870667660967264284) (lf 532525) (lf 532525)) (node (lf 14027432137) (lf 127552476479496) (lf 14027432137) (lf 14027432137)) (lf 136905641074869)) (node (node (lf 7527046286980775231620) (lf 138551552344104) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023593) (lf 7527136367765052981292) (lf 66524816023593) (lf 66524816023593)) (node (lf 778323) (lf 127554355527716) (lf 778323) (lf 778323)) (lf 2056315)) (node (node (lf 100066162565254) (lf 136350381572182) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819292319) (lf 137998642282516) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 15570141288) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 1035927981061849222) (lf 98967723868206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 1130522267685158992) (lf 57730333745161) (lf 57730333745161)) (lf 68726792478797) (lf 3408225))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 774706000279437342) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 7305649321597894688782) (lf 64327135043605) (lf 64327135043605)) (lf 69826975260759)) (node (node (lf 783713206178758790) (lf 1144021519279570988) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548459) (lf 1117009263874195540) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 107764488110136) (lf 1663131) (lf 1663131)) (lf 14093884496544902529118)) (node (node (lf 10551960965571011592206) (lf 105563585773596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 828753601303609382) (lf 1663171) (lf 1663171)) (lf 7315693637) (lf 3211577)) (node (node (lf 57728185999397) (lf 123157382692916) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 14496784472) (lf 128107668971721) (lf 128107668971721)) (lf 8523735087) (lf 3195253))) (node (node (node (lf 13355835527) (lf 878296495806578716) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 1144008871808172072) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 108861583835156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144050111280365750)) (node (node (lf 12013723795) (lf 954863182198366262) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 1130537656016338952) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 8560226106682844512324) (lf 8523620447) (lf 8523620447)) (lf 3326211)) (node (node (lf 319523) (lf 112160789856286) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 138001058201656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798663) (lf 3342661)) (node (node (lf 3020201997) (lf 12885606464) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 16846323828) (lf 59928820162573) (lf 59928820162573)) (lf 893009) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 11678277678) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260774) (lf 139652204838996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407022094) (lf 7674728314962298044424) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 112434676557187076642734132)) (node (node (lf 9887797121270128132100) (lf 94568939094056) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651826838) (lf 954875276826345512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 7305793448880598712356) (lf 53332287332425) (lf 53332287332425)) (lf 136905775456441)) (node (node (lf 1237015) (lf 1117004870861127756) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 882790748645785614) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 118761215164496) (lf 15101305041) (lf 15101305041)) (lf 3391773)) (node (node (lf 1026919682161262724) (lf 95669054717996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 936857584546742342) (lf 57730333745223) (lf 57730333745223)) (lf 136904835899593) (lf 3408215))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 1008892084880736284) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 81373255860236) (lf 1728595) (lf 1728595)) (lf 134705544077493)) (node (node (lf 3154239499) (lf 810742501865848876) (lf 3154239499) (lf 3154239499)) (node (lf 136901614297269) (lf 7822338316140471222316) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 135250937036836) (lf 1810643) (lf 1810643)) (lf 2089211)) (node (node (lf 1302683) (lf 138546787303491) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 1130531059885998102) (lf 17114325151) (lf 17114325151)) (lf 1892547) (lf 3326245)) (node (node (lf 22542605918217) (lf 112161863598126) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 1130534362313244752) (lf 114912455614661) (lf 114912455614661)) (lf 7315497005) (lf 3514795))) (node (node (node (lf 1543626759) (lf 16912449571) (lf 1543626759) (lf 1543626759)) (node (lf 101716973740197) (lf 1134993975837786142) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 9002749776382260445198) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204444672243)) (node (node (lf 1171593) (lf 1116988376039227438) (lf 1171593) (lf 1171593)) (node (lf 1564843) (lf 1130485978969063432) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 8560262128882793775160) (lf 16980386013) (lf 16980386013)) (lf 1148555360443678942)) (node (node (lf 14966579351) (lf 10469687324) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 1044926383417786406) (lf 55531042086981) (lf 55531042086981)) (lf 6778560549) (lf 3522875)) (node (node (lf 57728185999369) (lf 105565330604086) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 1130534363923857512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407344877742) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 918841536836894748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 918833285130780712) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 127553281785876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528440393785)) (node (node (lf 29139004465171) (lf 1144014371850010678) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107765) (lf 698136016963354636) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 9002983993249698086980) (lf 6376054815) (lf 6376054815)) (lf 3514795)) (node (node (lf 1368227) (lf 136350046027806) (lf 1368227) (lf 1368227)) (node (lf 6912925767) (lf 16845832248) (lf 6912925767) (lf 6912925767)) (lf 16577798375) (lf 3293511)) (node (node (lf 95119232770189) (lf 139650862661696) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7231790284410349322248) (lf 114912724082885) (lf 114912724082885)) (lf 7986896979) (lf 3473791))))) (node (node (node (node (node (lf 90119) (lf 10469531676) (lf 90119) (lf 90119)) (node (lf 103365704188044) (lf 139651399532616) (lf 103365704188044) (lf 103365704188044)) (node (lf 936861435992506508) (lf 6789140484234552836104) (lf 936861435992506508) (lf 936861435992506508)) (lf 66528306159669)) (node (node (lf 9740205152082650513412) (lf 774708756708950046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855654) (lf 100061329932328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 936831193113559062) (lf 65426780905495) (lf 65426780905495)) (lf 66528306077753)) (node (node (lf 99516339626131) (lf 954868679756505152) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 1130504670935449612) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 134153572876356) (lf 15101321375) (lf 15101321375)) (lf 3326217)) (node (node (lf 88255274414894044227608610) (lf 12080021544) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035937878814244998) (lf 1130522266879852612) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040911015) (lf 3375437))) (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (node (lf 3154485289) (lf 136354475212896) (lf 3154485289) (lf 3154485289)) (node (lf 663625) (lf 7969885227341442498568) (lf 663625) (lf 663625)) (lf 139104664576181)) (node (node (lf 13758472325) (lf 100066497314856) (lf 13758472325) (lf 13758472325)) (node (lf 66524279136309) (lf 1135023662652096552) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930389) (lf 8560181053094384680996) (lf 136904298930389) (lf 136904298930389)) (lf 136904835801273)) (node (node (lf 47832447049751) (lf 116561319477332) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 1130531059349127182) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 135253889826896) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1130531063107223622) (lf 44535120437257) (lf 44535120437257)) (lf 136355080077512) (lf 3277145))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 9297933718055750565916) (lf 1482805) (lf 1482805)) (node (lf 1089987672217763986) (lf 114358605185036) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 9298276040562678857908)) (node (node (lf 10671480971) (lf 918841537910636588) (lf 10671480971) (lf 10671480971)) (node (lf 136352328261812) (lf 7379562419573154644020) (lf 136352328261812) (lf 136352328261812)) (node (lf 1827019) (lf 8560262118987189125158) (lf 1827019) (lf 1827019)) (lf 1711436586065690684)) (node (node (lf 1279055281468424212) (lf 1144052856904466556) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1597507) (lf 882795697320525860) (lf 1597507) (lf 1597507)) (lf 1990851) (lf 3326247)) (node (node (lf 31338833174537) (lf 138550143057966) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 13959651408) (lf 128106595147913) (lf 128106595147913)) (lf 8523735143) (lf 3178857))) (node (node (node (lf 4765048839) (lf 17046986878) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025317) (lf 1144001175227121694) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 738671709997269012) (lf 134705007239381) (lf 134705007239381)) (lf 140204310421687)) (node (node (lf 1712269) (lf 954862082686738484) (lf 1712269) (lf 1712269)) (node (lf 1400987) (lf 1130511267736879112) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 130854232637496) (lf 16980353229) (lf 16980353229)) (lf 3162371)) (node (node (lf 1843359) (lf 10603528222) (lf 1843359) (lf 1843359)) (node (lf 97926681115943859833552900) (lf 1098969578946330662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547813) (lf 3522881)) (node (node (lf 15772000427) (lf 123157516910646) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 138005084799084) (lf 15772262603) (lf 15772262603)) (lf 7449976913) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 13087522846) (lf 1106053) (lf 1106053)) (node (lf 3154436111) (lf 136353133035596) (lf 3154436111) (lf 3154436111)) (node (lf 7449747527) (lf 91268592222216) (lf 7449747527) (lf 7449747527)) (lf 68727597867061)) (node (node (lf 1006739467) (lf 900806791725080606) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 1144019866924613672) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 13872496543863466033208)) (node (node (lf 117110136283269) (lf 918844288233209928) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 85221547278348) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 8560262136579375169606) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162383)) (node (node (lf 99517413499013) (lf 13690830888) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 138001863508036) (lf 44535120453701) (lf 44535120453701)) (lf 66527500738633) (lf 3408207))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (node (lf 532527) (lf 139654620758136) (lf 532527) (lf 532527)) (node (lf 6510223437) (lf 114358336749576) (lf 6510223437) (lf 6510223437)) (lf 139104933028021)) (node (node (lf 95118293049477) (lf 116561319460904) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953542185) (lf 7822203208151649861676) (lf 35737953542185) (lf 35737953542185)) (node (lf 136354476007636) (lf 972867686713983012) (lf 136354476007636) (lf 136354476007636)) (lf 9187586568371679461560)) (node (node (lf 86871553228934) (lf 1135023662652096579) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575599) (lf 747682760227078164) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 130856380121176) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 13288824902) (lf 57730333810761) (lf 57730333810761)) (lf 1126030764498567338) (lf 3539291))) (node (node (node (lf 13221798021) (lf 1597526) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 864776896133988380) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 6125057700878335901710) (lf 64327403610181) (lf 64327403610181)) (lf 69827109511223)) (node (node (lf 11745353871) (lf 1116999921515298860) (lf 11745353871) (lf 11745353871)) (node (lf 94905178124558540946620442) (lf 7822320312737077985344) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 7305793459875714990136) (lf 2056403) (lf 2056403)) (lf 139104999932092)) (node (node (lf 8117414155484147122316) (lf 95667980976156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 1107975678689460260) (lf 680003) (lf 680003)) (lf 7315726437) (lf 3424567)) (node (node (lf 2751766537) (lf 112162266251316) (lf 2751766537) (lf 2751766537)) (node (lf 128107668906181) (lf 1130534362850115672) (lf 128107668906181) (lf 128107668906181)) (lf 909359) (lf 3457393))) (node (node (node (lf 13355786375) (lf 878288799225069596) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 94563771711528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 107762072190996) (lf 134705007206597) (lf 134705007206597)) (lf 1144050661371822262)) (node (node (lf 10134659219) (lf 107214464008244) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1130531058946473992) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 7969885260326791331908) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 123158188507292) (lf 100066161770526) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747289221) (lf 1130512370469748792) (lf 117111747289221) (lf 117111747289221)) (lf 7047274567) (lf 3227973)) (node (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 1130538762373087342) (lf 59928551710733) (lf 59928551710733)) (lf 909393) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 11543273516) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 123159530176596) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449665551) (lf 8560117987306438590472) (lf 7449665551) (lf 7449665551)) (lf 112434676557187077582389300)) (node (node (lf 42333143932939) (lf 1135014319085289502) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653869361651925158) (lf 1117002666804314152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 7305739405685070168100) (lf 53332287348809) (lf 53332287348809)) (lf 136905775554777)) (node (node (lf 954862087049461892) (lf 954875284275494988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091037) (lf 10403020812) (lf 16980091037) (lf 16980091037)) (node (lf 15101321433) (lf 130855172161606) (lf 15101321433) (lf 15101321433)) (lf 3277077)) (node (node (lf 810742502000967812) (lf 16643981352) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852103) (lf 13154607172) (lf 48933703852103) (lf 48933703852103)) (lf 7047028777) (lf 3424597))) (node (node (node (lf 2483134469) (lf 13087801408) (lf 2483134469) (lf 2483134469)) (node (lf 532521) (lf 774704900767809564) (lf 532521) (lf 532521)) (node (lf 15101206733) (lf 9127690248) (lf 15101206733) (lf 15101206733)) (lf 139104664461525)) (node (node (lf 1171471) (lf 139648916504616) (lf 1171471) (lf 1171471)) (node (lf 11511308765289750364200) (lf 7822284272944942678060) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778315) (lf 11006738468) (lf 778315) (lf 778315)) (lf 1024123)) (node (node (lf 237595) (lf 136347495612483) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 1130534358286712852) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 16375513196) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877828) (lf 1044949473161969744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8389501029) (lf 3440993))) (node (node (node (lf 1543577607) (lf 16644333688) (lf 1543577607) (lf 1543577607)) (node (lf 93089501971846011145191444) (lf 819741997224230942) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308436063486623812) (lf 7969732108252646506510) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 69826975260727)) (node (node (lf 9597722761) (lf 819750800632234030) (lf 9597722761) (lf 9597722761)) (node (lf 1548443) (lf 2056219) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 8560181064089500958776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777399830) (lf 109961632350236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 1130504672680280102) (lf 1728707) (lf 1728707)) (lf 7315693605) (lf 3277113)) (node (node (lf 3825541129) (lf 136351522422836) (lf 3825541129) (lf 3825541129)) (node (lf 128107668906121) (lf 14496522328) (lf 128107668906121) (lf 128107668906121)) (lf 140203773485231) (lf 3277173))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 819750793317302312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 7969930269934786052116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 14161207443) (lf 100066497577014) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 1130538755527983112) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 936856481880997956) (lf 6510338079) (lf 6510338079)) (lf 3350935)) (node (node (lf 352291) (lf 116558836432926) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 1130534360702631992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798631) (lf 3162439)) (node (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 16846340214) (lf 59928551661581) (lf 59928551661581)) (lf 860241) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 13087653934) (lf 1204363) (lf 1204363)) (node (lf 1071952929991475342) (lf 15033172054) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 7969876220142187741192) (lf 1712209) (lf 1712209)) (lf 139104933028083)) (node (node (lf 11610988683) (lf 107213926793256) (lf 11610988683) (lf 11610988683)) (node (lf 9076653868811560468630) (lf 112155958018088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 7969876235535350530084) (lf 66526963769429) (lf 66526963769429)) (lf 136905775325369)) (node (node (lf 30238650327059) (lf 1135019264605519939) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 1130512367651176462) (lf 8523358271) (lf 8523358271)) (node (lf 15101272273) (lf 127557308317776) (lf 15101272273) (lf 15101272273)) (lf 3440925)) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 936857582399258694) (lf 48933166964745) (lf 48933166964745)) (lf 1117020816129425608) (lf 3424599))) (node (node (node (lf 10000343173) (lf 13691543628) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 1116978477548240924) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 738667311950757900) (lf 5839167571) (lf 5839167571)) (lf 9298276040563618513108)) (node (node (lf 2080497671) (lf 864785697394393132) (lf 2080497671) (lf 2080497671)) (node (lf 136902151184567) (lf 819750795464851502) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 8560118003799113007142) (lf 1810635) (lf 1810635)) (lf 2056435)) (node (node (lf 1269907) (lf 138551552344150) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1130534358420930582) (lf 1581121) (lf 1581121)) (lf 1892515) (lf 3162407)) (node (node (lf 57727112241189) (lf 116559910174766) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1130537660848177232) (lf 128106595147973) (lf 128106595147973)) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (node (lf 99517816152213) (lf 7084369466302363254814) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486509076) (lf 90169483231246) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 136905775538359)) (node (node (lf 14026924169) (lf 1135002774548742190) (lf 14026924169) (lf 14026924169)) (node (lf 1564827) (lf 738675560167014408) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 972878681830260792) (lf 15101304989) (lf 15101304989)) (lf 1148555360443678910)) (node (node (lf 8191210140077751713934) (lf 123155772080156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 1130531060959739942) (lf 46734412128261) (lf 46734412128261)) (lf 16443580645) (lf 3350935)) (node (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 1130537662458789992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139654017663150) (lf 3449251))) (node (node (node (lf 1122313) (lf 954870333855924252) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 98961818288168) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 9932996628) (lf 65426915254343) (lf 65426915254343)) (lf 66528440295513)) (node (node (lf 46731190509587) (lf 900825483422728227) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 1130481581190922252) (lf 4094009373) (lf 4094009373)) (node (lf 1040479) (lf 118760409858116) (lf 1040479) (lf 1040479)) (lf 3547567)) (node (node (lf 1400995) (lf 138549069316126) (lf 1400995) (lf 1400995)) (node (lf 5839052807) (lf 1130512371275055172) (lf 5839052807) (lf 5839052807)) (lf 15638257863) (lf 3342663)) (node (node (lf 846771849111306380) (lf 116561655005256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 7305577260705321746440) (lf 121510062301381) (lf 121510062301381)) (lf 16577896691) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 90169080578056) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727329415253)) (node (node (lf 13490004103) (lf 878296495940796446) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407855638) (lf 1116992771199516712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 114359276273686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 66528305946681)) (node (node (lf 117110136283283) (lf 105558888177728) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559197) (lf 882790748511567884) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 8560226107782356140102) (lf 17114587295) (lf 17114587295)) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 12214255656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 1044942876092203076) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577781959) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 12214255651) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461229) (lf 138553498501216) (lf 4362461229) (lf 4362461229)) (node (lf 794705) (lf 8560181037701221892104) (lf 794705) (lf 794705)) (lf 134706483601589)) (node (node (lf 11611119757) (lf 109964249595944) (lf 11611119757) (lf 11611119757)) (node (lf 35737953558569) (lf 136347495612456) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762026697) (lf 108862657576996) (lf 136903762026697) (lf 136903762026697)) (lf 1121531563521933528)) (node (node (lf 10256777044238822162438) (lf 1008922877850550356) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 85221681496078) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 127557845188696) (lf 843843) (lf 843843)) (lf 3408159)) (node (node (lf 88859811120682653817520134) (lf 116559775957036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 108862053908550) (lf 57730333745221) (lf 57730333745221)) (lf 7449976939) (lf 3359067))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579221) (lf 9297978754052024352796) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 118756651761676) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 11745222795) (lf 954870334929666092) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 7379562420672666271798) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 118758396592166) (lf 2056415) (lf 2056415)) (lf 139105000128732)) (node (node (lf 1279055281468424204) (lf 86871887822876) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 565315) (lf 972867689868099620) (lf 565315) (lf 565315)) (lf 1990819) (lf 3457327)) (node (node (lf 57728185999399) (lf 139649654702126) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013061) (lf 16846028880) (lf 119311039013061) (lf 119311039013061)) (lf 909415) (lf 3211625))) (node (node (node (lf 9597689991) (lf 17046683715) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 864785690750451752) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 101165002326036) (lf 134704738771141) (lf 134704738771141)) (lf 140204310323383)) (node (node (lf 1712265) (lf 954870335466537012) (lf 1712265) (lf 1712265)) (node (lf 2056363) (lf 1130512367248523272) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 134152767569976) (lf 14832738461) (lf 14832738461)) (lf 3187075)) (node (node (lf 1581213) (lf 94568603549726) (lf 1581213) (lf 1581213)) (node (lf 117111747322053) (lf 16845684774) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 3547567)) (node (node (lf 11745452171) (lf 136351656640566) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1269868) (lf 13758980235) (lf 13758980235)) (lf 909421) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1335336) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 138552156323916) (lf 7449468967) (lf 7449468967)) (node (lf 5436399631) (lf 7231952413996934955016) (lf 5436399631) (lf 5436399631)) (lf 66528306044981)) (node (node (lf 9597722763) (lf 918821190502998046) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669463) (lf 918844280247222312) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 7969741127546529169444) (lf 53332287348821) (lf 53332287348821)) (lf 13872496543862660726840)) (node (node (lf 810733704834072708) (lf 954873085252239432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091061) (lf 137998105411596) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818520) (lf 118760544075846) (lf 193520556818520) (lf 193520556818520)) (lf 3211535)) (node (node (lf 125906229502117) (lf 14227767336) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 1130534361507938372) (lf 48933166964805) (lf 48933166964805)) (lf 57731139051561) (lf 3457359))) (node (node (node (lf 2483101701) (lf 12885426211) (lf 2483101701) (lf 2483101701)) (node (lf 4362444841) (lf 139654889193596) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 8560262102494514708488) (lf 6510223433) (lf 6510223433)) (lf 136905641205973)) (node (node (lf 112710479093893) (lf 136350381572136) (lf 112710479093893) (lf 112710479093893)) (node (lf 66524816023605) (lf 7084360466799689891884) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354476007624) (lf 118758262374436) (lf 136354476007624) (lf 136354476007624)) (lf 1121531562716496056)) (node (node (lf 100066162565266) (lf 1135023667417153620) (lf 100066162565266) (lf 100066162565266)) (node (lf 17114341567) (lf 1130504671472320532) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 134154915053656) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 1035927981531652258) (lf 138550008840236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 13288562758) (lf 48933703852041) (lf 48933703852041)) (lf 8389501035) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864357) (lf 9298023790048298139676) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 6789140487533087719438) (lf 48933972254741) (lf 48933972254741)) (lf 66528440279127)) (node (node (lf 96217938911371) (lf 1135001675037114412) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564861) (lf 9298059838636526469184) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 7969876246530466807864) (lf 1728667) (lf 1728667)) (lf 1139548161054572732)) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 11007123492) (lf 1614019) (lf 1614019)) (lf 7852597349) (lf 3522871)) (node (node (lf 7046766629) (lf 116560312827956) (lf 7046766629) (lf 7046766629)) (node (lf 119310502109321) (lf 1130537661385048152) (lf 119310502109321) (lf 119310502109321)) (lf 8523735147) (lf 3482023))) (node (node (node (lf 10134610055) (lf 107212853018652) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 1008900880973791272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 7674737328758622568468) (lf 134704470204565) (lf 134704470204565)) (lf 1117028513516142774)) (node (node (lf 12013707411) (lf 1116999922052169780) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 137997836976136) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 8560181070686570725444) (lf 6510338135) (lf 6510338135)) (lf 3285391)) (node (node (lf 1335331) (lf 105563719991326) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1130522266074546232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535) (lf 3260741)) (node (node (lf 3020251173) (lf 112163071557696) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 15973179502) (lf 59928820162629) (lf 59928820162629)) (lf 7315726417) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 136353669906516) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054918) (lf 101164197019656) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 112434676557187077582258228)) (node (node (lf 42334217805837) (lf 1144003926154002462) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1135017065582231592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 8560118002699601379364) (lf 66526963769431) (lf 66526963769431)) (lf 136905775554745)) (node (node (lf 7822230220957683957892) (lf 1008918477656555596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592311) (lf 738675560569667598) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 134153707094086) (lf 15101321425) (lf 15101321425)) (lf 3211543)) (node (node (lf 1026919682631049378) (lf 16912449576) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 13154345028) (lf 57729796874311) (lf 57729796874311)) (lf 108807751456828358694338600) (lf 3539285))) (node (node (node (lf 4630618117) (lf 13423108168) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 810733698323644444) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729)) (lf 139104664461493)) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 11511308769138242388008) (lf 8265006130714777223212) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12765696389844098957338) (lf 130852890460196) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 1040507)) (node (node (lf 253979) (lf 136352529055830) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 16845537300) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 16509747308) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 2751782949) (lf 105564793733166) (lf 2751782949) (lf 2751782949)) (node (lf 99135164195684672269221896) (lf 1044949471014486096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8389501005) (lf 3473761))) (node (node (node (lf 2617319431) (lf 16643981379) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 864777994169024542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544182333624451366932) (lf 8560027918612425900046) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 69826975031351)) (node (node (lf 1171597) (lf 864786796906020910) (lf 1171597) (lf 1171597)) (node (lf 2056381) (lf 1130481580922486792) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 108863999754296) (lf 15101305045) (lf 15101305045)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399822) (lf 112160655638556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 882796796832153638) (lf 1613893) (lf 1613893)) (lf 7852564549) (lf 3359035)) (node (node (lf 7046897705) (lf 138550545711156) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 16846094424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203773452463) (lf 3211639))) (node (node (node (lf 13355901063) (lf 878307490923020316) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 900815587817930792) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 936830093601931284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440393833)) (node (node (lf 7748434236364146507923) (lf 100061330038838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 10402988040) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 114362363281476) (lf 778327) (lf 778327)) (lf 3449251)) (node (node (lf 417827) (lf 10603905054) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1130537659237564472) (lf 1630279) (lf 1630279)) (lf 6912794663) (lf 3211591)) (node (node (lf 7315234829) (lf 136352327729216) (lf 7315234829) (lf 7315234829)) (node (lf 12249124497688531386436) (lf 6124958618387998687240) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1657385143260479568) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 12080021539) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260750) (lf 16643981398) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 8560172030501967134728) (lf 6510223437) (lf 6510223437)) (lf 136905641320661)) (node (node (lf 13758472331) (lf 98959536488483) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 1117004865827602472) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 8560172045895129923620) (lf 66526963769417) (lf 66526963769417)) (lf 136905641238745)) (node (node (lf 47830836371475) (lf 1135019269370642508) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309039) (lf 936833944174329870) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 13959528528) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473693)) (node (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1130517868967493702) (lf 57729259986953) (lf 57729259986953)) (lf 136355080093924) (lf 3490135))) (node (node (node (lf 11074084997) (lf 13690830915) (lf 11074084997) (lf 11074084997)) (node (lf 16308936883) (lf 1134992876326158364) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 90169349013516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9298276040563618513076)) (node (node (lf 3154239495) (lf 878307491996762156) (lf 3154239495) (lf 3154239495)) (node (lf 136902151184565) (lf 9371765740242601426990) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 101166210285606) (lf 2056413) (lf 2056413)) (lf 2056427)) (node (node (lf 1269899) (lf 139648916504662) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 16845553686) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990891) (lf 3211559)) (node (node (lf 3825541159) (lf 11677646894) (lf 3825541159) (lf 3825541159)) (node (lf 119311039013063) (lf 1107999867945271376) (lf 119311039013063) (lf 119311039013063)) (lf 68726792233005) (lf 3162467))) (node (node (node (lf 4764852231) (lf 16912449603) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573477) (lf 9150404802561591132190) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 8560036925811680657422) (lf 119311307530437) (lf 119311307530437)) (lf 140204444672231)) (node (node (lf 1712271) (lf 1135014320159031342) (lf 1712271) (lf 1712271)) (node (lf 2056383) (lf 747682759421771784) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 118759604551736) (lf 14832804045) (lf 14832804045)) (lf 1148555360443547838)) (node (node (lf 1302685) (lf 136349911810076) (lf 1302685) (lf 1302685)) (node (lf 97926090784102505085681668) (lf 91269867864102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638241477) (lf 3375425)) (node (node (lf 3154485291) (lf 112162400469046) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443753096) (lf 1130538761970434152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139654017630382) (lf 3506553))) (node (node (node (lf 1188972292462395396) (lf 1116999920441557020) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 65424767508503) (lf 1008905279020367912) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 134150351650836) (lf 48934106488855) (lf 48934106488855)) (lf 66528440295481)) (node (node (lf 29139004465157) (lf 900825483422752832) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107757) (lf 1130485979237498892) (lf 8389107757) (lf 8389107757)) (node (lf 778271) (lf 127556503011396) (lf 778271) (lf 778271)) (lf 3178761)) (node (node (lf 1466531) (lf 139648580960286) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 936856485035114564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257831) (lf 3408201)) (node (node (lf 103365704237220) (lf 13422477384) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912724033677) (lf 7674512142180183867400) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p21450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a36fc6bb0dbd1b8635d86e0836305ec0d841af82f606ba1f4c35307d1053609c814c833b05e40ce419b82f2066a0cbc179032d06660bc819886eb0d3c1ba45ad8d7e16b2364c6b90d911b1e35c86c6888b0d54222419582f206520aec13b02b91b3e35c86ce9c0b0c046b24371869e0dc21b7c34f06dd367e03a8d9e870f161c1c34dd580ea38126e1c6bb1b8506d603c81b49b030d3c6c04d6789ca359a102c3ff06e1069e2b781731baa069a100c20105a60812713c06d1b4538962c18da29aab0cc46aa47458eba1d12711c37913a137566ea85969b3f05ec1488d9e9c4305ec1468589035d374e0bd8dd28f271fa43c9437f86920dfa1b1c34706c5387e0b981a69c1f00b4042437f88fe0dfa6fbc1731bed374e2c48e0e8e1b374c3864d9380f2364a70ec7450a561d743e1438786a201dc1c34e1b89be11d26d8c4f31b61378624d8a168e7b071413e873d1bc1380e3f0870c807b00f404544698abe11a470147578fea1d5c1664e118afa38426d4c53f0bb50e161a8857d078a0e126c4c17b1b1111ee0bd8da888ef11dc25d847a86e70d3c1b94e198af6167a70bc2d3043137ae1e88dea851f0a3c1614de182e637823b5c76b0fc61c040424e118abe384232dc65b0a91385602c8dfe836705ec0d94e13803a02ca6f0c5751bc138461de859c9c1f0a340d94e0d868e00c41b14e03869e380a705c71b0e4d38260f482ea9baf375c3b541178296045a701c04b1c05381e0b98577034d38162bf8daa9c070f341b94e01840e034a6ffc3490ae611f41bf4dfd801a005c23481109bf713142004df98a9a165a6fbc20f034937d61a38557089a0d8a6f9c66b0baa15226f8c0791b4137362b184671b991d961a787648e830a0c3a04def8ae612141bf47d98ada01643e480850e071ebc381429b80d2022a14cc29905b20a6a3a0c1731bdd1c4606187410fb21c426f7c56f00c2069a34bc5fd0d2e19ba1c0c351070109de039838484e709dc16882729b1301e46c44ded879237ae2af859c826712fc25c83350dbd04be0998017025d19160bc8045032903b6076810e8c83191429886409bd30b5c16786e08adb15b42cb4de78ace06720fcc3310525061e0b8803503f2061a338c0ed011e009a321c5fd0c8519b633685390ce137961968d9a8eb71ffc16687670eb51d363ee874c8c03194432589ea888311043004de38eee1f4e3f187d29bc309f40d34ddf803215223eac7370f971f2c3ea4ddd84760baa6edc17b0b0a15226ecc5df0dfd1cce04187331baf1f8c3804dd58bbe1f123bac7751ba71f8437f4dd187620e5c5734dcf83c208623cac7dd0f2937361a783cf00820dca2ffc5490d7a17fc26a4dcb879a16723edc5790b3d062e0b88d7d03151bde37b87da86c30d1c1b04dc98fc21dd26e3c27d15051d460b881868e7b0ad439e87e10ea11b2e31c86ca9b8b03b40884dc38a0e0cec3704dc189be0d9c2014dbf826e0c9406081569b7b1adc32586d29b770bfc2df86c49b731ee43dd87629b6f1ae4270862b0d9d36d635d832f0dc1122e24586eb8f3a1ca20a2c1350a1e11440a246cd89ca1b3208cc5c91a41044e089800f02311ba600586eb0dd1365e03b8d969b671aec32d86df098618026d8c5110dae36be3f987b09b5b15842d04dab82f60a2c0d9446d9306174c4cc446388c611b426a4da98afe06ca6d3c4df080d1ab631986ac8f4b08ec14a46ef877e1d4a250c6ef0f4a12823d1c0ed02611b8e35d86e28eab1f2c3aa438386a20e0a003c34f02f201340134001800e00043d147138fc61c4a3e3c3bf0f8d36062b3804d06e11dc63d787708f47040c3d184a0877f1f8c3994383877e0e0a1e0c3c10e7715f46d140ef81de0baa37ac6f50e75024609f80908e4b36043924da586a20e0a6d1c351070936861a88da09b3b367439247fb8b82087a37cc6f90e551e3e3fd878e9b43162c1c24d9f8b1206ca3c5c78b1b3b1fd43d84d9b83c2087a6ccc4df08e5365e2c3838986a20e226cacd830a21364e1a8858b071106d60bd858b0369364626c843108051db63b6870b8fb21c2a6c7c7f50f151c563e587148f471e8c3894d8d8d721b326c5c7e30ed536262c581b29b0f1ec43ccc7f50f31361638d87b28df31be43c74d838fce1eca6c0c7f50fc91e7e3dd879e8f3b1bdc3ce4d7f86120d0a6bec7710f5e1ce26bdc4e5081135e61828d688f471f8c3d1474b8e961f7438e46dd8d761b72361c60d05f61b0a6bbc74b0fba1faa2d2c1e10435168e2d1852d0b4935d629c853f0bb135ce296852f0bb135c637d87ee9adf024c6b447cd8df21f326abc2fd1aad35b63f987e49ac70be46b14d6b82fa05fc1754d6983c2080a6b3c6b906261b3a6b2c6b50d85358e35a860d0d8535866a7833e9abf1d8438dc7e90e351d263f487489abb0d4c1aa84d49ab710f42454d5981f2180c23a4d578b721b126aac23b1aa7078418582ea9aa304d40a24d4f8fce1d823dfc239050d1d962b183728bbf1f8439e45dd8bba14dc2ef46fd8dfa1d92373c6e70f7e14aa3fdc7cf0ff51d1e3e787468fcf1fa43f34d498d6e35226a6c75f1a971fd43924d4989fe04dc2e483290dae055c6a3c7fd0e5b1eec39647f38fea1fca6a2c30b03fd1c863f987f50ebd1bee37d87209a87109c6a0c4f10a2134fe09a82f3028934f609b84f50636055269dc3e50801) (ReplayFast.packedGroup 6 0x144a025c56300960dcc057c0af02993b1e0ab8cf39b3a143a615ccf318560e4c6834ec589c618ac7584e9f8d6a3a7a758c3150d9d08862748eb0843b088416d821c9d8710f43c84e9f9d3e1b12760c5031d7f0ce43704ebd8aca06620d7c589035d3aee1848d8c82b31404194865702b13ab675687ea9d73172c75bc3290a021b5a75ac5930d213a2607c8e888eb71adc32682390eb61b520acc1250db2351c0ac47fb816a1fea759c6610dbd3ac618a8d8c87f30f841fc4eaf8c5a1b3a756c79508b107e60d581f89d1b13e47464eab863a1b52747c4fd1d1d3aa617d86131ac91f7e28587890fbd3a9e1898d8c9d4b0c4c74b409d81460272751c4ff06523a3a04ec09d004d3a8626284069d3f1d643f74e658a02399274ec4750996101a74dc5b707c21b143aec75d07ed0a161f083f6833f067c1424d7785f635dc6b24e998e9a1ca274bc4db1b193a562c281ae9d271fcc36b4e918356032c10c47978e461e5a747c5c90dad3a3632586d49d1713fc06081589d13180c138441987c21062743c071004d3a163f787890a153a0e055820298ab160462a4e81892e144a73fc3290daa39f66a381569cf7161c1c0478f8f1e105a73cc5d30dad35de6bb82589cef1fdc73ac7e70d8539ce16d81fe9ce3182c6b24e6f89fa3992736c60b1c0935b66b68d649cd71d643fe4e69865a087a230c46109a9399e32b86d49ccb0c8c32686d49cc7033410f4e619ae6397e2bc85a09cbb1e1c38f479f8f3e1ff23aec75d0fdd396e2b28196832b01240ca4e598236191c14b4e578ac2065a72ac5611ca700fc0cc46ef8ab2093c3774e5180a601fa727c0f1004d39362bb81a49c971ccc01a4e4981e2043a723c33b0a0e1b7a722c5030dbd38960398e249c870e7c4c543c78ace0f1c10247c380e21f0a6d4c5391b51390602281989c73159c71c41178086045a6d5c0751b5503b60248267032a0c440764e359c6a1ce2135c0490aca09ac0cd4e3f8d0a00b43dc4e3d8ace01341ba4e3b8056014c0414e39809a0dca3b2c3bb0409012e0258764840b011c1024df78ae237da71bc2630335156612785589c6b1c0c03f4e338ab60d822acc559031116b61f285ac9c6308ec14b46ef8dde0ad2717c0831bb20692716c6a507a6168a3bac6a50b3d1c1e3ba80808dcb1b94383809a9c3f09ec4c34035806a07cc3a8406180c209ec70f47c78aca066a2b6c03b072206243e3856c9c5708ec19882969c5314b46d14e23807e022a707c30b1ad137ce2b081989bdf113c1b14deb8dde0ada6e6c1b30362066c6aa81989b97159c0cd47798ace06621c2c06d0709128625087788817015c0e48e0e880b101425e840a8f87085c3e1437f80c60dfa6dec7b10a1d368619583429aaf143c37687b2996308ec13642438486110262ec1e90a910eb61d68c5c8fbb16043ee47e18c6611c21d6c3ad081e32a23b6c553011a00dc0fb809b0eda0d821d6cca9075a329c1e2806d0bea1f82651c14f192f14240b64c5b9ae61f6a62cc33505d531566ba867298a7136c3634c518b060e22625c7910e311fa624789908fc7136420047e188220e242c18cb0875b31741d6806b1b421f823ecc10701ed165e2a786850b2d0eb662e8ca9081e0eb464f8ca6875b31741d68ca91946103c62c898a8eab08340d243ad98aa0eb46548755193e314c62887e30d4a37ac2bc87d88fc7315465483ad0eaa327c62884691896373462d8c53189e09cc1288e228eab1fa464b87e280171d540054c5599461f866ab8ca8875b32a41d687e118aa327c1ca8c529b7701ac04543ad99520eb46abc40f194d0eb61d68c97808201b404547cf8f9e325c0e18c8a8f8311cc39dc4cb08050eb63e0806d0e760eb464e83a31955329604686e88ecb11bc3b24ca380da369264fc06d0e75326e283815c99230f9c0484c8d8d3e11e2628cc53071a314262ccca5038632321d6c3ad0742327a62bc49713fd1fd602e820d0ade06923f4cc57072e314a3f1cc57074631423f0cc55075a315a123c1f1048e0b322fec6b10bfa1aba3eecd750cd11f66207840d18b11f3e0eb81bf19211f0e2c281b08f831f04651838d19391f061d0839519351c5638a800a8f7716046f947b9873e1f6239ec0570e7908161a782048f5f0d246f747ad8d6a36ea365c6b90d951eae27c8dbc8f53157c6e54151826e05420abc13702ad06160b88184831305c40c44147826a051a0a1c13502850d7e1a3835e86cb0d1c1b24159826e05620aac13702a9054e09b8152835305cc0d441a382e6068a0d2c17303491b6635b86d88dab1adc36a46d38d6e1b4a3b3c6b51aad1b0e35a86c28d8b1ad436246d78d6e1b5a3a7c7670e9d1cbe3b3872e8e471d9c39147598f761d623c4c7bb0f711d763dd87888de71d7437947058eba1c12378c7af0de11dee3d7877a8f0f1f3c3c347838f9e1e0a3c0c7dd0f011bb63f486ec859b1fa416647918fea1e42384c7e30e111b963f086e48a571f0c29547a78f8214aa25bc7ad096d1e463d384b68eb31eac25b46ed8f5212da21fc791087d0b363ac82cc80171bb400546e58dca002a378c6f100151bce379800a9c0f01947034e15873a385213bc35104ed379e0bc8de688831af422041878aaa061a6f4c5031bd11b3635c86cc9b7f13fc6df438380ee0e0a6d6c57f1b5903de09e80f683d705f40f546db8d76)) (q (ReplayFast.packedGroup 6 0x9ca717c0931b4d042609e823d1aa503461808e2f1aa1033e06880ce815f0424057474f8e9e1fc2717cd711c0906c603a81b0820b0414084802698af137c62b4e1986ce1012709c2e105a60b9462e4e01943a04944bc4def85c20b4c13740cf819e009a6f3c26f04e2377e02481989bb308fc3108db29b6308f40134d958c621aa26adc30b1aa635ac11f854896b7137c1b38b5b08e12e8e273814c8ccf199c5d141eb87ca0f9c0f54c5d9ad631741754d4d808a37ca64dc23f05d50546092815098bf14c4296866e97ef0c2c5fb401d803a04c262bc36708012fe672384cf1b852fde0ff825b84b60baa5f7c50706761b8a5dac10b02992e9e2eb8548974719942a44663894e198a5cdc6fd067d2e2e70280f90c0611da5c3c4fb02ad2dfe18880b104052da62ea85ac96cb0ccc1754b5f824a13ec0aa4b5b899610025abc5b70d89198e1b384768cbb152432e81ad0529197632e86630a912d4e35b8db08347015c0d1456d85fa39722adc55b0ad9012e2b1804a969f0c9c73c4af789de2bda5a6c5011cfd102e1d9840a969700e46f74b49893e315a21fc34d087d2d1e17e8eda963f140458f4b1986462c6255dc30f15752d161808146968700ec7194b4180ca39323fac1c30fe91ebe03187ae8ef301343bc4b3989d23ac2596c04d1bcd2c9e7518daf1a852c8e2168510963f0ca436a4b1b86021c6c3f38d511d12381258cc4f91ccd2c5e28183350dbd012e1b784e7009509fe2808d4b0fe6055413f86d4962b13cc2874b0d861604e40538d55097e0532584c4ef0a1d122e2458154832f02340198196960f13d435b85111b621ec42e08d4b1bca02d40ab4b018a1e36bc36a4af7891e356a56fc3e1096d2aee31686c8811f086c10f808f1d0d29ae17a8e708cb7197c32d414b8676326a08bc0430296384c08b490180d21e8a442c88503b2070462f488597ee070c5fc41a784f6069a38ac55b00761c523bac57f0ee91d4601d855b0ea11cce00d8dde8e2b0d846be87508e0f365436247018d3638622bbc11104e9134e0708004899f16042ed43c188fe113c509420d8d0212820d1c1c1041a09ec7288dd903450d7e399875085bb14040ab421786021b120d2cd4d067d065e38a8102800f0fd400341879bae0d7a069c0831bb237da03fc8c10466240203ec70100fd00de38387ae806b062c1b04005800a2f9a003c08d0135001616a82e5040600dc0028af7162a134c26080410812039c02081f7110a2692002cb15160200dc0148005000e00d402c807d0be22c8c0698207042e2d6c0e08577034a2b7c39f8393077e2e1c0c3804d169101f602c80290be201f45c3804d1692073471a818680fb0e4c3b64035806a17c45d140358b06368c1c583bb00fa037c01a407d8eda17c45c340358be22c8a003c0050be617c45da4005960200dc01480070aaa073401a87390e060b740cb81cd0aaa00d439c87030e6a1c2c0fb802907820e2c03f800500a6026c1f9807c878307342aa80350e721c0c39a870b03ee392c71d800501360fcc4428b1f17360ef471242dd800e00dc1e081cd0aaa00d439c870300522eb40cbc05900fd01f658f8e251735001e03e8b4f03ee00dc16a82e50406134c09e84c1099e04fc00380490ac2102458382dd032e1b3c23c8a6b03822d5c5968b6507ea114c55d4a6b94d616dc53842dd83ee2d4c5b481c105b92c1e0fb81d5160d01f60fb82d505ca080c269813d098204fc03e81d5169e001c2048b079dbe29aa03ecb010af207dc16a82e5040604f409f87c3036601f400385611cae167c6d682bb07162c645b4876d87ea1db203ec7c300fa0b541728203168637546e98b39169a03a47168b47090226a2580c5e717dd2bee27a8ec69173015c6fb42dd87ea29aa069c13f0276034a01bc03705aa0b94101813d027e0b740fa81f711722c0256fc13f0276034c1038e2e917306640bc8533004d0b7616a82e504062d1401b8adf0982134c20482dd1172037c44248c386360cfa45cc13d027e230c4628026910b22141f983ef160d221658483f516fd0b76172813d05ba04fc09d821911722c34013888515f6230a586c13b118a221c57dc0c116360fd457d4adf85aa0b941018b45027a04fc1a78007004e2c3444d8b1707a22b7656e81b7039a2b7a56ecb4103822b7258bcb17039e070c5a04b17969206dc5ad4b0d85aa0b94101813f027a0d3c0138535168a134c2608371080e2c5c586853d0a6a073c0db85a116b52c5e09f813d000e2d0406f813f027a0d3c013800705ba3b5c58b820d11712c3609f813d069e226c01347558bb6037c10c403785aa0b941018b45027a04fc5868b5f006e009c0bc8b4b03e606dc44d403785aa0b941018b4516be2c3409f813b069e0d445c58ba7006e15dc0328edd169607cc2ad81b70ea21cc42ef8755034a38045934b45827a04fc0bd802717ce1304269834f08122d1426084d3069e10240fa88c5162a0d3c76fc3f517292d16299834f1dbe07dc46283f503322d1276fc199160122e609e813f117222dc0134edd8a660662365c4e1061e1b2a250c47d094237fa0cbc265032d3b6e04b81469cbb107c04b81471cba0fe276cc6bf0b52135276bc17d02f6086276ac10d0c6611da769c4f30d6e04d43764ed1869e0d4c2004ecf8c4a18dc2a44ecd87be0f642be83889d9736142874ec99b3a) (q (ReplayFast.packedGroup 6 0x35c43d64c2f8e362d14049830b04060b8458d4c119b3a14422c5c58b0a91303e607839118213096668839319a930766768c1d184a30ba52cca5908f13e5626584bd08e93a4e74987b0842713cc75541a18342084a7c9c1791f25343618e8b5295730c0455c47d9801e08f40838f2889c70c34271444388861f62220c23f08812d9609d8b6499f30bcc0a34ced99da33e41c98d0c9f2705f40ff4c2587223092676c39f075633b266dce390809011e023840681ef0c340828db101ed304e60981d503ae30ba609cc1303b2336a7c8c55d0ac209ba77dc55f06e53b3e4f8848f13e5286650c848f1441097e185825e98170c3c76786ce960313cc5804c099df6302c0e181d71811302e77d8c0b037e3052679c4e708011ee634287b894b33604139437186e200442a44a578c2e02ca52ac0a5004d1f6611e87d882a713d467981528883189c22044658c4e379a230c46508c1291638d8b4685570aac52b8a5905522952178c2f305e20bd45224d9d9b3a05527c7c4f519e60552130cf8f092e1274509425b84c2096a62cc6bb047631627c7ca1f091e285a779c2e105a609d2038c06f00e23bca6b0c5390a5a18f2531ca6b05ea358252fc4f5063629762888d9d02ad295e15982a714bd12ee0d281568557295c53182ab14b903de0a68027097603da7c6c9ad092e26a2763c4f506363b1a5a4cb49143e1254501401d89de121a00ac01500393e2e2a2853b0cdd1fee3f98d4b03c20cc43fd4e0b9e9a382c5af4f5f89c23d7a7c4c2cf0dbd3e1e38d8b4501260802144c2eb05120862700ce0113c93e162b2863e9f073b8c0984f8182fe008c00c812d053918a631486c8850f08e419082869eab13842384ba386222e8a0cfc2f9033d396e1828f64965b0cc47aa46459cb6191459681951e693dfe1848f6484b308e412c4f7d861236da7bdc04903f93de617a86c484ab1d2412a45ff8b0e17fa0efc1df05ee0b327b2c32b1ec93dde18986cc9eeb0c4c1754f7384a21c9a7a8cf511aa1096617c82591e99010e021810e8f8f1f1c364425581f2095212bc23904ad399e18e8e669ee31ffc36b4f6f85de2d3222ec35908b93db63158d669ed71c6c7a64f699e9a35c475447ff86021fdc3ff8f6784a22e6a7b2c2bd06850966080825884971f9438c82f91aa2092c7024b4d863a1fe6157833e8eb71d7c3f98e8c833f19340cf474d89ca183a0cfc323054a08e409b8501163e2d343ad87f9016a07743a6819f0431183e31486c68c0b1814307852a9ec715f42a44dc18c0637027b0c2d1052d3d7e31586c684a30c041284f5d81f603fc3794f5b835608627acc24105d53d5e0f08d6903fe01140cdc56103353d566a587f31cb20b843fd4dc18302095a317cf2d0996370230fc62f0c3e2e9a7a9cd5119323d461298e049e9f18bc3584f4d85f204046a84f4b8ec23d2618b833e9adf1c6c6b747fb86521fea5afc32116bd35be6b78b449cef0cfc3018f129ccb39dc7324e998e3635423a5c04d1b95094638d87e71aa209447024287824a13ec1438e9902a909663a582588f8f080c0ff80450f8d186e1aa834f08e1185e022804304d9148630d85210c2d3d1e18e8e8e974f17545d34f458256052a7a1c00d02213d0618786ce9e7f37147944f3d861e004c7678f3b84e201241374f3982923c6a674c66d19d13cde280832902a90b7619482dc9e6b137c20484cb08f1010602084049e673ca401f826c9e630e2c5a14edb9db627d2797c4c302b93cb61b38d9883f304ac0fc4193832609ca733ce670dad3cae0be817b043539f675b83290a0239f2794c26d1e2e0662793cd730331382635f8e089e1f0cb47874f25825604a40134f239e3e01d410c42818646140458f828102a9326e35e8c9a9e43010c02282729e3f087c10c858503653c761878eae815f139c18680ae922f245c48c80269e373c5c720826c9e331f943624e598a020ca46a587f31cb13ace19a8eb29e2f09b42b282709e2b0ccc14a4b6584762d92738c2ff1ce13c4e6a78e049e230c0c77f4f0f86060d0a786c4df08013c2e26684bf08e53c266af833e9e0f1944245c43d09f6122a12fc2e104be07fa739ce7306853c1635c830b17ee07fc26082650d9d0dd61ba8e3d008e07f2781c32d06853c0629d85410bb13bfe19783429dfb004c01281108c6f0c2c31b86c89df707540ec81c119793be61808d509cbb0ca42808e5d1d6d3bde61981cf180d308e1c88c229deb30340e18c329de708ec1494ee981263ba2728c3011ca1074e5bd8be103a62d42778cb7b17c2076c57c4eef8b3e1f6c2bd86dc9ddb111426a4eeb89f60ca458c81251cb9097612e82ea992732fc60681d119253ba637d8b449dcf08ec33082949d2b01a409841af9d2a06bc36e4ee580d606ca6adc3391ab53b8e3308e469dc311346694edf89f22d3a5dac3371aa5138e2718bb49dbb0fcc3624e87847638ec6aa86bd1d0d3a7626f8e9c9db7279415389929d630bd46b24ea18c5a2ce2744c11b02a93a1e11d8d5506621afc32e4e7f8b0219ca6adc5d70baa356a73cc4fd1cf1399e5cd87fe9cbb351c0aa4e59963e39640aa4e578976132c2044db182fe36c271ac31d1c691fee75b87fb05b939463628d711689393625c8ea09c971afc0f282ea9c770c2c0c7863104dd38d63f287f104ff09fc5cd4ba381622e8a719c18f0c62) (ReplayFast.packedGroup 6 0x7d40e6835e80d30c2c6a98e4b0bb500f6034803c816302c406e8c2883170e2c00381858af6168208bc117030a343c1cc8d1a830b0e741d78d0a822f30c461683951851010e0218d0b19e20e8468740f1849a093c63f40dd99e20ea468740b1816230c41c98cfc81630e3c1ce8c208087010c67e838d1a35010e1bb83950085026e0fb809a80c300ac0e08082808733dc1c78d0a800f1a4c34d854b0b3615842af80350086001c0308753077e39ec06e8fa101620e3c01d8cd70ab2345a058ccd31a0a093c0fa818480c3001c01a855f0162018406ecd01071e344a030c0b1000e018402180350abe15842a5869b0d2615ec33a8fa101ba0e3c01d8cd71a2e15640c5844d0e7216dc1b240dd99e2334c682824f03ea061439885df056e0ad4116827916823b9466040b18af601842cd8e26800f018405880070d32343a003c6990ac2157c01a806119fa03c439a870b1a5632bc1c6803b03ea346c07180dd188e001c63140f18d321a4c34d85610abe010c67e80f1195a3374694803b0ab103c665781f50ea101862af869900c233f434c806118621a6434d859b006a018466f80430ac21a4c01883930cea32bc69786ef04f23b82030c043006a157c2b0859b0a961a6c349867501e2018408b8c39180e305c0c5c03b089a093c2908558822f1a4c34d854b0b3615842af8035008603c46108061873a0ea46508d0519a619d4017824f03121bbc398873704f2177c3e586150a4a33c41c38d891982018464140f181e230d41d48d0081e319d4078839d0752334c6788d0519420e1c0178c830dde09e413d8d89198103c62dc85b7180e30e4610844d0ea200ec6be4043806a157c2b0859b0d361a6402181d11f4a0ea40dc40438d32010c64980f0808703c42af85610086072c65040438086045c2dc85b701e200d43498699071e152c1c28d350316345a08bc0350abe34041c783851a2503c665a8034808708d40218a6d13f102c62cd8c9e808700d4536855f0ac21a6c349869915763d7c314874d0d8e136c11a8231155e2ad455b8ab309360d6467d8ccf049e327201aca6d0ac2166c349803500862b3c545822115763d7c31486c90e9a29245628acd15622b2c0808183012e16ec63281171879010e01a855f0b361a4c34c8235152e3d7c314874d152229a454785bb0fa900d6536855f0ac2166c2a5869b0d2615ec34c86d5008602c40788a79006a0a9c56140f181621a642bd86930d36166c2b0855f14da1b5402180f115060a846698ce3193216dc2dc871481e31a642bd86930d36166c2b0855f14da1b5411a804281631a642bd86930d36166c2b0855f14da1b540218661016208d454c40b18d261a6c2cd85610abe1a642bd8a6d0daa010c0588235152502c634c857b0d261a6c2cd85610abe29b436a80430c8e02c411a8a78816302c41168233046a29dc53483111ead02c618e84f91d5608d43ff8a3880872b1402186610a5e152c0588ad11ae6172465b824f1a7102c656888ff11fa334c6738ce3193218242db85af16861da437385c50bb23392021ca8b158a2b1c1518cdf19ce338c64c8e730b6e16e41298acd15962ac463384bd09be11c420480f10162010a36ac9ed048a152c32380351f522774330823b13fe281471d826f063a13e44d1830d0daa16e44aa87f70fce085a7d4c2a7131500d66698ce3193216dc2dc803b00693e8e2478b08992715846494ee19a1e0e1c6c48c8904f6331a739cee119cd32d634d859b0abe1a6466f857b196a334a69ac55f0ac232bc6508fa107520e146034cb5871e0ea460b8e2719ad29be26b847094db1a4c34d856114da29bc7398f9f046226ba649c1cb195d07460e88c208373324c60381b9182d324e6498c211be20e3c61444bd899612f423847d58faa34d2537ca6d0abe158434d8cb514de3ea461a80e701c210121b2c77106c929be34c8cb50b3615842af8fa30b723eb453789a3135612544d44fab89be11c20c5c03b089a093c0c541d1994207446694cb58ac21a6c65a85b90b6e39cc4d2418b83160d9265aca6d0ac21a6c67181cb19693ea665a81d119c53e8e53685610d361a647d14fa599be32bc0e88c309f4732bc6f5c1cb19bd29b62af85610d361a4c34c8fa51bd629b27a1c0171e8537ae7d58a6f886a3e8a536c6990d261a6c2cd85610abe3e947d5854b0cea37ac33a833d1f5216e45378a6d1ce70c147394a6d94d212545364a6f94de3eb605582009bd70fac67e8d2f1f5a33f43098cdf195e0cf401d8deb03113eb66578d2f19be00ec2ac8d7d9afa0d927d5c98d0b6e0cf433a8fa99a6a338c65a8d01049e00ec6f585588fab34ac2268d008a431f542904fa79b0a14327d2c6931f3e265a7d1c4d91bf6147a7d0cca7071e32827cfc3090d913e7617a8b1516021ecc3de87e70dfa19ee758867b067d3e6e18486cc9f330ce436e4f978afa0e02795c3291d191fe617787f89e1313bc24b850e9d5b3aa43098eac9dcf0be46a84ed585763b9a55cc2f3157118a6189862882a30c840a84b6983d22da273cc3271cf10b9617282d504052c1e1948b06811f3cac0474e9f85ea3a7a66ac2f319a9330e0e781b719853a4e19388889c9f13cc749850e8fc318cc30d8ed50fc2393c23b4de1940a12545114d9d893e37826b8c2fd028d2ae617e8ab899ab3c240a34a6589e613d42778a6499a3)))) (q (q (ReplayFast.packedGroup 6 0x2bbc02c80310e7106562b080670d7e1af435d817907de2a3c4558aa3094e152454f8a9d0af61d4201ec03d00c701b45e3403d966e0ec41f783f1007a01246f985610d7e1af40bc8b0f081a2f8c2bc8549004a029c088403d87e20fbc0338195034e2a441ad835d007a09ac5b98bd917ca1ee4577403d84d6019c01e80e1160a2c4c585806315fd069e1f783f100da0ddc1e383da80c71a1403181a7081a105458187c3162110562078afc878f0384587419584c6065458780a702250ec6036817313190e8e07383dc841b0764577400188fa00041064383852a07146e3406d80da2f8413bc5f117d108460248e3683372dcc0ed8aee81b32f8433b8bf280db036410883d3086601b42cc8bd702f21af435f85610a92008439984bf0026066c3f086bb0bb20e0c1d183b10b9209da1d8c6b9171e2f8c22689150b6e24ba1d1cbf50d262fca1c1c6bb0c8e11f41c185c9128101b610883d30ac20e8c2cf857b00da03643ed85e7070501b626684bf08e22f945c68bcb00da34da1d1c6bd0d7209ac785863c8707019c5c78bcd17c62fb401885531c2a1ddc6c58df516962fac1358b3484ef1ae435d8921128a24c42db8b8d1796113c2268b3304d62f92108c0d904ee158472f80670d7e0b9c35e82df02f20e0c45385490afe086c1088b6687070e0c2bf839783822d9a1c1c56100ce1afc35e81791076152213bc5611cbe2fc2108c20f14ed03660738af880df0b9c16b806e80db113433c847d15a5019e1c5806700da3604108406d80ce01b41c580d91c721cc20b9c4d1097e100206cc06700da1cc40b980d9009215840cc806700da0b9c16b846904ee0dfe1ff820284ef09dc5738b9f075e2e820b9c0d9071605cc2d1427784ee2ba41ca8aea84ef0e641ce8bb2842301b4398417381b2019c03684bf099a05cc3a58c8d0e1505ce16b84bf05c6133431984750d4a09c2071c2e705ae080a06cc0d900ce01b42908aed174a0e741cc873501a62ee206cc06d00ce03640718ae707360e4457580d315c9038e036806701b20eac1cf83b316fa034c5d040d99ba22ba41cf8b9e80df038c101406780de019c03680e700361afc35e817902e60e5c06c8b9f163a2e942b085490af210445d440d980de039c035806701b105ce1c587791b020b9c16b8e8281b30b7c17382190d76177406c8b21081a2ca206cc6bb0bba10542078bba81a7034c3bc406f8716388a036c38b00da1d0c0b9406d80da1cec0378b890e761d4a037c06d07160ec41d9821100de076413b406f8cea03643bc855f06fe19fc33b873700de2ef40698bce86ff131c1a88179097e1afc26882e90ace17fc3bc8bd101a62f0206cc6750d7a1aec1bf80d917250dfe33a867f0cee2dac0378b9084ef0d4435f84d105d2131c25f81791732159c3a5855f1c7215c42ff82450b06111c1bf85eb17762f345f6846717d617e430c87d10bbe1d041c18b3c842301b41a8838b0d7e134417484c7097e05e42a5858f0a9a16342b885ff16c22e6416f82e30e9638e436a82650c66119c14a8b6f17a209f4543417380da2b942af858315e20e2c39d8aed0bd22ba403cc7790ace0b9c16b820480db0d4435f82e709a21af417484c705be12fc35d82e302f20d1c3388551075601e42b885ff0a9215ac2c1827700a201dc039806d15b60a741118ad715c22bd45788283042205cc55e8abf0352173c3298e1c84ef19c41d5817900f215c41c583a70746388c57086bd0d7e0d442a48583098e12fc26882e90bfe2bd45748aeb05be0b8c1c18adb053a0a0c5788ae105ce0b7c10d81c30ec901e633883a707560e2c2b2852d0aa20d1c16f82e304ee38a4028807700f201b456d8ae115d62bbc5798ad70ade1f5457885a7042214ac57a83c70526162a295c1730bf20a0c2958745035119c639d867115da0e2c3a1c06d1c451cee0bc85610e7519c61d483a507160b9c16f8bb9179219c41e38bdf07062cec3a18d8916ba0a0c3ea8bdb043607043b2c20f14e91d0e1e382df05c637c414e467187160e0c5b882df05c62cec6f88b5d0526071470f458b8d7a1aec2c386728ae31afc35e83510b1515666fc8558878f1af435d869d01b10dfe2f58b6280df1af435c806e81b3161c33440d385ce0b5c3b5406f84ca3e1202bcb2901b22c42022cb5d00ae2f6c6fb87430e06018458580450ef615c40bc834f0ace0f1c3b28bc9174a10541bf8b251676034c037802b005a2c2c3388b308fab1afc17382df0d76160c71282190bc11dae1e3820281a72d7402b80d317b51d4e2af858317b6179c5ec47518c962fd239dc6bf0d7a0d447b147398ed6383239bc6b90cea19dc2cd8b7708ce358239acbc9073e2baa398cbb10e2b2e641c98af88e171c2c5758ba107262e12385c70b15ca0e745be470b871e0ea4573467d8cfa1a245bc43978e160e5c1d18b7c8e172e7c1c88b82840b081410146ef81ce2f1a36ac54d0a9e2f922e2cb6d00ca2d522cdc67f0cfa2dba2afc6bf0d7a05e41a785670a9115662f58be28a4b177c3fa8b63082a2d62290cba517120e4c57644f986121b3a1dfc2bf1e050e8621685b70e0d0e1e26f873b08f10e1618e8f9c86cb172c5a9435f85fe16e438342b78d76356a13dc4f514b906161828d6e806b168c01a8184849b0c3c26d8eae828b1c6c3f38789028a38120e8c2a91e9106e619786de81bb) (q (ReplayFast.packedGroup 6 0x15428983a5073233c202ac3a900a902161a7871b01c60d3c06a808519ed01e603c8852841b33445a342058f66144a03cc07900c60e2c21c80e5083a08143d98d40840b0d3c38d87e71df2381407c86031e6a211a0e2c17502ee0b3203cc06310a6126c7b481c500f1071e18183be838b107428987b30fce1c6c5a28093104a383c01c881680f3207420e806310a6126c28987b10fe6352c6df8e790a8214ec2ed880d1b8621a2037c75d042d018e03c885300af015c031806d8a3a145428c8bc3178e3572031c057107610dc68d806d00de018c423406d90760714251806c838b214c03cc0571a8201e4420883b069e1ecc38d8b45012610cc202407980de01e43d980858e361f9c5a283f5042d01e602b8d4080df01e40e2805700c220ec1a781c7010a1ecc6a0806e838f0834102805700c2071c493420d840a015c030883b06aa08341088e050fde1bec3c48ef901f23cb46a08926842308141068603108e137c30d420d907608140e284a7108d081603c883b0866015c09a86b5040a13c428887b10f661c6c3f38ef9168a381410b844b0f220fb442041c7838e2452102c07900ae0184037883a80f3015c03c4085894e02120e3c30107422d5c2db84b50eb907161a7853b0a6634042f8859f19fd018603c851b00c101e61a78cf680df0c04012801b002600842198e9b122d015e41d8057038a01bc03c84a910a501e603c8847038a01bc251885280f31b042998545088e18f442c834f0c163412037c41f038e107410840579076071403c841d00de081402b820d0f6608461a7871b01c5083624681c8840b071420e84a3032a245202bc92700ae2462037c079107601bc0e3c7b3038e07142468853039313c428741c7883a065442041c5883a066c0ca81c500f221020e2c41d06a20d3c1ec8cf101b6103c63041a7863a0cfa0cdc42710a5065626c8ed082e7108442040e3968a024c202884081bb216424b884c81ab0c0438d87e71dba2d12069c41f1081021638d87e717163be203cc3f107de3942037c71b0fce3be42298e0480db0d3c1aa84d700da11cc30180f901a101b61a7835514dd019e35d85031ab9018e226844f01a101861a78b951732145c6ae405786a60d3c786405586a20d3c1d7839d19d501162658f0c807b155406e403780aa00da01cc2ff0b721b12016c03b06c500060318bc70072159c3bc82e705ae081401c803d0e9609945bd80390792000406a80d2800300e403c83bb00ae011401680d300721d2c01e826b0abe1de403382e705ae018412284470c6626540ed81c715b22b9c57080010b122bd2022c0390ef201bc01680390e9600f413282450abe159c1a780670d7e134417484c7097e05e4022806d0e7615c42ff8aed16ba1cf45ef406d95ce2e941e4806c808b00e43bc82e705ae018401680d300721d2c01e826b0abe0914033844700f20f245988aed00022f7c2c0858916ba0714022402d81a600e43a5803d04ca157c033805715c600b45b8873b0af615fc1e4806d16f2171471c84470941015e01c806f0ef100b601c874b007a09942b3806702f22b8c0168b6d0ae20eec5aa8e39039218cc54a402d807a09ac01c874b04ca2cbc571802d01a6159c1a780670d7e1af402c805716f238543be8705081602145aa819b1bb6178c5ba4057807a00e43a5826500ae157a06ac68917c1034e0698bd6807b00e43bc80d3007a159c10884bf099a11d471e83ff01c500f601c877905ce0b5c01e806186fe38f201ec0d30072157c3a5824500ce111c03c83cb07920eec01e8ae316e22dbc5bb8b6d0d06153c02c80d516f2015e2c085eb16e900f601c855f02e616242c0807907920f2c0338ef1007a0114576403d807201e41e583c91de2157c0b985890b020eec069856b00ce065402b85590b2e00f45e740578f8a177c02b8b5911722ea202bc2e705be086c03387c500b21f243818525034e2d8c0308056834f1aec23641958bd62bc20b9c03900f20eec1e483cb0e96034c356819502e63bc44ca419597ba2f245d28bdf0d0e11f450f407980f200e2069c063178e034c01c41738b3619f45e840d58bf237fc6f1861880c717cc2fa85ed17c600e42af857917b100e6031803880db2db416f82e30af615fc5d5838316b1018e13b873b17c100f6341868916ed00e65d8806300721afc35e8179007a01b42b085790a92004c6f982e705ae080c2078b2b0f860e5c06a8af880db2f8401e803905ce0b5c35d817300da024c1018195007e3c9a0cac5ef041905ce35f82e705be1aec2ec85dd0b0a0862036c0390f8601b40b981d901aa2b820b9c1c3007101b60e18b02807b10345f84039973201b40b9834900ce1afc35e86b90d7605e401e803917d2154c0ca856100c60fbc5478aa1115622a455183610a921da42b585990af215ec54f85e50b5e2fb432486e6832b2fa401e80f900da05cc25f86b9099a06542b28479034e17bc5de8453154a16dc54d41a797722f741f78453153506565f48553007a00e403681730692019c35f86bd0d721aec0bc819517720fbc55088ab11522a8c1b085af0a921da42f2856b0bbe2f6c3738ddb0b022d745ef86551c0d06565f485ef00c500f60318b3704d6133425f803d08e201b40b98195034e17bc5f041a7832a17d45ec4195888e09ac0ca835b034e155c5f2435b80ce0f544c541a780ce) (ReplayFast.packedGroup 6 0xf5a1aac5bb0ad900961aa85410a7600942ed8dc2804b0d54012801b019a3e0c0a5447d85ea2d5a1aac35508eb204411a883480cb2184032847505ea0bec471447589e211d41d0884088eb0d4c1a7846d8152139c20443f9906a297c4064355865e0d541f8c30304990d56197816709e20d541a1830506120fc4213887306be22021f8c32f06aa0d0c184803a86ab009400d812d07e2059c009810f08da06e425c8355101a21344168847104a382c4034355869e0d541fc847288db191c406884d105a2d7c09287290f3a2bdc4238f7d10c201541f7446986421166092848a88a70c441e5444f90ea015446f407986a20d3c03c8c2b07220e7c60d444d8d32391a03cc351069e33ac03c8d0688970cf40b6442983e6205a1e3c38b078d10566dc833e881b29143d9440b82c620321fcc02500260d3c1aa82bf0d461a7408783f887ff0c0c15f8efe87f311e425c81b887eb0cbc7c586dc87e30cd415e86611ec23d921f7c167100d0fb615c8f108797029c6b443c99e9a1e5c22c43c78962038a108c211184a30521e0c2af0c1a0bd43618d770fe20b2c5cd43bb88420fe21d9c0a909c50ec62708eba875f353c46143a989ce02a40a641bd863a06f21bfc31502990d1615c8da085c70664139425389ca3c72108cc0f073e0eac6664205869e0d5431c84e108f106f6177875b169906261a9834f015635ea06ccd5f1aa100b601680d90312201a0ddc87b1102004c1a78021016621cc3d685bf0fde3404624878907e2144a0c4c4e1007505c6195829282c3015448f8013069e008405988d1012e2d1c6218c490e360fbc10240d9891a00b4032816101b205c427284db00260d3c01080b30312114c62188071082025c40b418990fa249c4878915118e10a45a38d850a25036601684e5004a004c0888351069e00846398c6d02e202cc61d80d910f2243404b88c082c300b403284e509b600940098111091a201c0b0818902e231e41a78c6d002600840598c3b07e2246446282fd1aa21c6c3d981c883130094009811100ca201c0b083d318f617c463e4161805a139426d848d1082214c0b0841d0a261ecc38d8b47102e05c618986c882c300b426d885309ca21041a7841f19ee114c423410b864e393a06cc393071a30040738c78805b00b46ae82d50d9e04e4032c80700770154430402d84220d3c5cc800105ae1ae435d82e30a7600940098545005a111c2298253166e044408a826f007619a42568bf500ca182c4a2864b1279019635d85450a7619a45fa83511762009400d8937090a2cfc0b0812c807700045a8835117620d3c5cc853b003619d415d86a517c206cc0de855a805b08441d4802d12561aec498853b0a8a24943348750805b0ea41a78b9900022d4401d855706a22ec416b86bb05c614ec012801b0a8a0d5423c8065048a09bc0858171071600b433487690ede1dcc5fa8dc90f961bd42fc87af0312186459f80d902620a2c1ea8b6703762be20b8c6b906fe0d445d8834f0036004c045871480cb019435d88f111de14ec2a286690ea223b2032c00116a205c41a78b990aae0d445d886bb0a8214ec1a28025003615141278b7b075e0e2c01686690ed21dc45fa85df1b9215cc2fc87af0f4e2cfc098828b04f22d9c03281a9040e17442f08bf0875f1ae41d789130c1a24421d4c3a9094e20ec1d7c35117620d3c5cc838d0dde1c521d4c00116a20b5c171853b0036094c473826f05761a945f088ad036606f60de8b6684a700045a88025002609141298115166d08461a78b9906aa11c41088bd687371ecc3f38ea886b713d4277889284d70cd476a424d857e0d0a042cdaf0a15015e071801b06a60d3c1aa80570d72136c1ad839b04d609341d1806709aa13b4042816910763b340708d9110d2203442686b7100e211c412843d026e3d343918adf1081021600d805709b602141d1c4c9072e147a1cdc3a907350d6e26d86b906a60d541ad40858d7202121c1c4db00ff140c28f405780fe1aec00d83a300fe140c071851f070605ac03f85030a3e136426b839b0a7614cc1a88025069e0f642cf8eb31d2a015c48482351165015e03f83a71dfa038c02b8351069e16dc2108d091a3233d463b83c11909015e02b887a874f04e426e806682332f9c6ae407f874e038c03f85410a7617641d7891f128a108408c43af80ae05ac0b48877046a21ba1d4c5330a76167a1d3c0e3032a01fe00d807f07470e5c042407f80020b9c16b816b086e07fc03f439b869e0d441c783a307ad0e5e0728004871f038c41d438389b613741bfc91300aa21e21adc13b06b50dde2db85b911890d8e0e781b719890d8643b805512110d761968dce81c7038c1a7835100850d6e28284d481c7039c07142e98d36391a16fcced073a0ecc1d48cee84ef0e3c1cd8c1e84d718ac1a783551ea90846226884681c70d3c1a880b081ab0e9c613408586a60d54042406389ea0c846084061807221ca02ac06300aa01841a8835306aa035403685150a320e345d68bb109a90356030835101c603545e9838f1759038e030835117ae0e3c5d840d586a20d4c1a783550086021628d851709a901861a8834f00c21074021834f0a2a14645cc8b951ab901e61d58c2280ab018c1c5801b0026022c03c806300aa30b41a88085071a30a2042c34f1841015603c806306a20d3c42980850f66))) (q (ReplayFast.packedGroup 6 0x494152865106421efa249c4931e0d06960d281548917135c1b38d910946132c23944758d6a1bb220dc379083511b60f485ac889f3a3439080248373140c0dc40d985e6036401244298e361f9c77c8d591ac90f2608083c888171c0434d8c5e86ab14dc15d823b0a7214b41aa44018ef210121fcc7791e690fd63308b1687df01cc6d243cb82ae065e77c8197168909f666f8d3104fa331a1b8c43d09de1222009c01306e10f1e0098c0a8763004c6d840f7802603da082c01302090e9e0098f24872f004c5d343918026187a067c013019d0ade00982b6871f004c62e43778026384a1b2c0131d0d0d860098666811f004c047435b8026196a1aac0130cb90276009809c86a3004c3dd434f8026376a01bc0130a91009e0098026806300c41c98036868b10f4756432b85423d2209fc57f1dc901c6009833103c208ec6aa8109027e0b9430b802700e23d6a026c04d0ef2383c6e542918026027c52a428d931226541578984840b263c3f4899283a33b3c4fa41878062061c041419b9cf2351c6df418985e60742071c64b1d5501b658a8db90049004e009847480c3033419b8d9a80ab0cdc731403b8a061b6a012c2f3034d006e19a86e08027059c0cd816b10a6058c01280e30a221ec43f980130076006c02a848b112a2d3c583844e8037066c0b5885302c6009407185110f62363c3f9801300360624030889911222d3c4448de5016a0812030c19b02d6214c0b1802501c614443d88d4b00da36fc030406d833605ac429802500262c1c43440618fe623842e4806c8077066c0b5885302c6009407185110f621fcc009888310da2d3c5838874804b006c01284ed1b6900960cd816b10a614443d88d4b065e00940098305003601841a28343051a102c01d8dbf1039066e0b5819a840b172420c419d86560e420cac32706c9034e1978d7e80770cb42d24021814e07f2009c81707de034c010803b032a1ecc38d853306a2004c1a782fd1ae2354407c8205033a0a44219883b01ce07cc6038ca7072632820cac021083a05ac6a0885281a7059c40380d3032a05ac4298025078e20ea0cac02101a6006c219819500aa23441848d8d097236d20cac16b10a60d5442040d382d6214c01080d3086613c40b5885302ce008420e81950a1a1ecc38d880710760d841bb83c709ca3c744124195891a0e3a069c16302d6214c010841d01a61c6c3d9835a81a705ac429816700421074069819509e614443d887f31d450e4615c8e3086ef3d34423435b86b614421b0c81706be21821a9c7cf0396073c0db8cbc868b006c1fa4061865e1b72010c02100c2201c02a886109ca3b44010406180c20082069c88312422d1c469402181a6059c0098533033232a401080b3085231120cac89110da2d1c44340d382d6034c429417385ce12820b0c00103f9053664581c1180904660e78ce080db3adc74986d680cf0c0c1a2406583ea30fa02bc32316a500b6610802d1851006e02b8853084e006a030c353069e33ca02bc01b083a06540b9801b80da3c0402b801306a60d3c010801b074e01840b080b3086a1f8a030c4db00ce0b546c6401b803601b402b848d10a6019403088bf046a2272030c5130f661f9c030814d0e3608cc1a9834f10ee046417e84c9028d05361b0823311a1019602b801b1e0201b41a9834f08da08844298025029a347c07284ad09c60192030c05500c10a465a38840823321dc45f8b47120500b61c88c32803700b400d816702d6214c780802500da015c429848d05220f2c258402d9e0205ac42980250036059c03686bb00ae14cc2a284b909620ddc08c863d086600b21bbcf0102d6214c012805700da059c19784b90dbe191c24684e51f3e180c2788d7f0a1a0a7c3d987b50e361bdc34688cd10fe2d1c48d41618d76140c28c8353069e3574204814d17cd04662758119029b0ddc46885bb123d006e1d8806d02ce015c246801b09ae137c0b088528037006c0b58852803701b40a68f010d7635740b38057091a006c1a9834f072e3c34148414d9e02140c42984b902ce01b402b848d029a0a421e5c353069e10cc20042919d7605820a6cf010a06214c0128057095e0d4c1a784331e1901b603683110a8214ec1e585da80f3029c0a6406d9e02150429d806d10a60094148806d02da12d4780833907f201b442980250d7614ec2998351069e01e425f859f07b512fe06d830503c212fa03cc30503c20ce442980250d7614ec299859d099a01e406d84bf81c212fc10c44cd804a244468e8593114d12d62a0853b0bb50fe6780806d10a600942a0853b07f20a4619d85db03c203340a582191c8e0a447c543f98a8214ec2ed81e11e020ce425a86bb0036133418983f91afe037c1448f1e87f301b425a85410a76176c42984cd09a202d41fc44d19e021aec2a0853b0bb60ce418981e10a66006c00982191b9a03940fe44cd89a20d8411a84cc89a3078418280e5040513364378055116513260498d7a805b00b4691406789b6019a25fc53b0a66006c00980051b9a07f225ac01b072d01b60368056894300040ff41bb8652393a0b0c1610375122e4a280551105015e2a0853b00ae1762071c4f309ea226206ec00105ce0b5c0ff405780ae214c012848b01be039406e80e3069e318c67e8c470eda34aa245c05710a614ec2998351069e3c04012838f0b3e) (q (ReplayFast.packedGroup 6 0xc4c6b44173861605ca144c2af00450a1e3938d4b0fce1ec413bcf790be614420edc1db1c7d09be2478370844b0c8411240e389e6038a136c13b1769096e1ce827683a700040e9424f860a3c0a0bdc2db02f509260008b5084170cc4144420985f23d420fec30d1e7100460088f3c836f0aec1b2417d8002096a0bdc2e706ed05e67408daf1e5504b64c482331301043e0f08b7e804710542874019902600641828f92803304b4409817d02f23e4c1008d4505da0c4c18888311042024c40180190632335442e8135012605ec0bc86b5168a1c6439187f11c0a092412787570412082c06b8c4c80330064401817911ba23640878b4511aa1c8c01187f10d86236a0bfc6b91ee904b60b7881302f605f40bc8831060a04b41ae416f846a203a0a6c33905d504b606b81fc821f0bcc1cc40218622008206cc48f1f1d02ce18082a7067d008e01180190895008e41080b310060bcc00880230666043c77180d9025a191c432831d0ffe084a096c17b02fe0a5414f802510c903663b087630e361f9c3c48b451092024c2778b090a22123424a841d1dba20dc317883c8167200c42e88211ed2210a00cc85d0166200c0b28023003204b4179816f10aa20044248809063613ec0a680d91186298c0d282450ebe1d8408f81231a961c6c1e5414d90aa0a7c15484cd1051036617980d90fe20a1c6b240d985e61bf446188088167217406c8503100614f4008802302fe05e41378eb302ca053405986df0dc206dc34b826d02220a4c13a426d8a8614f40bd817d09ae1d5428f41b7853209ba059c339059e0cf4137814d0a063acc0db817d02f209b414f82b301ca07f405942b385e60044011817f02f2147c26b81111cee09d20a6c503029a3e24159414d8022008c0bc84a502220532159c26d0022008c0bf8179094a1a8c2bb414d8d3a1a5413940d981b209bc0a6829f053309b4149c30b102608bc407414d81b209bc29e817b0032008c2a3817f029a19cc15d826d059e0a4c0b2812c829b0364137829910060bcc424816506b2219419f875f0fe6053214cc17b05760a6206cc8030566036442a43a39ee6055206cc5470a7a19a40bd80d9053e0a661d2829881b3219418e80d9089e24e206cc865063a151c29e866905e605ec0bf81790746093406c86030c1a03e44748275059e05947c043a3863a113a1c6c6fd00490ace40182b3127e23ec4a181890ebe352c5af8165112d0ace18e82b3004a1d7c3f9838d1d1a39bc47a42b390aa0aa415988a4871b24cc58c88f886ff0bd415783af0d850d0675883079b063c2216bc4971f1d0936789833e844b049424941f78e322d1a0f7c49d0a1d06de18d83171115056634e8e46829b2c6441440f189d20dfa06dc4f505fe0e82059c0b3116e08cc46b40b3845208b445e4005800a0cb4407881b044a204a032c2ff0b7210bc383401f8ba603040ac4005800a019400f86b9050e007c29a8547000a1ae4032863f17e5019600280b300ca226a059c005003e02cc15e80650d661ae435d8179114222c445a88a505f608e41918ad516a207bc0fa87571e3102ce00282d70685007e00282d7049a001416b8343000a007c002806582f605e45b381b716a1007e15c88af114a151c35d853d0cd622d43268bf4800b00440be801902fe007c032830909a20bac00286cd01650196032814d02fa00640bf834101b501960a681f700ca233c1838871060622ec0bc80f1119609bc464838d0f66350a078c8cf060614d42a38675099218fc18188bb060e21c40bc80d119ce32e407c80f083ef05f400c817f01b7134c1754065829a036c070817903ee01920a6c14d02f605f40bf817905d62b7440740db97ce036c6b54171991e070c65540db860605ec008801902f2203c1a08353104205340b180e701b6022c1e283a3054605c441443a3874605e46548c4f081e32520a6c303101e20841a0817b02f20e8c0a681bf03aa300a1d2c17b0032008c0bf812d1e2a04c20b8c019004604b40b843a38306204a1ccc2a11f0e3d2a1c6c7e70e360bec1288f5282e305ec0bf817086b30c6c18e889684df008c0b4816502d60d6400c8821100620c440482f9063604b442484fb071a0fd4414826f024a06921c6c83110120c6c401885d104205ec0bf88650ffe3bac58f88290c8e0a74198819b10350dce26b84a50a3d0d6629e8535002200640118359094a12a408a83731b460e8c41b882102d21474401810101160e341cc8c6f074a31a21ccc393073231aa1c6cbfd17f60e345ff43a386b21294421435982d220840088023021e14147af88031086117426d80190746040429e816b1e9a20c438c871d0636352c3f9879506b2147c1c184ed10ca05540ab8849071211fc2408c6f08221b621acc4db0d72150c00f851718a610d421b860307d220f441b84d506b210ec22d445d8202136c29e801902d63d3441887190e3a0c6c6a5879508ba147c63a84ed02ae0e242078c7088bb314c21a84370c0620f422e88368a0b059440444dd8862147a137c821054220c2136c011004605fc0bc826f04da18cc08844d182721ae418a8d6a899b14f40bd854702fe0a4c14c83350cd1132645d860d119d0a1e42a88210c1a217212cc2a1050d02b6150825881430cc40f0813906220bac1208d69014202b401344bf8842106225ac277183105ce0b980708943) (ReplayFast.packedGroup 6 0x10ac49a849d124510ae24b848f12510ff61a3834d08ad0fee18a86cc87ef0c5c01143c7802621421c1c34d069604dc27a8d56818b0324062802686df057c40543078442217a167c3070d8508961a68349003a361c584401382d6004c41941b987ca00da0d1cc4b1df1004e0dc883902ca202c0d180130932212a0d1c225002610d427f81370cea164421281a3059e0e8c3bf41a3868e0d242c884250769004e42b8013107e136421a836f091a01fc0d1886686df0d341a481651016068c43383f51056212c1b1c4fb06c50cf63758488834706e441c842503450b562408b1e844b004c41f41a389fa0d241a583fc8027004c0a08224802706e441c842b089613fc225814f07d6004c09b834d06920d2c1fb851d178901be35b834d069613f41e3401380de20fc1b7885f0026068a167c34706922e745c08e11176d068e22d84ff089d004e18d8013059e13fc0d142cf8d960cf47af82c083470e0c06f80e705aa06e41a3800306920b3c5cb8cf119a630846308df107f6068c66042d585aa3a5a009c1b9068e0d2474b8b1705aa39ec0098cf086df13fc22e813703720d1c1a683490696217c1c1841d06de2e5c1fbc7910dda1e143c683f7082d1176227845b8d6e219a227c137069a0d2c3ac87910ffa1e141fb8eb710cd01be0dc806f0372113c2db86b5121604dc1a68349069613fc21286ed0f1a179c20b444f826e0d341a584ff1d3d01be1a3834b111a223c435842b00dd112e0b2880a837305940dc43c98c220f221ccc36703ee0e6221bc0f903f7024c31741f78c062d6a0dcc80b037207ec0fb8437070507de433816b037207dc41f8f77106608cc40a41f78372140435b8137069a0d2c1128ea50f2207dc40a43f7868e0d2c2f385ed07ed0ff67a385c90f1d0fee09b834d069612dc3978154875f0bd446141b989fe217c0dc86b5026e0ebc22783fd0636055422583fb10ad0ebe42f8867075e0ff2227c3a30e4d0ebe18d8137075d112e1fa882b024a212a20ac4d909b90ff60b5883287f70bd435a8137069a0d2c3c8875f0fca230c1e5c6871d610f1e7358e8e878b16dc10b41b98372212a037c5b700dd0ebe35a834d06961d6474f87fd0bce1b5a0dcc1b910be1ad427d8137069a0d2c25b87590e5e1ff45af882b07ea3a8c43341b98372215a1d5c34d06920d8e09284890f421cbc5af41b98372217a112c169100906e609b84fb0d6a0d341a4834b0dda1d643b0879b0fde121c323864b10ce06e441982f5063619ea0fdc48d0952128c4258857108a089441584fb026e0d341a48363090e07ec3cd43638c8e192c58b886683f70d2c1a6847510be136c3c9834708aa180c3088f41104505263938dbe822b05247bd811482e30d8c0b8417d83f605f2067c0cf02b90e9e11d8e4104e90e4e1d38cff072634421d3c3ab073e33c21d2c0d704050e8e1a5834d0dd90e7618087068733137c0688e0501f21fbc77487c0872f0aa415289ca8723275415089f683b7153c0ed42cf86de004e26d85030d76363436382cf1bd218d431184631c8a16042d4801286df136c1c8860f06dd0e4626d8d8d0d8e0b3c18785630c8639121bbc31d05ea0e1419f86810d0e35b4109429b801e0a6a141ccc70506322214ac0cd043900160028294814300140504355800a0d52038c00500e10a46002829086e300141e340f7800a03da082c00502090d9600283a686c300141cb435d800a0e42067c005019d06de00281b686b700141b04351800a0d6a04ec005013905be0028350806f001401b4027800a009a00cc9db133e089c4da400582de0064002416f82de20c200cc1ed00310d663c48d4286833a1475443338616316215acd6d1e550ace19b817e80931de40248476853315e46f6418b800e3d3a0b9c6ab03161ac2076c3fd07f6117c26a400f801e0034098403f807e36ea050c13d013a0b92005c3311dae078410c81ab01ba02846cd81730532170414a82b305ca0bac182800b02ca03b44cc8949132e26244c28993023f0c742798f7081db002c0b283311dae078410c81ab0532037415982e505d602840b982950296265c1828989129226144c984f105da0e847b48d430f661f9c7c38eb10e9603b44c6898f0c063cd2005c3311dae078410c81ab0532037415982e505d60c144c4811f06623b5c14a8965132e0cc476b81e1043206ac14c80dd05660b9417582ed014205cc00582b50666046c14b866113290cce18d833306b20fd41a08a8086b30c6c53f834189fe0e8c0d2433389ea0a1c69e42b5863628f41fa866109fe28ec14b82871d11002e1988ed703c208640d580dd014225241988ed703c208646cd817303560a642e08999063609e472e8eb71cb21ff43ff87190ebe1cb444f88a3168a3be401282dd011a03ac01982b500b6002a08fc33312ca0cc476b81e1043206ac14c80dd05660b94175830505da02840b98295132e0dfc44f88a3146e13fc1ac8a7f050e34f46a1842714be29f402d87b30682047c38d860b032d0d6618d867506b21fc437e828d067d0d665ab8a7b086a08043a5840486670cc476b81e1043206ac14c80dd05660b94175830513110ace1988ed703c208640d580dd0156024c050829505650b6e2168d0c8567265c15985b713190ace728894885330b44120809d1ad10a5619881e1043206ac35c83130526027409e8f588527))))) (q (q (q (ReplayFast.packedGroup 6 0x7416e45419cea1eca29ec967045e259229dc167128d14e64d08231131114d64d08533846a2602295c9ad168e257a294c9fb0a4f08d44cc452584622522291c3311bb900860f080208983031c065802685cb2c340008020856f0aec715408f8d72078418987c706260ce40f08109056e130417280a31a8a1b3c047818f0c4a0d8215bc33903c2383c6a280a3031e0ada290c00501ae0a4a042c4f3010a1b4a28ec41f1f4d146e0b389568a33174c2118b528a2f25f43d68966836316140d841938c7604340c945158fe639e2286c32712d1113e6ce8a03093a27f220cc321089d0c1e26f830684cf107c20c400184ce0002285c4f104490d561988354849b0bcc12641a586360692059c317016501c6185807089c70bd401140a7814e138a282c509044205b20d1c325034513f64cd8b47129913a67a389c681e3041407841bf837e32fc0e08c16837f07540df43cf879e101226ec2650d91136e6618ca88217172c08544d383b2070466440dd81ba2fda268c1d9039a32ca266cc2d1a1634740ec8e42897f12fc4ca44c98be2347a20cc4f1083107960f281fe897f25244cb8e6d131d12de25c8dfa807b00bc01e40ef827a03ba259cc310382331a0dfc1bf181902b64f58a1b015a258a0a2c3010289126e2168194828b1fdc0a287fc882318ec24d41ef896607ba1b8c4e506e10ace0f082b2878f1ecc3de86fd078d053635d81e102990e5e18d87f8856f0adc047429d872e0a744ed4397853a279c15789c884bb1f0c12e43918822144213fc31d0f6209fc3de429d872e0e4212ec23b05390006000825c872727ac15089d8819f0cdc067402d872600b224dc36b1f55124e4f88ea913f10cae177832a848309040bf4341884e0d02244c60d0c26285a243c2611439120650f82af13a111d611489a888cf03cc10c445d8c520d4222dc3511f31115607a844488972a14553864d15550f1e17a825111850e363d987bd04a20e320b9c2f9028d00d63558173006a1ac21d5c3ab078d10ae6b187251b7d10362c982b10d21065e18e83171591000e001819687fb000c30243f380063d721e5c0030de50f1e00187a68757000c37843a380061ba21cec5910d1d0e0e26c8431095201fa1b7c49b14250d361b384af1f290d2e1cc8b4886930bec1d041f783ee35921a3c23b16350b2627f82c8831712940c542c98b9a03046df86f9097d03ce07982c780ea04c2140cf6b0f6509ee1ce85e71a1909de21385c91a190896213835e82071c6c3f3810283bf0c9421381a3818209ea0cec75f0f621f9419f83cb0a1d049e12581de8207000c1808ef9028e2d5c07580330dc901ce19486b7026e352c3f982810ead01be2068b22803b000c306805b1ac603443f780eb01fe1bec0938b45194a1c5a004c7270fee2c7c79b864702360672001c00308960022009c58700e50026004885680070f1c2788013000609dc1e38135069a0d241a58d571b86391c5d7858100e50026009806f00120f1c0d182c70c8e040c00e8905044a241a081c3c711e6089447b401d84ee0bcc08182c70c8e01bc00e83c71e920a84164822511ca2aec4964225891e0892164c10312762aec475410380de0f1c27882770d6a040a163ce470005068e771800282070f1c09a834d06960dbc6ab406f80de3d7c42f406f84ee0c0435a83c7026a0d341a5884b09de355c3c881a3091a125438c87b10fca03e441c8b450a22024c20e8edd0c5e20fa00ec277078e04d41a6834b0ebe01bc7af87630f120072037c85f0d6a13c43c8401d878e0dbc584884a8007000c40540098006058c4054003878e000c004806f0705002600e800880df1ad442f401d803a1ad4081401d84ee04d41a5834d078e13d43ac87ef00de00743018e050207000c42f406f878e13d400180f90346217a00ec27700060b1c13b83c709ea0d2c1a68135096e1c8c0a38093091a3e541d187b30a2210743ac87ef0006369c00e82171646247200ec277078e13d41a5834d026a12dc391814707461ecc28883f3107d004e037886680130dbc1e34003878e000c004836e8007000c004c42b029e215c13b814100263df40b6400384ee0f1c1c182c909ea143c3d9871b1aa21e4c3d8879908561b040378529069a149c1a483fd0756007432c87d70e261f4c0018f4d1089000e29483470012000c1a685230206185422a43fd87fa2aec49a442b878e19d422d842b0706004c2568bd488b7053c13b83c70282004c225838308b605b2225c44b078d116e270834709f22e5c2338bd4858f0c0442f406f84ee0b1c09a806e858f09dc1e3834d06961adc09a84f31aae0b1c1b78277078e116c39181470126354407c847508ba13cc1a6834b1da61ecc288841d0d6e04d46ab848d0eb21fbc7be885f1c0a3b743018e9d107d11d613b83c7069a0d2c76987b310ae3c24425445d90660f1c2798277069a0d2c76987b30a221fdc18e85ed0dad116e13b83c7026a0d341a586b709e612da039c3891b2e01cc0a543fd924623ac13b8f4d02021c743ca83fc88af0ae478741a384ee04d41a6834b0345113e179812509f60692201c3350cca1b8a18ac6791ac901e6188807884ef0f1c13b880480970c540258b38860f0d9c21984bd080509de13b83068897125c425436f908a123c425427786de1ad41a6834b026e13d43c887b10fca09dc0b388328857) (ReplayFast.packedGroup 6 0x24c04484090532117c274cd270be234aa059c54f137d01a61168069138602cc0d8c15f129902ce17989bb137e13bc1d08abb138901a60af822d129a08b427489c30362157c55d81c90f7a1bf405980690acf2714285899a8acb2b042858aac8363141c2b28661057606c22b2cf5f0ac607243de86fd016726d44e280b31305158e2b284330ac626fa274c4e91a85159624689c5137e0e642b1c4951371041e221810701ea386a2afc9bd091e26fa274c7b10fe613a22adcb47135115661cc8a208aaf08cc4a5455588660e622a9c1290885031606280e91d2a05722a7c49716121ec43f980e3138d0ed61bc83b48a9b192c58045458a121b2c25682611a35150e32b8b190f3e2bda28ec51d168d12ee11989b083e304dc19086b516be1c9c38d82cd03e22d120dcc3251d15049e3fb87f3024d02262028da706d606e2043c089010e009a038c0251eee12ec0384537852211b2286cc5b1baa0a5227dc4a7060d12ee7cd8024893307ac27280df8296035c06f84068837109420d439d89320e7225ac30f0d99100e6d4840288db1014203836d07ce009a22dc3390e9a116c36682d1096a0d842368036896b18746d9445b8a6e175c22d43a3897205720d8c3350f4a38c40d886e280fb0e8c03e445d86723a9c25c8ebf0dbe175422e44a38b8e170c1fe4473855e12ea0bbc72516bd05d60ba81770ead1166194850c856b183417d82b48893251c09289508877195c4f342ff86020bfc4a5442985f60c044a7442189ee3b0a1ddc22d07750eae4a482ad129d0a9e4a882a712910e0621d89fa851b0c0421441ff932e0a9c4f4419b833625320cfc3ab070105f67b7897a82df11644d3408f92de259c1138968800739b40014071935627d41178992804b00941468a0b00e2023c7be8a1502de2704196816702c63dfc1f8895d12f227944e98e0b143905be0b182c912f1023e0388163051a00940388a0b12f211244ae8a2506120b2421089c1065a025c4d581e1011e28a46a480b51bca00146b98d7513ca35a40b7864d033e03945df81ff13a605f478740978b76025a224c16700e105fe233817e80e30a3403889f4851b05ac14642a98592270a146c28d05510eee11489a085530aa44f789a10b7605a44a98097968e025c38f8787077510ee0cd89b687df165421d42c5858a148c16143ab87de0eaa016c02d131509060f08331048110ee2c889948833307416f84b48773254c4f8810113950ebe11a898a8757160c6f8821c86fb0f7c2be83d886f709644c18235136d0a36752802484b308b40eac22b131100960ea8a0b144e009412c89ab041a059c4ae425983aa289c505802502c625e42db816712ba39440498d79059227020eac16b004b00941d5418b846626ba012c1d5004a01c611a8992804b075401286bb031609641fa8a0d0a9a0cfc0b4895706fe2734038828c81d703ac0014071861635bc0388761053e0eba12cc54d04b20cfe11989a484b30964146c22d137509660b4895713be0ce428186df1412191c5af841904b21c9c14f8c2f1399062e01281d503160a340b28544851b0a34154c2330a650a361fa828d045a08d44c1428d86360bd435d85b716ae2f9c3f287f1046a35546a586fd067e0a7c00580b502ae13ec240418b804a075417a8b570fe21bf40c5816512da3d241538964831708b4119823513061f946a5818b133e2d7c4d4418b8fe21bf41d7816903160aa44c3418b85ea1fc437e83af0fde1bec3f28d4b051a354407c899506720a7c2818ec10dbe17541a88e3306f63da4150818b13c10dee4e48b5f13a10a364a8828596be256a0a6c139062205320eac02513ea05a44a9855113de0c041e287ef0df635443f687870fd61bdc3c087e50b6e08344d081350d6a0dec07c8d4b03c22f9c27f83e108420a143c88357087611244f884d708f211cc301848d094a128c4fb89f313da2d7c1bc85910772276c348833303aa0a321bdc2c9136d0096012837b02d228a21bdc02506f605a4513437b804a0dec0b489f486f700941bd816914150dee0af831d04660bd45ab87e5045a08d43f886fd067e0a7c1bd816912f20df44f2437b8a860dec596816912f1150e0b489c0804b14a401283ab0a8627d44f78953078a08343f289a10a9e15460b2896e8a9f1fcc3fd8eb9136d150e2a1854a8a9b05944b9454b846a26322a1c2f516ae1f943f98f4686f70dec0b280cd001626aa1bdc165138100961bd802502ca282a012c37b004a0594514402586f600940b28a26804b0dec012816512b900962a183c50fe21bf401281651db5150e0b289f486f70dec2a38543144215262a58a2e8a87150c2a48a2312c62d7c39283c48a973bac4f445499dd60df44f9454792de151611a89648a87276c11a8986875727e41c2c235132d0df617a8e3508f90dee50889df12e63bac504426b86f60df41d540698cc22fbc1358585047604ec19a86bb00d10dde0f38026868f0aec1a3435b9e2e0d6a163c33b08ce052a084c33b02761aec0f08109019a35540a582c70431097630184e109f1078e0e68cae8347107c0d1418f821a041c1b280c50295063635d830b16ca078c19a823b0276392c0c7818d06b60d945f7825d0295058618581e102c209b218ac08701d1084e15c8c2e833b0bd418e84f3070a0ddc0ce87610fe61f9c18a8212803b358c3f28d4b1e6e)) (q (ReplayFast.packedGroup 6 0x15c00a800f09de0914004833714ae3ca43ec80c501f22404098841d00ea14440df87b30e3605120cec33705b204ec28484ad04c20cbc5eb8d5280870914004833702e2010c169821900ea3c7c0948291016e0d1a021c2450012058c1c884df02e2010c09581290a6d05c62848433095e05c2021c24500120b5c0b1805f072209f419b82c3001e005416c87d91e52009c74a80f900ea06fc10e831f1ae6316c55c8de71aa211ac237872302e2010c1ee87f103390e4613e8337027614242568261065e2f5c0b8812b0252148c14881e7068f03a4020836480bf091400485090d9612b41308c63096a017a197c2c305f9017e36582610a1212b40a7820705ae109c687854500be03940738439188e30c41c5808d0056020438680c2858f0b8411d82c6847f0ec479f421b85c208fc1b0821a863f28fc2858a3485fb003c79f82d985c2119a02bc16300ad067654b8a390ece29a20a2c9491aa20bf44c0405780ae05144f98a1f1442067451142d7819a0cdc6c98295050708646ba8d730b0605ea0b8c0cd029e081c219819f02e109f618580ab1ad1083621984b680bb318c6238d31198e09f4046805d0aea1c440d4414580ae057c122800902120514504820d12b5051602b82450012057c08480cd0296391c6cb814f040e05140b8820f1f1a121c2858a50841f318c687840f1a3505c61f584331692318c687805f013703940738c471862023401580c30e1e1c2404d8d2a828b091400485091b8612b40a2863b0c4e0d820a2c2450012142425684af06ce10cc066814b1c8e365c19b8c57080a0f9c1a680e1031e0f6c62f8eee80af091400480cd096a28244f9842d046626a400280610212278c2e08057144501de03b855e816f079c64840a78a6214b4339400980d2000c2ac80a702e20ffc55d820f02ce00240ef82828013051416b8303016e00240858347080502de4318963031a02da16bca2f1432042a0a2c4ef12fa25fc4a38975028a3b7a107c4ef02ce083c1418549065e15dc246849506020b5c2aa83a10ae50b5e5028eeb13b90a0e4be897f032b251c24d8195021625cc20e842f091a0e644b8420f89663e8c24787b1065e1fcc76f897e836b0e444b34171814e019c0b841af9e122c8c5064171814e1564001806902e206d4107832502ce06bc22382d91dd6049416b8a2c841f25ec4b6897f063e10220dac66d025e142436584ad04c212cc6448d311f4612143d88d0f0fe606d46638283041e27ac3d589e6896715c44ba432f864a13bc2878f8f0f6204943f98edf13d505c60538559000601a40b8832f06660c94259844702ce0b6426ec125084e018a259c167035d0cce277897d12e60e84180853a865f029c2ac800300d2059c1f68325035e111c16c8b5f1a961ec406442d9904e279c4f48951092e0b620d7c2610aca3e3c3d98449024a1f9c19989e882e30cbc09783030a121b2c256826119122c243d88d4b09662d7c2b780d30c6e13740d78eef02e2261a259c6cb04c214242568b090f62352c2c0897b12da25cc328842d1a62151406980e71c4212cc4b245819eee36fc11489668193160420e84ef1e12143c51580c912bd160627785108acb13bc130850e814f159400180690a12029c0b6412192de2d7c4ed40a7814e0474116850903a204822bec233134d00e628489a113f20d7c216803913de1fbc1d9878903a2143a2bbc963003e25422b9c9df1dd628422b8c9e11dd6286a2b7c1250452267a2b6c9db0466267a2b2c3bb0005158e58d8148841b26a41068a208ab3000c03481df12ed121e284848d090e2d24219855888b330241a98ddf1e650fb611589648723142c4be437b8072296a16cc30109ea2bec7c7850f1b0a03aa14cca31007228ca05bc32509ea3e3c57d850f00b602dc3d987e70ece040a090cdbf084e3b2208ec22d12dd03ae02d80eb1aa1000e4d9837b000601a44b483ff138e13d415f8303157627140b3894d07e20b6458d87f70e4e1ecc75b839105b9000e03489c30006271c22c8409137d000e034837b12d2059c1f68003136a26ec20f89bf024a018a001c9c305322534034896909ea270c1bd83030a1e1ecc00189b504760ae458d86cd1389000e034896909ea143c3d987e70e3620641908f8f15f604740908f9b000627122a7c23313350e1e301838680d301a42a78163136d157e0098c5117dd153e0b182588a9b293c5218a4b149a00e46c18fa2869b132c1a6404181ce010227ecb450126395a1a6c4df069a11e2267c7b30fce12fa24cc9f913e2268473889f688bf125c4fb4409892e1532201c48f12b10d2e24a89f28667279c73689e083d72c644ed41b182c627ea0c6c48f1435038e246849507322812064c48d069501a61168069136502260558cdb1f5901a61168069036202240a08299137e26ec58487b10f661ed43de87f30e361bdc37e80e309fa34fc0c489c7061603e44da823b031a32c413a829f0c063ad44c1408982be02244a640b381923d12044c2f30166022414c81c90f661ef438d86fd028e062404986cb03d626d40c6820083d7139418785070d7604ec4da840318b212640f581291dd90a6624b89be811302cc17986750276370c7238581011209846d484cf039219bc2d587b30fce27141998a6b0ac902266e18e470b02141c09d84df0ac636a426781c90b523b643d9871b028e) (q (ReplayFast.packedGroup 6 0x14c35d82c705d60bb402083a1135e08bc4fc4041934a283c3b38956801b0154066833702761ae41878b6505d63c7c11e82c7001a057c0888d7305c500d60088245001218c4316862106c200d200ac2450012079c0f4800707d20b9c16982e1019a004409d85090082022c15d80150a0e057c0a5815b0a622aec275845509a90056008808b057e001c02084f1048a002400a815f0576033419b81190a5a35cc14a8dab02ba04c625c8f1c82330b4c17080cd066e3c7425c815b02b9022e003804105a60b841228009019a0cdc045803502be063c0a5408b85a60b8459c8f41031e0e8a020c24500120044318862d0c4205ec01a865f1c8d00d60b184f1002b057c021401398aa1aa2003c0151c8e091400480cd02960cdc0088dd91b860d84771800f02be371413e8163000e18c400982c71e460b4c13a8779028a0a6c0984015802214241228009027600540b18355057606dc09680410232022c25585a10c6200d2045c0cd057604ec0db8433011605841ea8deb0759058606680e9013a029404f869906ca0ada08cc5090325022e6a68e5501d101060088245001204ec00a81b70a120cdc0b1812d06aa08ec15d81f9071203340e9811902c212ac01a85fd0c620e3c13481f501c201040454161886605141d681f48233072c08c414588661de41ed80e1080100560af801500220514352819d048a002415f827d053e078c0f280cd05ae07ac0fe813f0a1203a4049809d03a205844ad819719a907f60668337052a08642bc81e90bb107ae2848205041d07963bc8d4d0809078e06684331cc2015410e82e105a615fc6d681b31e8609d20a2c19d048a0024008801504fa078c35380a718aa033402a821d05c20b4c6e9800d1e8605120f1c245001214240088015057e09f40668253091a12ac21981e51b1207ac07483db01261de40f181f589a23bda0f2c433091a07940f5c0e1079d0796066827d01d2076c04981e3863e13c455c8ecb028d076e2698ef4833b09140048011002a0afc13e829f04a6180c35186a109d214240e88a1902c2256c0cb824c82c314240e880b7891e15f202ec291016d00560af8245001209f4008824500120cdc066801500ba057425c819d035205840dfc2e105a606b20cec2450012033419b8011002a01740ae84ed04a6142435886a9091a12ac053850f0f66076c2c4820d03661de47a1827280bb01740078dc5037d017635480a7001e067200ac24500120334008816304a619d419b82070a12180c00a86930d3e01741028193846a074202ec14f00ba057427681e280bb017403a847a80bb01740708192802b004431086310a12005424682050d5e19cc2c483531ca6302200ac2450012033419b801502ba13b4008860302c6094c0f1c50f0f661ef43f386fd03ca15344a882f1054e3d220edc2450012086417082d308b2076a00ac0110c06058c12981e300ea367c357848d001e005411f82ed03921ecc3f381e51aca25820f2ce0513f228bc0ff806c83b7076c18f41e3848a0024066833705fa091470b800883b72c6c4cb4161844605840d9800d1e8606fe6f98272835b3e446f341a98af2398462a85d90d560f4c1e68d3a833b37141714193986234c466f873d198d063e79d8f3e82631424255813113da05c611989a282c31664730857f0445056e0078dc5028b066413a4131983a12541b7412b83d627ea07bcf1f01020b8479d40c58a1212b41308d308187180421d8a2c813b078c61840978a562832040c3771e3d017e78f82e103ce07f407b405795162a5c54a8a6b1521014e4a4898d168e2602027c509095a0984029403d84663e32008c15f002100de6c98283043900461228009019a00dc0a58e4702c60a3c12280091b86175416385d70d7609b419b8d9f04320b4c0f3803d1e7e0044098403d807a063c1ad403d98be11943374037848a0024066816300ae13bc1228009066e04ec02f803702ba0b5c263803d084e010c0f0830b00c235546a9821919360b142c28d7318b60d3c7728d6903ca039412f80011a4630b466c8d0b18f2076c68e403d848a002419b803702ba131402b82d702c614240b8804f007a0b4c10f87dd18ae2d2425780539912343c2428d30807b110c19b827d02e2057426284b905ae00f429b8da70356038403d403d898a1424161805305c2086410f8f1f00d635cc00680510332315c5a484af195e34ac08b803d1861014e0298de706d612da029c4c5096e369c2378f1a809f14242568261041d010e02782ff009100de02f816300ae13bc021803705da0c2c027c4270a221ecc3f3804916ae142c4d24049945e09dc4fc40378086056c0b182450012031411d812b025200dc04e8160806f010c02f816302b6031411d8131048a002409d83371c1204a41038509084e00dc286828b043a08646b985d905ce079c2b5836507d200a4086809700a60124132804f01ca136a024c10d009209d2027c10d08c6099402780e709b5014e13c814f027612bc230838b010e0e9c77a888500a6020437f85df1c0606a4061808d1881025e4c68949012e260201bc13b066e08ec704814505d6079c1b28f3b0326189c01b81ad043a1f743d2414584922dec5f481cb03ea2602098c16300ae09140048509095a09842b28bd70f6609b43f38499046a12fa062c24500120cdc16182d9033a03140f08f22818b) (ReplayFast.packedGroup 6 0x3c12028c9df12a22d1c4cf404f92ee12544b8404b84fe2c52022c00102d900464b9894700de259a003c011000e01142858534808b26bc11989f8808312cc06c803986520102003c2450012071c0034011800e3a8400840378ae62822008c245001200040038c97061e0efa003c001000e004401b84ef006a1ecc3f3804b008a00e411989af08fa2692025c0010a1205b4022c011000e000401b80350f661f9c02287b11a962d7c025824508ae0022025c9df133e1eb44f440458a2e25ca01bc977141226a406d8a20806b13bc0d7401180020044282402d8a7a25ba00bc31b0642276a008c0670002001c09785090d9609842568c8902ce07243d9871b0022005c02981250462267a00bca090ab6256a008c973128e2d1c4b34007800e2d2412280090a12001c2d184af1a4e004461880e70bea346a008c1d913160e7c0cf8d0e801f132468e4007848a00242848001001e0ecc0b6845700ba0d9c219812f0886021c003848d06fa0f7c2cf855d16b5001e0078001048a002428483b302da115c1968303068604bc221805d010e00ac1488051014a10cc1b3838b088e0fac0038c3119fa005c04e8186800f0914004800f0d96142400083b302da0cb4181834300ba115c0978443010e00ac05280d7012610cc1b38035002213c41ed8d930432076c18f8007002e00b430180f91de500d60078001048a002428483b302da115c1968303068604bc22186cb00ba021c015829101ae024c2198367006e01ec1ed87750aba315c1a680f914ca00b4287804b0f661f9c14c402d9d96050a015c4331c31003e122800900ba0004284800f08ae05b40a0830d01520ea408281ab01960fac28480430962113c6238c63198e02342d18d270fea067c39f820f0e12039c04c802b1861003e1308509095a2f5c000824500120174007816d061a0ea408280cb0152139c02182c3009e015c2d18339006a00b40224057889e142425882c30b46337c69382ab03ae13d428787b30fce0fbc02b404f8586142402184b10b46337c69382ab03ae17ac0dd8a8d046629ca021c4330629003e0008245001214241968167095a0984027800f0b46349c02f804300d614b403a400f848a0024278850904c212b40b3832d08663e6c28787b30fce12fc0358c5f06d2003a035ceef00d6349a027c509048a0024000812f04c212b433680c5010210cc07385a3033e30c4693804f03b2112a040c2610a1212b42138d1a80eb070c0ec8cc71dca30c2035c1cf03b232bc7298c3080bf0c0c366405d83ce031c1f3809f0121012e28787b10f66352c38d814300960a142858a40809729445af8a46800f13c418f850f0f621ecc6a587e7000e38145548b5f151100b66c480a9015e04bc02f806b182603a4219804b005a262a022c139061e0ce410d8f4105d618940f3836101e2032c10e404392ca13d4267850e80830c844f540358a5a14bc1b840319a76176200bcebd006100462058e2d001f12dc36f400786f6294a000c011001e09140048007006a0cdc09d830b03c2033408480611ad2028c06e813b036e0cdc18581e1193639fc3198f1f1e46005c0678d45098612e400086ab094e296201ac245001209f4007c00f02c6057c00a84ef084e14443d9871b00a6009e11a82311341004e74c87b2801f0044009800f05d209140048011000e0334007814b00260aec3198159020e3a5419b8f231b8608542ea8077004e00d41a881db06d602c44c54035800e0914004800f0022004c0ac86331b8611041b0836b08ee098c2b4402d983a106416f825b01a9009e1b3843307ad003e0088013057609140048007019a0cdc01b8027001e07f4352857f1baa16840ae84c30821003e12280090022001c00982bb066e033401b80270c66003c1f5814f040e00b408386a7010231540538051052a066403581f51316045c4c884950136318a016c24500120044003801305760cdc0668037004e00b414d815d01c2039c726402d848a0024008800700260aec19b80cd006e009c319802d083a00c40fa8423131500c626f82630ef2011423c402d848a0024008800700260aec19b80cd006e009c01680e5099900b624685130f661c6c00980110d3a0914004800705760cdc0668037004e13c40b180310c66057c016803503ea0c7c55c8147132201046408cbb090a329a020c1f314ce29cc13d8a70805b09140048337000e004431982bb1e4600d477981f50f4637f4016403584c60fe2007c4df06da04340078f2f08f1009e253836708660f5c1ec813f03f9004e12280090022001c0af8163019a18cc19b80350d96009c009814b058e09140048f2305a637bc0df87d901ee09c43bc8e9500ea03e4604831f09e22ae46a8871b0f66143c288848d083a12f478640138c6600d401384df0025009e066823b0aa607e402e80268027004c02a82e105a60102009c1a9002501066f381ad014e365201ac36d021a3c8479a40318d96001a00ac9f3001b08cc4d44007848a00240038011001a0cdc09d81e10616326c06680611ad206dc0848e7f043216142138d930bb235cc72583751dca03cc0728c2d19ee342c64380311a49003600384f1048a002400a8055019a0cdc10c85850022057c00682bf1b56052c0ae8131008500361228009002a057c0038055019a0cdc01a842709e204ec0b1800d0a221ecc38d87e70086)))) (q (q (ReplayFast.packedGroup 6 0x268201ac2450a12190413084ad091234ba008c01109ea00a401a8a09144200041a489d0806b016c01a851b006a00a4507805b002213d401c89bb01ca14441af87b3030a269201cc1df002100d6000802900b6004427a803513ae0e840b38428806b004427a8349002213d4014805b006a039428887b11a962d7c0b380391cb627a201ac05b02ce004427a8349005228ac2168497006a1ed437b87b70f9a1ecc38d885b12c205cc7738095014e0fcc05789968073258403789ae806f28bc1678a2c8053016c00884f50612059c00080371b6e00a450489d112b6284c1408b22805300dc02d802902ce0c2400884f5007211747b280e500a2144201cc05b061200dc6db800102ce004401c804101a901463d887b31a961c6c5af8050808302b40d18003129a382c4da4039806e3dfc02d40378002016c0b3801109ea00dc5048a1f13a2256c042806f1426041c4d44037806e000402d8167002200d43d887b31a961c6c5af8051139225444f38085020e278201bc05b02ce004427a80371412256c03789a90a420b244df4037802200e401b81df137500e602d802902ce00d43da86f70f661c6c29080d3012e014c14f84970b261a4434786030c8e04cc27c40378022016c0b382a9006a1ed437b8001092e00dc001822b130900de164894d13060214206825d137900a602d801100523df47bf8167006e00e45938a22807300040a780410ae2017c224848f01ae2722014c05b00ae00440148a09144610b458389a904622642014c011005200e401b805f01ed00a602d801100c628b40518a11002213d459187b50dee1edc3e687b30e36125c216800113b2218c02b805b02ce0014070896309823b9c0b980a7005203ec04a8999079602ba031c0570022016c01a87b10ff6028a02bc05b0022023402b8f7d01b200dc2b8806300be123c08589ea81b3016c0468f7f00af036402b801081b300440d180d88147059c0514063938e26d403189bc81b3271c06c89c281ab27344ef89571c16281a051c05701aa28b44af89ad014614aa02bca1100ae283206ac4971e121ec43f98f2b12c603544d840f793d610244f3405b8002016c4f789cb002213d41a489f9029e27cc59187b11a96048407b89b70a422684037822112a503de02d89ef0346004202dc0f70002016c4eb89cd002213d417a83a081ef152c02d801109ea0bbc07285110f7a1bf446182ad0692265a061c233133902b60d189bc80b7088402d40a38146035202dcca30023000402d80ad12e625dc4b584ef16460d243d9897d0e36059c4a380111e9a041c4ba40ad82c6016e05680c312d225bc02d80dd88a614f2061c11d015b057c02d408d8206288a02dc50902da000409d805b066e033404689cb129e27344e882f3085a08cc277899d074201844eb85c101e634340a589d8811b033419b808d13de27cc4a984ef06922c8c03789f90f62268400280dd0fe60b640a5812a811b0234006808d0aae0cfc2778b230f661c6c5a38532811b033419b813b011a052c27880f30a960d241c2408d80c217040468a0905b6288a046c0610b820bbc0468061066e03342e0813b00020c4c00280f30186057407284b91a1a36dc36786030159016e02d810901ee268411489b681ef042407b8105021213bc1dd89bb00de266a084c10903aa26da084c4f101ca14443d9871b020a3d34084810c822308b44df410d845a26ec1a489c4821308b44de810789c23a9a082c22d1299040e4df849b141103c64d489b1037a26b2046c0f1011a107c508811f141d023627885111a1a1ec43d98a111446218c5178d8f0e361f9c1f08267028e35443628e05082e023401980fb0b6616f4304826a81e3258c0788d0c820326fc4e282cf138503de23a89be81870b0414e80c319d103ce0f0800502fd03c620f895680b70024034896a808b1ecc38d8d3f0f62352c69e87e706360bcc27a80bf1c0a0114228805a809b137c055871b1f0e0a3402684fc817f0be43d98f670f7902f617c80ca817713d418d847280fb02ec05f807c8173104c05e80b90f220f2c24185fb087d03ae26f846c81cf13dc20d40e5884e0092070c13d0481037609d82b28013091400440db822a044a00ec2b5003903662168178803b399400e4087893e10bc27787df010d035e17c8101002713d4009850e81ab13d428e407b820201ea067c4ef09ea2982062c2f703060312011c4f30045032e27784970511031e1cd8fa280470c7401140c58546095a045c1350a221ecc3de871b0dfa34fc0458cf881630c9c28c40af8b260ac434786910c9e128c1fe85b10bed029e05e812302a5028e38c809f9a961fcc16a8f36800f0a84003409b812605ca04cc35d1b85024672b8d9881170bdc35b831d048e069a040c64b0101021e1528651073902167a6871b0f6612740f783c88103109c2e4808480f7123c1a2407588be27ca035c231132d018e092854280b7352c35a813702ae05d4075405786521022022c31b06021ad427a81370a1e3b1c7c787b300b61c6c0e28147011a040a003c12503490006003824500120004284804508ae05b419881e102720b92022c007048a0024229850900ae011202fc125085a018a02bc007048a00240b380570616000413e842709e214443d887b31a961f9c02f833316be25444ef83c513d1017e5108d6f12b5015e787832d03c2) (q (ReplayFast.packedGroup 6 0x1e035815f00661b040088039000e018c087811080170174754400780661b0400880a90072001c005810f005606d418d823309de00e44d1849513020ab4271400b80661b0401c800b045a159a005c03900a2004401084ef00720c6c143800b02aa0cd4330811b006e0a7c14b82e116fd00de17780611185001e01980c709de00442738039048a1aec00383350afa0214188803700f100ce01c80530066062a003c2ef12ea001c4f04053802200e47bb822d08a6271201cc15f0072014c014850b1341014e014801101520c444b781df1ad226da01cc02100a63b1401c4053805214240e88033019e143c3d987e7092500e601489f8806f078407780da804300dc010802913ee00e411989ac80733ddc0084037804200dc029803900c30d643b1403982be00e419587f9063208cc4f189a90a4226fa029c0370042057c014803913e501461168968806f00a4282802080670fec0084021804201f401b831100220ea407c80510782287c03e803702be114c0198100806f00840288037143e01840104037800a00da028c02900ed008603e802913f228ac17782af00a62714008807b12fa01441cb814d00422e8c3b0823703020952028c961005227e40288a2080a701ec029407d80fa020428589ac810301f4030c061059e02041bf815f12ed020603e82cf005227ca03ec06102be00a44fc897d063628ac01489f905de032c51040538052014c4fc406180d601f40028061143d01f6035807b800a288203bc9f7059e27ca035cc97005300fc0088029009b02ac6bc4029805201bc213804d0022018c0b38163036a13c400085110f621ecc6a5871b0fce2d7c03582fb018e1b142dc894b133e269c1288209057a191464c404d809a01be000899d0a16275a026c42702c606d427a804d00d701ac4d740639352142c510404d86be14442a089ac807f00a40b1804d00c625a401f806f1cb626fc26e89b480df000c03089c280c7077c1f640618d8601761ac87ee809b27140ef897c807f058c0da84f503be2714112899a8067077c4bd82cf12f900a67cd802880172d7c6df89b4800b057c0028001007e00140348001129e002c4eb84290d6a04d440f80cd066e13bc0088509084e142c6a182770e0e26743d887b313b216bc2da806103c21e6438d87e7029608645a28ef91d62046c0198603009a273c07e842104de181c1f1826a809b1c6c77c80f91ade0b445b480ab009a3cd41b58367069e36cc257400b800a0004005803f82c6272a005c00500d200040088d4304ee1ef44ec86fd08b627540c489c90a42030a002c15f00820cec28386bb000a04ec008800b00ba03340b1814b12a601dc03d82cf0a16350c4f889f713421ecc05581e1009a09447c38219089a0564253803f13da03a4076821080bb002c002805d00c601ec0b189f080c70174005800505f600442138d430f661edc38d87e70f062d1477c8d65012600cc07c80fb0c063cd41ab836702c620bc4db89ed0b9a12541bc822b00c601f41db4063892a039c3c581c880bb018c005c0410676001404080cd0296031c167808700ba142c6a189a7017e078418b821913c20a2c11a800a80bb00140208081018e0b3c0088087019a052c02e800505f613bc00884271a861c1c3d987b7017e1c6c3f38783062e2d1477c8eb1012603e430185f11e6a0d5c1b3836d06ca01bc4ee4087819a052c008805d067625644af850b1a8602644a587bd0156366c37e8201065625443308365048606441b04081800a13bc040848f0681020600281050102021611689bc81030bec36084ef0022109c116850b1a861c1c080899b0f661edc055871b0fce1e0c77c8eb101f2180c2f886631e6a26e41ab806f892a0ed2020c15f0082018c0b18005018e0bec122801113e2142c6a184df13421ecc055871b0fce080477c8d650e9603e430184fd08f1018e0b18952808309dc293400582be001401c80410093058c4fc4041800a0e1401cc50702760044272803908b63d7c5fc8dc30a7e0f9476c844501ea037a01cc0111f3600e4246845f092e09845a4895f0866350c3d9871b1a7e10dc0b9403980223e6c12285090072254c4fb8b09010a1ecc3da89f10e361bdc0b98ee7012603e402089b700920a744ed80870ca227b4346843306ce0e1a024c0cd02960174031404180223e6c12c4039802200e458487b30e361d240b9809300920102031c0b306ca04a41b680eb012210cc2574049819a052c19d813b046a08cc079898080830bbc008822d13860abc05e82330596266c1008dc11acd00e61168233129a252c01ac0ab052500160af8163006a0124122801109ca00144fd89630082123424a818d00722812020c01116121ecc38d8f4d14363db425d4005802213941228005091a125413b8ecf13da00e63158062800b00e4584810b0f6226dc3f980cd0256001429c4039863a17247274035802200d47bb8039008208cc4fd404180223ddc01c806f0082117a01ac03513f101be0088f770072010404089f6808313bc02084270115018e18383670cc60294724847080bf0bec11c81f080b704d435a812680af0e044b7405385de28ac4be80c1017500de008803700a2031c1678a1712f60f1c0644051945625f418d80bc806f251c4b0837f12bd00d601b801100820c740de8a2b017e032401a404192c606f44af403981e2) (ReplayFast.packedGroup 6 0x30bc3fb404982d6053c36880090156015c70789ca803b00744fb80610aa100760b4895300ba27e46b187e50fe627cc00e89fb1e56018c4b7401d82ca140c02e89f902d2254c7b489f1003a27cc24680090156183406880f90916358c3f586f70fca352c09083350dbe191c035868a803b01744fc816912a63da44f8882f02ca25bc00e804913f501860b4895300ba27e40a78009086a13647b489f1094a018403f87f70e4e27ec75b82dd0b8202d402b89f31b360cc409040738ef21f8a038c38b01050036212800c80df1244006406d872a0032035c5910019000e2bf800280d30eec2a740678e4a2e1a032c3790019018e0b280508093012401a406189be0c0438d828d028e132c717404989ae140c024851e801b0ebc4f6816b001901767bb800880ab17d4699405384fa0022015c16b0002004c029806100ba0af40338163002200ac019803d003a008a029c05300aa002a029c1e1060a014c050805d0d760e94105406182d6059c010405d82d6002c127816b00ab08c401c405386623a42028c1630095013e2d48406809700d411a800a808b13640224049886a0022022c4350a3d010601b80c1007900060008070807f0004700403d800225e201cc001135500de00089c0806b00044fa40338002274a015c001109d00a60008a1c804b00044f24023800228a2010c00112b9004e0008a2680230004512400d80022802005c001132500260008024800f00041c18024800b0ce472240038ac2167a000c001000a058c0014005800e0014593896a8007001400182771395000e00189d8800f000c4ec80058012002c0088013091a00342aa8011000e13c40108005092a10bc032827b135201341a54005804227fc0028b27009d00860018de0801b00240058f690006286c00880070a1609dc4d3804d13e1002e0068003145e2c9c13b804912f90026009800d0072000c004896309e600442468007001600844aa80651296013413b895280430bec008843300ba07da005c00900162562006c0111f360084009800700d2004401a8029006600dc315800d000a14f404f8023005500de0148011000e00d401e8012806700a40038011006a004c05b800c805301a401080131d9e01d431589f30022004c002849512de27b404f84fb00471c6404d4021800e004401a8003097627ea009c0070046004c01086b709e600a409a82f90a1e1ec4019803f006e0c8c11c8e4f0eae17040ee805500f100fe279850f0f66000c022806f04a2010403689f2806700447cd8032806f058c4b64033804213cc28787bd0dfa1ec43f9802300662c6419589f28067001c00880350ad900a6009803f006d0086011801300420be400189eb12fe058c27889fb07260fda009c0230052004c0198013065213d4004800712a225842878e4f15f60bec3d8827f0b8202d4039895303ba39a2009c4f5026e0be406b80130a1e03fc07d80630f6100ce0148023002213940038035001225440198009000e004401a894b05ee012a014c0230012000c02880610051014627a80110006143c3de89eb0dfa0cac029402380a213cc011813505f2143c3d887b30e363b9c7a680ff01f6018c035807702c601e60088007009a06d203bc4f3026a0be43d887b30e363d3477380ff01f6018c001806f008227cc1c68a2080df25bc1c6897c80d7001c02884f3004604d417c850f0f621ecc38d8f4d1dce03fc07d8063002200d40358f7f000600b4020801480d700447cd805109e6008c09a82f90a1e1ec43d9871b1e9a3b9c07f80fb00c61ef437e800300d601044f9848100d901ae0be896e80c71fcc6a586b706520b7479b8eb7163e05d405c4023806e008c01fc00900c5008e003803700a213cc0358051004600fa035c2bd165a36f201bc051001200da034c009000e004401a85251295008e02880110012008c7cd895280c7058c4a34051804201440018061945e288c0038003161200143d9897f0e361f9c1e381730ece27ec0498d791361014e7cd89fa80a300440038035000626c41188998808b27e44f482a100d900fe27980390a1e1ecc3f386c30012257a01cc00912c100de0118952806713cc28787b30e9200244a8895312960c2436789490c060312011c2ef00120eac0114021805200260048277004100260048167000e001401980dd12dd00ce5938020805700442468495060e05c2010c00302ce27ec25d8007021e0042004c16713e5001e0038009137d001e0028006801300fc0038069004200241168327048a254c2e98e7900222d4c72787f701621074246871b13da3b9c0b980f903f60ee2010c021000606c400340218022000c0038069004200244b18f6914360c6405f8a2309e22c24288841d01c500860018011145e001c0b189fb044e3ddc4d8400982be001e00389690042001c004802b006625f40ca800702ce0472019c977064e10244bd822d1efa25ba015c96b12ea00ac4be8ea90a2a1f92015c97512d608844a38f4d0a2a1c62010c021000f2c9c0ef80068053000c4b14021800625fa003c9c700070004014800700de001c001800513a1000e0f680070052000c01089d712d6253c0228d428007001c01480030022043c0374029804200440018035000e030a010c029000e272a001c007000608b400380290012272a003c0070042001411a8990804300a4003800513e5))) (q (ReplayFast.packedGroup 5 0x5a002c0010006002421a8f971a5a34840368d14800700040038009086a00140018ec100d617240068d20800700041e683c309520f540028009000e10d41f58ec100d6002c001801b0b92340c68a8cb700b23cc46eb80108017000400484350016006e61b85ed1859002e0008ec100d61724000821d016a3b040358063199639f40e08964800b00040048063086a15e400287a9080a0024055800b0033009c0964005800215e400484d909521294002801f0bb23bec2d48046800f000400385790016002421a84d90bb616a400c8406800f001c00e86d1002f005c2d140078002007400385030076006c2bd8c5f0b3d007e00084d90af200c200ec00100d605ac0b2801d045a015a00ec00102ca05ac4b489b70466266c00e805d1389006600480ab00310006000804a802710c468585f31a25004601781cd00e1002e0b58001802200940008013001600e401485b900c600f40b3802102ee085a008c0010026004418182b90476059c0158163004200dc2b1803c8023000400980290066007c00b80110c1a00ac01b816702c6008401e80411c0a0c94033401f8066002c01c80010026008c00f832702ce016c01040239cf2007e01580368017002c0048f770025002e182802900121ad4005802302ce02ac01081350602007c012802b006e39e419387f70fe6080c0ee82cd0426092c019401f8012008c0268037003e058c01e400b8da2005c00883050052059c0288021007a0124012803f001600cc6b1874f0941002e028803d064200240558053006e01042e681b90e561d1c10181dd0342002a024c051007a059c010802b006e012401982b9185e0522024c02b006e014401e81670856008201ac5f300a900661dd8069136d005e0358063006a001600480050706140c21a83730111001600484350032001432380090a060fd426c807f06e612340b5801713e6276c4b7846913e1005e29e8017046626a40b7899e8033017c03783f502d600642818009086a0dcc0b5838300c227cc4db89f101820122030c00909b210d403f848d0a060dcc1c18075137e26f4032806080eb030411389a90092269a037c05f02d6023a02fc503001210d41b98383011100d6031806b00de00e401a8229006d00d601c805f006a08cc01c405f8012116c0098339005200f40b3802b07e20084012805f006501be0378009009a012a037c00b045600da035c52902d6008a030c43d06c5012627f806f087a0494032833d02a10076194804900c205ac00e87ff1d450186024816902d6007411a8948809305a4024894f001202ac707819a8093012403082351309018618083290a02172473386d7053e) (q (ReplayFast.packedGroup 2 0x400385c1000a000c0318009086a05ac20a84c50a0601ac016801f077a0f440398015002604b472e847f0139001e0008009000a002c003821d0afe00340b58018801b08740558d9b00860cc40d9400b8002000c0048045000202d40b580630a0601ac2e48e7d0a8d001600280170da23982002c0050b92) (ReplayFast.packedGroup 1 0x2000c0048435006a003a001c001001210d426c80070af200140558003009e1762001c0010012000c2818044800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21450 : (runProg 6 (evenMask 217) (s21450,get4 s21450 0) p21450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h46 h56 h64 h72 h76 h80 h84 h88 h103 h107 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s21450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3899 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z5016 u12 12) u76 76),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R Z1971 u118 118),(R (R Z6763 u64 64) u128 128),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2942⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z4184,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1376,(R Z5349 u84 84),Z1376,Z1376⟩,⟨Z2199,(R (R Z7319 u64 64) u128 128),Z2199,Z2199⟩,Z3062⟩,⟨⟨Z478,Z4516,Z478,Z478⟩,⟨(R u29 Z1510 29),Z6046,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z7762 u64 64) u118 118) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3352⟩,⟨⟨Z883,(R (R (R Z4937 u12 12) u76 76) u84 84),Z883,Z883⟩,⟨(R (R Z1812 u103 103) u107 107),Z6539,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,(R u113 Z2612 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4070 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5045 u12 12) u76 76) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6847 u64 64) u128 128),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z2976⟩,⟨⟨Z281,(R Z4262 u84 84),Z281,Z281⟩,⟨Z1414,(R Z5388 u84 84),Z1414,Z1414⟩,⟨(R Z2266 u12 12),(R (R Z7530 u64 64) u128 128),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3093⟩,⟨⟨Z529,Z4620,Z529,Z529⟩,⟨(R u29 Z1565 29),Z6140,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3456⟩,⟨⟨Z941,(R (R Z4955 u12 12) u76 76),Z941,Z941⟩,⟨Z1829,Z6576,Z1829,Z1829⟩,(R (R Z2677 u84 84) u120 120),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4088 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),Z5090,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2995⟩,⟨⟨(R u39 Z320 39),Z4332,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1462 u76 76),Z5570,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2317 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3158⟩,⟨⟨Z671,(R Z4692 u107 107),Z671,Z671⟩,⟨(R u80 Z1644 80),Z6350,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2516 113),Z3501⟩,⟨⟨(R u24 Z995 24),(R (R Z4974 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1850,Z6624,Z1850,Z1850⟩,Z2787,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4116 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1344,(R Z5262 u107 107),Z1344,Z1344⟩,⟨Z2165,(R (R Z7136 u64 64) u128 128),Z2165,Z2165⟩,Z3032⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4420,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R (R Z7722 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 Z807 80),(R (R Z4919 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1735,(R Z6432 u118 118),Z1735,Z1735⟩,(R u113 Z2552 113),Z3615⟩,⟨⟨(R u93 Z1070 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6672 u64 64) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2839 u103 103),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4054 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1149 24),(R (R (R Z5023 u12 12) u76 76) u107 107),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1975 u118 118),Z6807,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2953⟩,⟨⟨(R u72 Z180 72),Z4200,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1388,(R Z5361 u84 84),Z1388,Z1388⟩,⟨Z2211,(R (R Z7382 u64 64) u128 128),Z2211,Z2211⟩,Z3072⟩,⟨⟨Z502,Z4548,Z502,Z502⟩,⟨(R u93 Z1530 93),Z6070,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,(R Z7771 u118 118),Z2435,Z2435⟩,Z3373⟩,⟨⟨Z907,(R (R (R Z4941 u12 12) u76 76) u84 84),Z907,Z907⟩,⟨(R (R Z1817 u103 103) u107 107),Z6548,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u113 Z2616 113),Z3677⟩⟩,⟨⟨⟨Z35,(R (R Z4074 u12 12) u76 76),Z35,Z35⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5050 u12 12) u76 76),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2041,(R (R Z6855 u64 64) u128 128),Z2041,Z2041⟩,Z2983⟩,⟨⟨(R u72 Z288 72),(R Z4277 u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1420,(R (R Z5406 u84 84) u107 107),Z1420,Z1420⟩,⟨Z2285,(R (R Z7545 u64 64) u128 128),Z2285,Z2285⟩,(R Z3100 u128 128)⟩,⟨⟨Z550,Z4663,Z550,Z550⟩,⟨(R u29 Z1569 29),Z6156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2502 49),(R Z7824 u118 118),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3463⟩,⟨⟨Z962,(R (R (R Z4960 u12 12) u76 76) u107 107),Z962,Z962⟩,⟨Z1833,Z6588,Z1833,Z1833⟩,(R u113 Z2719 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4098 u12 12) u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1311,Z5138,Z1311,Z1311⟩,⟨Z2145,(R (R (R Z7030 u64 64) u118 118) u128 128),Z2145,Z2145⟩,Z3000⟩,⟨⟨(R u72 Z331 72),Z4350,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1472 29),(R Z5697 u107 107),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z7622 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6378,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2521 113),Z3564⟩,⟨⟨Z999,(R (R Z4979 u12 12) u76 76),Z999,Z999⟩,⟨Z1856,Z6632,Z1856,Z1856⟩,(R u56 (R u39 Z2795 39) 56),Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4120 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,(R Z5317 u84 84),Z1351,Z1351⟩,⟨Z2177,Z7248,Z2177,Z2177⟩,(R Z3046 u107 107)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4446 u107 107),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1498 93),Z6000,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3319⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4923 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1750,Z6494,Z1750,Z1750⟩,(R Z2574 u118 118),Z3632⟩,⟨⟨(R u93 Z1083 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),(R (R (R Z6688 u64 64) u118 118) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2846 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R (R Z5028 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u39 Z1987 39),Z6830,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2962⟩,⟨⟨Z244,Z4220,Z244,Z244⟩,⟨Z1406,(R Z5375 u84 84),Z1406,Z1406⟩,⟨Z2244,Z7495,Z2244,Z2244⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z507 u76 76),Z4580,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1534 93),Z6088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7786 u64 64) u128 128),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3385⟩,⟨⟨Z928,(R (R (R (R Z4946 u12 12) u76 76) u84 84) u107 107),Z928,Z928⟩,⟨Z1821,Z6560,Z1821,Z1821⟩,(R u56 Z2645 56),Z3706⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4078 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5058,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2067,(R (R Z6868 u64 64) u128 128),Z2067,Z2067⟩,Z2987⟩,⟨⟨Z293,(R Z4306 u84 84),Z293,Z293⟩,⟨Z1428,Z5454,Z1428,Z1428⟩,⟨(R Z2294 u76 76),Z7553,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4672,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u93 Z1590 93),Z6212,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨(R Z985 u84 84),(R (R Z4965 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1837,(R (R Z6600 u64 64) u128 128),Z1837,Z1837⟩,(R u56 Z2737 56),Z3758⟩⟩,⟨⟨⟨Z88,(R (R Z4103 u12 12) u76 76),Z88,Z88⟩,⟨Z1323,(R Z5181 u107 107),Z1323,Z1323⟩,⟨Z2152,Z7085,Z2152,Z2152⟩,Z3009⟩,⟨⟨Z343,Z4364,Z343,Z343⟩,⟨(R u93 Z1485 93),Z5716,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z7691,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211⟩,⟨⟨(R Z745 u16 16),(R (R Z4909 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6400 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2525 49),Z3581⟩,⟨⟨Z1003,(R (R (R Z4985 u12 12) u76 76) u107 107),Z1003,Z1003⟩,⟨Z1860,Z6648,Z1860,Z1860⟩,(R u39 Z2803 39),Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R Z5325 u84 84),Z1356,Z1356⟩,⟨Z2183,Z7258,Z2183,Z2183⟩,(R Z3050 u107 107)⟩,⟨⟨(R u65 Z441 65),Z4468,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),Z6016,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7740 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4927 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z6512,Z1761,Z1761⟩,(R u49 Z2588 49),Z3639⟩,⟨⟨(R u24 Z1098 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1937,(R (R Z6700 u64 64) u128 128),Z1937,Z1937⟩,(R u56 (R u24 Z2853 24) 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4065 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1195 u88 88),(R (R Z5040 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2001 39),Z6839,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2970⟩,⟨⟨(R Z269 u8 8),Z4252,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1410,(R Z5381 u84 84),Z1410,Z1410⟩,⟨Z2250,(R (R Z7521 u64 64) u128 128),Z2250,Z2250⟩,Z3086⟩,⟨⟨(R Z511 u76 76),Z4604,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1555 29),Z6126,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2474 80),(R Z7798 u118 118),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3451⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4951 u12 12) u76 76) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1825,(R (R Z6568 u64 64) u128 128),Z1825,Z1825⟩,Z2662,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4083 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R Z5078 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6882 u64 64) u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2991⟩,⟨⟨(R u39 Z315 39),Z4316,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1440,Z5462,Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R (R Z7565 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4686 u107 107),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z6238,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨Z991,(R (R Z4969 u12 12) u76 76),Z991,Z991⟩,⟨Z1843,Z6608,Z1843,Z1843⟩,(R u56 Z2749 56),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4112 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R Z5205 u84 84),Z1330,Z1330⟩,⟨(R Z2159 u46 46),Z7091,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3021⟩,⟨⟨(R u72 Z383 72),Z4402,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1489 93),Z5964,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3237⟩,⟨⟨Z750,(R (R Z4914 u12 12) u76 76),Z750,Z750⟩,⟨Z1723,Z6416,Z1723,Z1723⟩,(R u49 Z2531 49),Z3591⟩,⟨⟨(R u24 Z1008 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1866,(R Z6656 u118 118),Z1866,Z1866⟩,(R (R Z2834 u103 103) u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5342 u84 84),Z1360,Z1360⟩,⟨Z2187,(R (R Z7271 u64 64) u128 128),Z2187,Z2187⟩,Z3055⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨(R u29 Z1506 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z7748,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4932 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1770 39),Z6528,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2602 113),Z3647⟩,⟨⟨Z1114,(R (R Z5010 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z6742,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u49 Z2895 49),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4050 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z5018 u12 12) u76 76),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1972,Z6793,Z1972,Z1972⟩,Z2946⟩,⟨⟨(R Z164 u8 8),Z4188,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1380,(R Z5353 u84 84),Z1380,Z1380⟩,⟨Z2205,(R (R Z7361 u64 64) u128 128),Z2205,Z2205⟩,Z3066⟩,⟨⟨(R Z483 u12 12),Z4520,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1527 93),Z6052,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R (R Z7765 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3357⟩,⟨⟨Z894,(R (R (R Z4938 u12 12) u76 76) u84 84),Z894,Z894⟩,⟨(R (R Z1813 u103 103) u107 107),Z6540,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u113 Z2613 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4071 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R (R (R Z5046 u12 12) u76 76) u107 107),Z1200,Z1200⟩,⟨(R u39 Z2035 39),Z6848,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2978⟩,⟨⟨(R u72 Z285 72),(R Z4263 u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1415,(R Z5389 u84 84),Z1415,Z1415⟩,⟨Z2279,Z7532,Z2279,Z2279⟩,Z3094⟩,⟨⟨Z530,(R Z4651 u107 107),Z530,Z530⟩,⟨(R u29 Z1566 29),Z6146,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3458⟩,⟨⟨Z957,(R (R Z4956 u12 12) u76 76),Z957,Z957⟩,⟨Z1830,Z6578,Z1830,Z1830⟩,(R (R Z2679 u84 84) u120 120),Z3726⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4094 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),Z5091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2996⟩,⟨⟨(R Z321 u8 8),Z4334,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5588,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2318 109),Z7606,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4726,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6358,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2517 113),Z3505⟩,⟨⟨(R u24 Z996 24),(R (R Z4976 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1852,(R (R Z6626 u64 64) u128 128),Z1852,Z1852⟩,(R u56 (R u39 Z2790 39) 56),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4117 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1347,Z5265,Z1347,Z1347⟩,⟨Z2170,(R (R Z7157 u64 64) u128 128),Z2170,Z2170⟩,Z3034⟩,⟨⟨(R u72 Z392 72),Z4428,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1495 93),Z5988,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z7726 u64 64) u118 118) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3263⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4920 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1736,Z6436,Z1736,Z1736⟩,(R u113 Z2556 113),Z3618⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4996 u12 12) u76 76) u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6676 u118 118),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u56 Z2841 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4055 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1151 24),(R (R Z5024 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1976 u118 118),Z6812,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2958⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4206,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1394,(R Z5363 u84 84),Z1394,Z1394⟩,⟨Z2212,Z7490,Z2212,Z2212⟩,(R Z3073 u64 64)⟩,⟨⟨Z504,Z4555,Z504,Z504⟩,⟨(R u93 Z1531 93),Z6080,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3375⟩,⟨⟨Z908,(R (R (R Z4942 u12 12) u76 76) u84 84),Z908,Z908⟩,⟨Z1818,(R Z6550 u118 118),Z1818,Z1818⟩,(R u113 Z2617 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4075 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5054 u12 12) u76 76),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2042 56),Z6857,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2984⟩,⟨⟨(R u72 Z289 72),(R Z4280 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1422,(R (R Z5407 u84 84) u107 107),Z1422,Z1422⟩,⟨(R (R Z2290 u76 76) u107 107),Z7546,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,(R Z3101 u128 128)⟩,⟨⟨Z555,Z4664,Z555,Z555⟩,⟨(R u93 Z1580 93),(R (R Z6168 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7826 u64 64) u118 118) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨Z979,(R (R Z4961 u12 12) u76 76),Z979,Z979⟩,⟨Z1834,Z6596,Z1834,Z1834⟩,(R u113 Z2720 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4099 u12 12) u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,Z5141,Z1317,Z1317⟩,⟨Z2146,Z7039,Z2146,Z2146⟩,Z3005⟩,⟨⟨(R u72 Z332 72),Z4358,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1473 29),Z5708,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z714,(R (R Z4906 u12 12) u76 76),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6382 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2522,Z3566⟩,⟨⟨(R u24 Z1000 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1857,(R Z6636 u118 118),Z1857,Z1857⟩,(R u56 Z2796 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,(R Z5318 u84 84),Z1353,Z1353⟩,⟨Z2178,Z7249,Z2178,Z2178⟩,Z3047⟩,⟨⟨(R u1 Z408 1),(R Z4447 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z6004,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2381,Z7733,Z2381,Z2381⟩,Z3320⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4924 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1755,Z6496,Z1755,Z1755⟩,Z2575,Z3633⟩,⟨⟨Z1091,(R (R Z5001 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1924,Z6692,Z1924,Z1924⟩,(R u56 (R u24 Z2847 24) 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4062 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1174,(R (R (R Z5036 u12 12) u76 76) u107 107),Z1174,Z1174⟩,⟨(R u39 Z1993 39),Z6832,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2965⟩,⟨⟨Z247,(R Z4232 u107 107),Z247,Z247⟩,⟨Z1407,(R (R Z5376 u84 84) u107 107),Z1407,Z1407⟩,⟨Z2245,(R (R Z7500 u64 64) u128 128),Z2245,Z2245⟩,Z3080⟩,⟨⟨(R Z508 u76 76),Z4584,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1535 93),Z6092,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z7790 u64 64) u118 118) u128 128),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3413⟩,⟨⟨Z929,(R (R (R Z4947 u12 12) u76 76) u84 84),Z929,Z929⟩,⟨Z1822,Z6564,Z1822,Z1822⟩,(R u56 Z2646 56),Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4079 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5071,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u72 Z2069 72),(R (R Z6873 u64 64) u128 128),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2988⟩,⟨⟨Z298,(R Z4308 u84 84),Z298,Z298⟩,⟨Z1431,Z5455,Z1431,Z1431⟩,⟨(R u45 Z2302 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3105⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z4682 u107 107),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1591 93),(R Z6216 u118 118),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7836 u64 64) u118 118) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨(R Z986 u84 84),(R (R Z4966 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,Z6604,Z1838,Z1838⟩,Z2742,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4104 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R Z5193 u84 84),Z1327,Z1327⟩,⟨Z2156,Z7086,Z2156,Z2156⟩,Z3011⟩,⟨⟨(R Z352 u103 103),Z4368,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1486 93),(R Z5840 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z7696 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4910 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6406,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2528 49),Z3582⟩,⟨⟨Z1004,(R (R Z4986 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1861,(R (R Z6650 u64 64) u128 128),Z1861,Z1861⟩,(R u39 Z2807 39),Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R Z5326 u84 84),Z1357,Z1357⟩,⟨Z2184,(R (R Z7264 u64 64) u128 128),Z2184,Z2184⟩,(R Z3051 u107 107)⟩,⟨⟨(R u65 Z446 65),Z4487,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),Z6020,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z7742,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4928 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R Z6516 u118 118),Z1762,Z1762⟩,(R u49 Z2589 49),Z3641⟩,⟨⟨(R u24 Z1107 24),(R (R (R Z5006 u12 12) u76 76) u107 107),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,(R (R Z6708 u64 64) u128 128),Z1940,Z1940⟩,(R u56 (R u24 Z2856 24) 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4066 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1196 u88 88),(R (R Z5041 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2002 39),Z6840,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2972⟩,⟨⟨(R Z270 u8 8),(R Z4254 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1411,(R Z5383 u84 84),Z1411,Z1411⟩,⟨Z2253,Z7522,Z2253,Z2253⟩,Z3087⟩,⟨⟨Z512,Z4612,Z512,Z512⟩,⟨(R u29 Z1556 29),Z6130,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),(R (R Z7802 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3452⟩,⟨⟨(R Z933 u84 84),(R (R Z4952 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1826,Z6570,Z1826,Z1826⟩,Z2668,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4084 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R Z5083 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R (R Z6916 u64 64) u128 128),Z2083,Z2083⟩,Z2992⟩,⟨⟨(R u39 Z316 39),Z4318,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1443,Z5474,Z1443,Z1443⟩,⟨(R u109 Z2314 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4687 u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z6272,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2513 113),Z3496⟩,⟨⟨Z992,(R (R Z4970 u12 12) u76 76),Z992,Z992⟩,⟨Z1845,Z6616,Z1845,Z1845⟩,(R u56 Z2750 56),Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4113 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1335,(R Z5206 u84 84),Z1335,Z1335⟩,⟨(R Z2161 u46 46),Z7092,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3026⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4410,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1490 93),Z5968,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z7712,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4915 u12 12) u76 76) u107 107),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1729,Z6426,Z1729,Z1729⟩,(R u49 Z2532 49),Z3596⟩,⟨⟨Z1009,(R (R Z4991 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1867,Z6660,Z1867,Z1867⟩,(R (R Z2836 u103 103) u120 120),Z3860⟩⟩,⟨⟨⟨Z139,Z4156,Z139,Z139⟩,⟨Z1368,(R Z5343 u84 84),Z1368,Z1368⟩,⟨Z2188,(R (R Z7282 u64 64) u128 128),Z2188,Z2188⟩,Z3056⟩,⟨⟨Z465,Z4510,Z465,Z465⟩,⟨(R u29 Z1507 29),Z6030,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z7751,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4934 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1782 39),(R (R Z6532 u64 64) u128 128),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2603 113),Z3649⟩,⟨⟨Z1127,(R (R Z5011 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1951,Z6754,Z1951,Z1951⟩,(R u49 Z2907 49),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4051 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z5020 u12 12) u76 76),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z1973 u118 118),Z6795,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2950⟩,⟨⟨(R Z165 u12 12),Z4194,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1382,(R (R Z5357 u84 84) u107 107),Z1382,Z1382⟩,⟨Z2209,(R Z7372 u118 118),Z2209,Z2209⟩,Z3067⟩,⟨⟨Z491,Z4527,Z491,Z491⟩,⟨(R u93 Z1528 93),Z6060,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z7767 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3359⟩,⟨⟨Z905,(R (R (R Z4939 u12 12) u76 76) u84 84),Z905,Z905⟩,⟨(R Z1814 u103 103),Z6544,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2614 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4072 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1202 24),(R (R Z5048 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6849,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z2979⟩,⟨⟨(R u72 Z286 72),(R Z4266 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1417,(R Z5401 u84 84),Z1417,Z1417⟩,⟨Z2280,Z7533,Z2280,Z2280⟩,Z3098⟩,⟨⟨Z531,(R Z4652 u107 107),Z531,Z531⟩,⟨(R u29 Z1567 29),Z6148,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3460⟩,⟨⟨Z959,(R (R Z4957 u12 12) u76 76),Z959,Z959⟩,⟨Z1831,Z6580,Z1831,Z1831⟩,(R (R Z2680 u84 84) u120 120),Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4095 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5100,Z1307,Z1307⟩,⟨(R Z2133 u107 107),(R (R Z7015 u64 64) u128 128),(R Z2133 u107 107),(R Z2133 u107 107)⟩,Z2998⟩,⟨⟨(R u72 Z328 72),Z4336,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5598,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2319 109),Z7612,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4732,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1659,Z6362,Z1659,Z1659⟩,(R u113 Z2518 113),Z3506⟩,⟨⟨Z997,(R (R Z4977 u12 12) u76 76),Z997,Z997⟩,⟨Z1854,(R (R Z6627 u64 64) u128 128),Z1854,Z1854⟩,(R u56 Z2792 56),Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4118 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1348,(R Z5302 u107 107),Z1348,Z1348⟩,⟨Z2174,(R Z7210 u118 118),Z2174,Z2174⟩,Z3038⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4443,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1496 93),Z5992,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),(R (R Z7729 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3317⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1737,Z6438,Z1737,Z1737⟩,(R u113 Z2557 113),Z3619⟩,⟨⟨(R u93 Z1077 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z6680 u118 118),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2843 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4056 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1154 24),(R (R Z5026 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1983 39),(R (R Z6817 u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2959⟩,⟨⟨(R u1 Z195 1),Z4215,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,(R Z5372 u84 84),Z1395,Z1395⟩,⟨Z2242,Z7492,Z2242,Z2242⟩,(R Z3075 u64 64)⟩,⟨⟨Z505,Z4556,Z505,Z505⟩,⟨(R u93 Z1532 93),(R Z6082 u118 118),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z7776,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3382⟩,⟨⟨Z926,(R (R (R Z4943 u12 12) u76 76) u84 84),Z926,Z926⟩,⟨Z1819,(R Z6552 u118 118),Z1819,Z1819⟩,Z2642,Z3682⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4076 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5055 u12 12) u76 76),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2044 56),(R (R Z6862 u64 64) u128 128),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2985⟩,⟨⟨Z290,(R Z4288 u84 84),Z290,Z290⟩,⟨Z1424,Z5424,Z1424,Z1424⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7547 u118 118),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3102⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4667,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1581 93),Z6182,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z980,(R (R Z4963 u12 12) u76 76),Z980,Z980⟩,⟨Z1835,(R (R Z6598 u64 64) u128 128),Z1835,Z1835⟩,(R Z2731 u118 118),Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4100 u12 12) u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,(R Z5142 u107 107),Z1321,Z1321⟩,⟨Z2150,Z7082,Z2150,Z2150⟩,Z3006⟩,⟨⟨(R u72 Z334 72),Z4360,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1483 29),Z5710,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z7688,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z722,(R (R Z4907 u12 12) u76 76),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6394,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2523 49),Z3575⟩,⟨⟨(R u24 Z1001 24),(R (R Z4982 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1858,Z6640,Z1858,Z1858⟩,(R u56 (R u39 Z2797 39) 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,(R (R Z5321 u84 84) u107 107),Z1354,Z1354⟩,⟨Z2179,(R (R Z7256 u64 64) u128 128),Z2179,Z2179⟩,(R Z3048 u107 107)⟩,⟨⟨(R u65 Z434 65),(R Z4448 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z6008,Z1500,Z1500⟩,⟨Z2382,Z7734,Z2382,Z2382⟩,Z3323⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4925 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1756,Z6500,Z1756,Z1756⟩,(R u49 Z2578 49),Z3635⟩,⟨⟨Z1095,(R (R Z5002 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1934,Z6696,Z1934,Z1934⟩,(R u56 (R u24 Z2850 24) 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4063 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,(R (R Z5037 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u39 Z1996 39),Z6833,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2968⟩,⟨⟨Z256,Z4248,Z256,Z256⟩,⟨Z1408,(R Z5379 u84 84),Z1408,Z1408⟩,⟨Z2247,Z7513,Z2247,Z2247⟩,Z3081⟩,⟨⟨(R Z509 u76 76),Z4596,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2468 80),(R (R Z7793 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3417⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4949 u12 12) u76 76) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1823,(R (R Z6566 u64 64) u128 128),Z1823,Z1823⟩,(R u56 Z2647 56),Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4080 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5073 u84 84),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u72 Z2071 72),(R (R (R Z6877 u64 64) u118 118) u128 128),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z2989⟩,⟨⟨Z300,(R Z4310 u84 84),Z300,Z300⟩,⟨(R Z1437 u12 12),Z5457,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2303 45),(R (R (R Z7560 u64 64) u118 118) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4683 u107 107),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),Z6220,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7847 u64 64) u118 118) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨Z988,(R (R Z4967 u12 12) u76 76),Z988,Z988⟩,⟨Z1839,Z6606,Z1839,Z1839⟩,(R u56 Z2745 56),Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4110 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1328,(R Z5196 u84 84),Z1328,Z1328⟩,⟨(R Z2157 u46 46),Z7088,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3012⟩,⟨⟨(R u72 Z380 72),Z4374,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1487 93),(R (R Z5950 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z7699,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4911 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6408,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2529 49),Z3585⟩,⟨⟨(R u24 Z1006 24),(R (R Z4988 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1864,(R (R Z6651 u64 64) u128 128),Z1864,Z1864⟩,Z2828,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,(R Z5328 u84 84),Z1358,Z1358⟩,⟨Z2185,Z7265,Z2185,Z2185⟩,Z3052⟩,⟨⟨(R u65 Z447 65),(R Z4490 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z6024,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),(R Z7743 u118 118),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4930 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z6520,Z1763,Z1763⟩,(R u49 Z2590 49),Z3642⟩,⟨⟨(R u24 Z1108 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,(R (R Z6712 u64 64) u128 128),Z1943,Z1943⟩,(R u56 (R u24 Z2859 24) 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5042 u12 12) u76 76) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z6841,Z2030,Z2030⟩,Z2973⟩,⟨⟨(R u72 Z276 72),(R Z4256 u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1412,(R (R Z5384 u84 84) u107 107),Z1412,Z1412⟩,⟨Z2254,Z7524,Z2254,Z2254⟩,Z3088⟩,⟨⟨Z524,Z4615,Z524,Z524⟩,⟨(R u29 Z1557 29),Z6136,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2479 80),(R (R Z7807 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3454⟩,⟨⟨Z934,(R (R Z4953 u12 12) u76 76),Z934,Z934⟩,⟨Z1827,Z6571,Z1827,Z1827⟩,(R Z2675 u120 120),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4086 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),(R Z5085 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R Z6954 u118 118),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2993⟩,⟨⟨(R u39 Z318 39),Z4326,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1446,(R Z5526 u107 107),Z1446,Z1446⟩,⟨(R u109 Z2315 109),Z7582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4688 u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6280,Z1606,Z1606⟩,(R u113 Z2514 113),Z3498⟩,⟨⟨Z993,(R (R Z4972 u12 12) u76 76),Z993,Z993⟩,⟨Z1847,Z6620,Z1847,Z1847⟩,Z2751,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4114 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R Z2162 u46 46),(R (R Z7094 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3029⟩,⟨⟨(R u72 Z386 72),Z4414,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1491 93),Z5974,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z7713 u118 118),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z776,(R (R Z4916 u12 12) u76 76),Z776,Z776⟩,⟨Z1730,Z6428,Z1730,Z1730⟩,(R u113 Z2550 113),Z3613⟩,⟨⟨Z1042,(R (R Z4992 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1868,Z6664,Z1868,Z1868⟩,(R (R Z2837 u103 103) u120 120),Z3861⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,⟨Z1369,(R (R Z5346 u84 84) u107 107),Z1369,Z1369⟩,⟨Z2197,(R (R (R Z7286 u64 64) u118 118) u128 128),Z2197,Z2197⟩,Z3060⟩,⟨⟨Z466,Z4513,Z466,Z466⟩,⟨(R u29 Z1508 29),Z6032,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7753 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4935 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1783 39),Z6536,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2604 113),Z3651⟩,⟨⟨(R Z1142 u88 88),(R (R Z5014 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1961,Z6755,Z1961,Z1961⟩,(R u113 Z2921 113),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4052 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R (R Z5022 u12 12) u76 76),Z1148,Z1148⟩,⟨(R Z1974 u118 118),(R (R Z6805 u64 64) u128 128),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2952⟩,⟨⟨(R u72 Z174 72),Z4196,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1383,(R Z5360 u84 84),Z1383,Z1383⟩,⟨Z2210,(R (R Z7376 u64 64) u128 128),Z2210,Z2210⟩,Z3068⟩,⟨⟨Z495,(R Z4531 u107 107),Z495,Z495⟩,⟨(R u93 Z1529 93),Z6062,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),Z7770,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3372⟩,⟨⟨Z906,(R (R (R Z4940 u12 12) u76 76) u84 84),Z906,Z906⟩,⟨(R Z1815 u107 107),Z6546,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u113 Z2615 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4073 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1203 24),(R (R Z5049 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6850,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z2982⟩,⟨⟨(R u72 Z287 72),(R Z4276 u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1418,(R (R Z5405 u84 84) u107 107),Z1418,Z1418⟩,⟨Z2282,(R (R Z7538 u64 64) u128 128),Z2282,Z2282⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z536 u12 12),Z4656,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),(R Z6150 u118 118),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3462⟩,⟨⟨Z960,(R (R Z4959 u12 12) u76 76),Z960,Z960⟩,⟨Z1832,(R Z6582 u118 118),Z1832,Z1832⟩,(R u49 Z2682 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4096 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1310,Z5136,Z1310,Z1310⟩,⟨Z2136,(R (R Z7021 u64 64) u128 128),Z2136,Z2136⟩,Z2999⟩,⟨⟨(R u72 Z329 72),Z4344,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),Z5653,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4904 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6374,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2519 113),Z3540⟩,⟨⟨Z998,(R (R Z4978 u12 12) u76 76),Z998,Z998⟩,⟨Z1855,(R (R Z6628 u64 64) u128 128),Z1855,Z1855⟩,(R u56 (R u39 Z2793 39) 56),Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4119 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,(R Z5316 u84 84),Z1350,Z1350⟩,⟨Z2176,(R (R Z7247 u64 64) u128 128),Z2176,Z2176⟩,Z3043⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4444,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1497 93),Z5996,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R (R Z7731 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3318⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4922 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1749,(R (R Z6448 u64 64) u128 128),Z1749,Z1749⟩,(R u113 Z2558 113),Z3620⟩,⟨⟨(R u93 Z1082 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 (R u24 Z2844 24) 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1155 24),(R (R Z5027 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1984 39),Z6829,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2961⟩,⟨⟨(R u65 Z221 65),Z4219,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1396,(R Z5373 u84 84),Z1396,Z1396⟩,⟨Z2243,Z7494,Z2243,Z2243⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z506 u76 76),Z4564,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1533 93),(R Z6084 u118 118),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7781 u64 64) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3384⟩,⟨⟨Z927,(R (R (R Z4945 u12 12) u76 76) u84 84),Z927,Z927⟩,⟨Z1820,Z6556,Z1820,Z1820⟩,Z2644,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4077 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1212 24),(R (R Z5056 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2047 56),Z6863,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2986⟩,⟨⟨Z291,(R Z4302 u84 84),Z291,Z291⟩,⟨Z1426,Z5432,Z1426,Z1426⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7551 u64 64) u128 128),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4668,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1583 93),Z6192,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨(R Z984 u84 84),(R (R Z4964 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1836,(R (R Z6599 u64 64) u128 128),Z1836,Z1836⟩,(R u56 Z2736 56),Z3756⟩⟩,⟨⟨⟨Z87,(R (R Z4101 u12 12) u76 76),Z87,Z87⟩,⟨Z1322,Z5146,Z1322,Z1322⟩,⟨Z2151,Z7084,Z2151,Z2151⟩,Z3007⟩,⟨⟨Z340,Z4362,Z340,Z340⟩,⟨(R u93 Z1484 93),Z5715,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z7690,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3209 u118 118)⟩,⟨⟨Z724,(R (R Z4908 u12 12) u76 76),Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6398 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2524 49),Z3579⟩,⟨⟨(R u24 Z1002 24),(R (R Z4984 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1859,Z6644,Z1859,Z1859⟩,(R u39 Z2801 39),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4128 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R Z5322 u84 84),Z1355,Z1355⟩,⟨Z2182,Z7257,Z2182,Z2182⟩,(R Z3049 u107 107)⟩,⟨⟨(R u65 Z440 65),Z4460,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),(R Z6012 u118 118),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z7735,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3324⟩,⟨⟨Z830,(R (R Z4926 u12 12) u76 76),Z830,Z830⟩,⟨Z1759,Z6508,Z1759,Z1759⟩,(R u49 Z2579 49),Z3637⟩,⟨⟨(R u24 Z1096 24),(R (R Z5003 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,(R (R Z6698 u64 64) u128 128),Z1936,Z1936⟩,(R u56 Z2852 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4064 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R (R Z5039 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u39 Z1998 39),(R (R Z6838 u64 64) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2969⟩,⟨⟨Z267,Z4250,Z267,Z267⟩,⟨Z1409,(R Z5380 u84 84),Z1409,Z1409⟩,⟨Z2248,Z7516,Z2248,Z2248⟩,Z3082⟩,⟨⟨Z510,Z4602,Z510,Z510⟩,⟨(R u29 Z1554 29),Z6114,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2470 80),(R (R Z7795 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3424⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4950 u12 12) u76 76) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1824,(R (R Z6567 u64 64) u128 128),Z1824,Z1824⟩,Z2652,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4082 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z5075 u84 84),Z1254,Z1254⟩,⟨(R u72 Z2074 72),(R (R Z6880 u64 64) u128 128),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2990⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨(R Z1439 u12 12),Z5459,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7563 u64 64) u128 128),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4684 u107 107),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7848 u64 64) u118 118) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩,⟨⟨(R u24 Z990 24),(R (R Z4968 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1840,Z6607,Z1840,Z1840⟩,(R u56 Z2748 56),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4111 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1329,(R Z5197 u84 84),Z1329,Z1329⟩,⟨(R Z2158 u46 46),Z7089,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3018⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4378,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1488 93),Z5960,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4912 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,(R u49 Z2530 49),Z3589⟩,⟨⟨(R u24 Z1007 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1865,(R (R Z6652 u64 64) u128 128),Z1865,Z1865⟩,Z2831,Z3852⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R Z5330 u84 84),Z1359,Z1359⟩,⟨Z2186,(R Z7267 u118 118),Z2186,Z2186⟩,Z3054⟩,⟨⟨Z455,(R Z4491 u107 107),Z455,Z455⟩,⟨(R u29 Z1505 29),(R (R Z6026 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7747 u64 64) u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4931 u12 12) u76 76) u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6524,Z1765,Z1765⟩,(R u49 Z2591 49),Z3644⟩,⟨⟨(R u24 Z1111 24),(R (R Z5009 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1945 u46 46),Z6735,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u56 Z2861 56) u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4069 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5044 u12 12) u76 76) u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2032 39),Z6842,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2975⟩,⟨⟨(R u72 Z277 72),(R Z4261 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1413,(R Z5387 u84 84),Z1413,Z1413⟩,⟨Z2259,Z7525,Z2259,Z2259⟩,Z3092⟩,⟨⟨Z525,Z4616,Z525,Z525⟩,⟨(R u29 Z1564 29),Z6138,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u128 128),(R (R (R Z7811 u64 64) u118 118) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3455⟩,⟨⟨Z936,(R (R Z4954 u12 12) u76 76),Z936,Z936⟩,⟨Z1828,Z6572,Z1828,Z1828⟩,(R (R Z2676 u84 84) u120 120),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4087 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),(R Z5086 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,(R (R Z6958 u64 64) u128 128),Z2107,Z2107⟩,Z2994⟩,⟨⟨(R u39 Z319 39),Z4328,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1452,Z5531,Z1452,Z1452⟩,⟨(R u109 Z2316 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4690 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6292 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2515 113),Z3500⟩,⟨⟨(R u24 Z994 24),(R (R (R Z4973 u12 12) u76 76) u107 107),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1849,Z6622,Z1849,Z1849⟩,Z2754,Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4115 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1342,Z5255,Z1342,Z1342⟩,⟨Z2164,Z7101,Z2164,Z2164⟩,Z3030⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4416,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1492 93),Z5978,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R (R Z7717 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4918 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1734,(R Z6430 u118 118),Z1734,Z1734⟩,(R u113 Z2551 113),Z3614⟩,⟨⟨(R u29 Z1044 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1870,Z6668,Z1870,Z1870⟩,(R (R Z2838 u103 103) u120 120),Z3863⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4180,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1370,(R Z5347 u84 84),Z1370,Z1370⟩,⟨Z2198,(R (R Z7291 u64 64) u128 128),Z2198,Z2198⟩,Z3061⟩,⟨⟨Z476,Z4515,Z476,Z476⟩,⟨(R u29 Z1509 29),Z6040,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7758 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4936 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z6538,Z1789,Z1789⟩,(R u113 Z2605 113),Z3653⟩,⟨⟨(R (R Z1143 u88 88) u118 118),(R (R (R Z5015 u12 12) u76 76) u107 107),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1963,Z6756,Z1963,Z1963⟩,(R u113 Z2933 113),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21450 ok21450)
