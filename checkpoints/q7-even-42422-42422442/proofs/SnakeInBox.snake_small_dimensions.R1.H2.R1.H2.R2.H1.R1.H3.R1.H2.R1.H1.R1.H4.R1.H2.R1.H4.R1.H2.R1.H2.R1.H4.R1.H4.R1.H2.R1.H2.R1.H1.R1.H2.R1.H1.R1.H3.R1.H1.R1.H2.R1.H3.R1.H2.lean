import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s20236 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 864774696573861912) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 1130511268542185492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 1153056760509939822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986913385)) (node (node (lf 96217938911371) (lf 112162400469046) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558581) (lf 1130538760896692312) (lf 35737953558581) (lf 35737953558581)) (lf 16980386013) (lf 3211559)) (node (node (lf 13745439023113) (lf 864777995108745246) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 7305649320498383061004) (lf 516151) (lf 516151)) (lf 7986815079) (lf 3219847)) (node (node (lf 11611185285) (lf 1008906378532274230) (lf 11611185285) (lf 11611185285)) (node (lf 7047159881) (lf 135247849455648) (lf 7047159881) (lf 7047159881)) (lf 7449731119) (lf 878301994572759086))) (node (node (node (lf 1409359877) (lf 94568603549726) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 140754334023716) (lf 1466419) (lf 1466419)) (lf 5973401685) (lf 2056427)) (node (node (lf 3288440841) (lf 13422411848) (lf 3288440841) (lf 3288440841)) (node (lf 12953526453) (lf 675621309442588680) (lf 12953526453) (lf 12953526453)) (lf 1843297) (lf 3408193)) (node (node (lf 48932092846089) (lf 7084360466799689891884) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208974138999439392) (lf 1071934784021987342) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15503777959) (lf 13087473688)) (node (node (lf 8486322024707295297670) (lf 131948912230478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 1108004263508508704) (lf 13758980235) (lf 13758980235)) (lf 132507192107241) (lf 1008913531800387648))) (node (node (node (lf 4764803079) (lf 105564659515436) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 129752774836272) (lf 134702591025331) (lf 134702591025331)) (lf 119311307448473) (lf 210014640652350)) (node (node (lf 117108257235091) (lf 16912449614) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 140748628738056) (lf 1548443) (lf 1548443)) (lf 1990885) (lf 3424597)) (node (node (lf 86441664234464075638292494) (lf 819750795464851502) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 140747420729364) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 12885450816)) (node (node (lf 11745452171) (lf 101165472088072) (lf 11745452171) (lf 11745452171)) (node (lf 6510207053) (lf 140749836845104) (lf 6510207053) (lf 6510207053)) (lf 68727329415221) (lf 109961363914776))) (node (node (node (lf 7453250302387237781643) (lf 11677646894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 1130522266879852612) (lf 65424767508503) (lf 65424767508503)) (lf 1827019) (lf 3449251)) (node (node (lf 47832447000599) (lf 8855211861385427648542) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389140541) (lf 1044953867785797640) (lf 8389140541) (lf 8389140541)) (lf 7047258149) (lf 3260771)) (node (node (lf 6509830169) (lf 1135002771931119662) (lf 6509830169) (lf 6509830169)) (node (lf 126457260597442) (lf 140747554947094) (lf 126457260597442) (lf 126457260597442)) (lf 132507057823949) (lf 15033720928)) (node (node (lf 1062944631225090188) (lf 17181138952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 8560262135479863541828) (lf 5839167571) (lf 5839167571)) (lf 1135041812513849524) (lf 9297870665461944008728)))) (node (node (node (node (lf 1597573) (lf 9298023787849274884120) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 140754333892628) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9003002017000365523092) (lf 7986815033)) (node (node (lf 95667109314694) (lf 123157516910646) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543159) (lf 1130538761970434152) (lf 4362543159) (lf 4362543159)) (lf 1826911) (lf 3457327)) (node (node (lf 48930482233367) (lf 9298023791147809767454) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575607) (lf 972854491231944716) (lf 12953575607) (lf 12953575607)) (lf 7986798663) (lf 3441021)) (node (node (lf 99517413499013) (lf 1008911876090347584) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 891820483057057824) (lf 128106595147973) (lf 128106595147973)) (lf 131957436268774) (lf 1080959575597277230))) (node (node (node (lf 2483200005) (lf 105563719991326) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 1130511269750145062) (lf 12148170899) (lf 12148170899)) (lf 53332287348761) (lf 1711436585662906428)) (node (node (lf 401421) (lf 131954818023496) (lf 401421) (lf 401421)) (node (lf 864792845495992472) (lf 140747420631048) (lf 864792845495992472) (lf 864792845495992472)) (lf 12986944728738600517664) (lf 3522881)) (node (node (lf 119307280507029) (lf 819749695953223724) (lf 119307280507029) (lf 119307280507029)) (node (lf 1153027620231151800) (lf 7969885230639977381902) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132506789404873) (lf 10940039198)) (node (node (lf 15637880997) (lf 85221546491912) (lf 15637880997) (lf 15637880997)) (node (lf 130305886822541) (lf 140753326932000) (lf 130305886822541) (lf 130305886822541)) (lf 132507124990184) (lf 131954482479182))) (node (node (node (lf 4765048839) (lf 116559775957036) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 135250333057072) (lf 134702591025301) (lf 134702591025301)) (lf 123159866572952) (lf 141304224686305)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564827) (lf 134148203610120) (lf 1564827) (lf 1564827)) (lf 1990887) (lf 3490135)) (node (node (lf 122606218043535) (lf 7822284274044454305838) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115943859833552900) (lf 7969822183543728963604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68726792478765) (lf 13690830915)) (node (node (lf 59926672416811) (lf 108862053597192) (lf 59926672416811) (lf 59926672416811)) (node (lf 647241) (lf 1071975465952673840) (lf 647241) (lf 647241)) (lf 7852433461) (lf 10201251864))) (node (node (node (lf 94567463469188) (lf 100067638165556) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107859607) (lf 1130537660042870852) (lf 101717107859607) (lf 101717107859607)) (lf 1728667) (lf 3326217)) (node (node (lf 87421443301511) (lf 7527055295275178770462) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 140753058463752) (lf 12953559221) (lf 12953559221)) (lf 6778560549) (lf 3211631)) (node (node (lf 319523) (lf 8265006135112823734324) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9076770944255903072278) (lf 1646665) (lf 1646665)) (lf 132507057627309) (lf 16107044931)) (node (node (lf 1433647) (lf 85221546786828) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8560262136579375169606) (lf 1744981) (lf 1744981)) (lf 974963) (lf 7084333434206809341976)))) (node (node (node (node (lf 1597575) (lf 8855355973274968883224) (lf 1597575) (lf 1597575)) (node (lf 62125695688749) (lf 16844718112) (lf 62125695688749) (lf 62125695688749)) (lf 65426915254295) (lf 7852466233)) (node (node (lf 122893) (lf 112163071557696) (lf 122893) (lf 122893)) (node (lf 3825639449) (lf 140754334695542) (lf 3825639449) (lf 3825639449)) (lf 6510338079) (lf 3359031)) (node (node (lf 31338296188949) (lf 1008893184392675358) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819292319) (lf 8707836057283482812428) (lf 12819292319) (lf 12819292319)) (lf 16577798375) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 9298113881832055013440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746303684) (lf 140750642249760) (lf 118760746303684) (lf 118760746303684)) (lf 131407344877742) (lf 107214464008244))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 138001057775664) (lf 16308920467) (lf 16308920467)) (lf 6510288981) (lf 141304224719069)) (node (node (lf 401441) (lf 13690912844) (lf 401441) (lf 401441)) (node (lf 516147) (lf 140747554865160) (lf 516147) (lf 516147)) (lf 123709958095064) (lf 3293509)) (node (node (lf 118757524684948) (lf 8265060173910305767468) (lf 118757524684948) (lf 118757524684948)) (node (lf 565315) (lf 1153052356020912142) (lf 565315) (lf 565315)) (lf 16175145189) (lf 13087637548)) (node (node (lf 127555698213028) (lf 85222217662472) (lf 127555698213028) (lf 127555698213028)) (node (lf 1062962225558880396) (lf 972867685371478052) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986913395) (lf 131954482479190))) (node (node (node (lf 11208417415) (lf 138550008840236) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759956) (lf 1130512370469748792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778267) (lf 141304157569248)) (node (node (lf 954862087250813074) (lf 131956428636256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2056371) (lf 972885277557686280) (lf 2056371) (lf 2056371)) (lf 1925315) (lf 3318163)) (node (node (lf 999903581552459918) (lf 900815588220796974) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412634141899923931268) (lf 1153029266679037972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792429645) (lf 639043)) (node (node (lf 59926403915789) (lf 138004279394312) (lf 59926403915789) (lf 59926403915789)) (node (lf 630857) (lf 140753998102576) (lf 630857) (lf 630857)) (lf 139104664576181) (lf 6346391613663047041048))) (node (node (node (lf 918828891447050372) (lf 12080234548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 1130531063107223622) (lf 135801968320663) (lf 135801968320663)) (lf 6510321749) (lf 3440927)) (node (node (lf 100615985488007) (lf 8264925058224903012382) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 140753998102536) (lf 16980091061) (lf 16980091061)) (lf 15638241445) (lf 3482023)) (node (node (lf 1368227) (lf 8265006136212335362102) (lf 1368227) (lf 1368227)) (node (lf 5973286983) (lf 1153056754604359702) (lf 5973286983) (lf 5973286983)) (lf 9298240007368016167084) (lf 16913031292)) (node (node (lf 61026184060943) (lf 85221680873486) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632900) (lf 1153049061244076102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986798679) (lf 783709903817916440)))) (node (node (node (node (lf 1335443) (lf 1080947480969461784) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 90170355744804) (lf 4362477613) (lf 4362477613)) (lf 103367511432038939215151126) (lf 1693418338057388088)) (node (node (lf 3288604687) (lf 123158187999296) (lf 3288604687) (lf 3288604687)) (node (lf 101717107974297) (lf 78067473170440) (lf 101717107974297) (lf 101717107974297)) (lf 778319) (lf 3440955)) (node (node (lf 48932092846101) (lf 8855446048566051340318) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568176) (lf 9076473702282449567758) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911047) (lf 3473791)) (node (node (lf 12282290311) (lf 1008916274136858696) (lf 12282290311) (lf 12282290311)) (node (lf 127557845983428) (lf 1107994367903711264) (lf 127557845983428) (lf 127557845983428)) (lf 62129856913457) (lf 900827140072210486))) (node (node (node (lf 13221798021) (lf 138549069316126) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 138001997414448) (lf 64324987297813) (lf 64324987297813)) (lf 6510288921) (lf 9445872513900345000124)) (node (node (lf 7748434236364146507923) (lf 14227767374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455200006170) (lf 108856349032456) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 140752589652184) (lf 3342663)) (node (node (lf 1302683) (lf 8855446056262632734764) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 1153003977911222292) (lf 1614019) (lf 1614019)) (lf 7449976939) (lf 13087703092)) (node (node (lf 3154485291) (lf 91269867290632) (lf 3154485291) (lf 3154485291)) (node (lf 5302181903) (lf 1153049059096592422) (lf 5302181903) (lf 5302181903)) (lf 16577880275) (lf 95667712540696))) (node (node (node (lf 9740205143286557491204) (lf 109962840309806) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 1130537659237564472) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 141303352131776)) (node (node (lf 1237015) (lf 7084324430306089467934) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 972886377069330440) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8929278100447367282850) (lf 3514795)) (node (node (lf 4362346527) (lf 954858784151945262) (lf 4362346527) (lf 4362346527)) (node (lf 47834058006599) (lf 891795194289324054) (lf 47834058006599) (lf 47834058006599)) (lf 139104127639757) (lf 14228676692)) (node (node (lf 103915460010125) (lf 134150821412872) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096329) (lf 7969885260326791331908) (lf 7584096329) (lf 7584096329)) (lf 139104664330421) (lf 711652309242986520))) (node (node (node (lf 3154370575) (lf 131953475846196) (lf 3154370575) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 1130538759688732742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369941) (lf 3195173)) (node (node (lf 819742003801809030) (lf 9297969747952281223198) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4362592287) (lf 76969035431948) (lf 4362592287) (lf 4362592287)) (lf 16443547845) (lf 3424633)) (node (node (lf 10773348923200854310916) (lf 9298059833138968330294) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286981) (lf 972868784883023904) (lf 5973286981) (lf 5973286981)) (lf 1957999) (lf 1080971123556745246)) (node (node (lf 91277957943850287122169894) (lf 1130485979774369812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704738771141) (lf 1153056759033544792) (lf 134704738771141) (lf 134704738771141)) (lf 16577872054) (lf 7822239225953552613400))))) (node (node (node (node (node (lf 1138821) (lf 7822284261949826400280) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 1130531059751780372) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8117540287063797563540) (lf 7986913369)) (node (node (lf 96217938911367) (lf 12214452278) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772813337) (lf 140751985139800) (lf 31339772813337) (lf 31339772813337)) (lf 14832804045) (lf 3309863)) (node (node (lf 31337759301653) (lf 7822284265248361283614) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 7969732107153134878732) (lf 4228243487) (lf 4228243487)) (lf 7047274567) (lf 3375485)) (node (node (lf 15369347237) (lf 8855446061760190873654) (lf 15369347237) (lf 15369347237)) (node (lf 5973286921) (lf 17180262432) (lf 5973286921) (lf 5973286921)) (lf 110620845065368920025317422) (lf 900827139535339566))) (node (node (node (lf 2483101701) (lf 95668115193886) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 91269867372582) (lf 3691421747) (lf 3691421747)) (lf 48934106603545) (lf 2072701)) (node (node (lf 106505) (lf 116561655005256) (lf 106505) (lf 106505)) (node (lf 106115288703129) (lf 81366008102920) (lf 106115288703129) (lf 106115288703129)) (lf 6510321753) (lf 3440961)) (node (node (lf 84628054252200188107210772) (lf 810742496698466348) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 141300197744825) (lf 140747018076174) (lf 141300197744825) (lf 141300197744825)) (lf 1908841) (lf 83568655622168)) (node (node (lf 12416508069) (lf 138546787303502) (lf 12416508069) (lf 12416508069)) (node (lf 1053954476615417994) (lf 140751984590880) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 141303419363565) (lf 1080969471201927232))) (node (node (node (lf 2617368583) (lf 109962706092076) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 138004547862576) (lf 134702322573477) (lf 134702322573477)) (lf 123709622395033) (lf 210014640521278)) (node (node (lf 117110136283283) (lf 14227783764) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056381) (lf 101158828245000) (lf 2056381) (lf 2056381)) (lf 1876163) (lf 3359063)) (node (node (lf 86441664369572614550798358) (lf 8264961095818015064110) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97926090784102505085681668) (lf 9002749779680795328532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9224444023324234301610) (lf 13087801408)) (node (node (lf 15772016811) (lf 138001057775624) (lf 15772016811) (lf 15772016811)) (node (lf 7583948877) (lf 972886377069330480) (lf 7583948877) (lf 7583948877)) (lf 8389566565) (lf 112160387203096))) (node (node (node (lf 5167751181) (lf 123156980039726) (lf 5167751181) (lf 5167751181)) (node (lf 65424633159703) (lf 1044942876092203076) (lf 65424633159703) (lf 65424633159703)) (lf 2056415) (lf 3547567)) (node (node (lf 47832447049751) (lf 9297933719155262193694) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 1108004263508508680) (lf 4094074925) (lf 4094074925)) (lf 7315693637) (lf 3178857)) (node (node (lf 53330676293657) (lf 8855446057362144362542) (lf 53330676293657) (lf 53330676293657)) (node (lf 109964519030918) (lf 1107967979624464406) (lf 109964519030918) (lf 109964519030918)) (lf 132507057823917) (lf 15033172035)) (node (node (lf 1062952877763674252) (lf 17181925384) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 9076843027138708570180) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292) (lf 7084324427007554584600)))) (node (node (node (node (lf 1138823) (lf 900803493592891416) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 85222217875478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002018649834291348) (lf 7986683961)) (node (node (lf 95668115988618) (lf 131953610063926) (lf 95668115988618) (lf 95668115988618)) (node (lf 3825655833) (lf 1130534364192292972) (lf 3825655833) (lf 3825655833)) (lf 6510338135) (lf 3277107)) (node (node (lf 31337759301641) (lf 900806792127774750) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 1107962482066325516) (lf 12953575599) (lf 12953575599)) (lf 7986798631) (lf 3473789)) (node (node (lf 125906229502117) (lf 1080969471202017344) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 972885277557686304) (lf 128107668906183) (lf 128107668906183)) (lf 1080995317913796782) (lf 1080971124630487086))) (node (node (node (lf 4630683653) (lf 109961766567966) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 1130512369261789222) (lf 16308936883) (lf 16308936883)) (lf 5973401673) (lf 1711436585126035516)) (node (node (lf 3288604681) (lf 138551887888456) (lf 3288604681) (lf 3288604681)) (node (lf 516157) (lf 82465519747080) (lf 516157) (lf 516157)) (lf 141302345490649) (lf 3547567)) (node (node (lf 119309428007063) (lf 8264961094718503436332) (lf 119309428007063) (lf 119309428007063)) (node (lf 140750441922748) (lf 9076689875064563744782) (lf 140750441922748) (lf 140750441922748)) (lf 16175145191) (lf 10603749406)) (node (node (lf 12349391012) (lf 85221680726024) (lf 12349391012) (lf 12349391012)) (node (lf 130306960629901) (lf 140753461166112) (lf 130306960629901) (lf 130306960629901)) (lf 140753663541484) (lf 116554004594755))) (node (node (node (lf 10134610055) (lf 11543429164) (lf 10134610055) (lf 10134610055)) (node (lf 134702322458773) (lf 138005219033136) (lf 134702322458773) (lf 134702322458773)) (lf 778333) (lf 141304224686273)) (node (node (lf 117110136283269) (lf 15033172054) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 135247849455624) (lf 2056383) (lf 2056383)) (lf 1892547) (lf 3359067)) (node (node (lf 855771350710796430) (lf 864786791738638382) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747322053) (lf 9002839851673342902292) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930637) (lf 13691805772)) (node (node (lf 26941055082509) (lf 138001997414408) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096335) (lf 140751984590896) (lf 7584096335) (lf 7584096335)) (lf 68727329300533) (lf 123155503644696))) (node (node (node (lf 112159649513604) (lf 105565196386356) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669463) (lf 1130538759554515012) (lf 135802102669463) (lf 135802102669463)) (lf 2056395) (lf 3375385)) (node (node (lf 100615985504407) (lf 783713201815928862) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559213) (lf 1108015258624950280) (lf 12953559213) (lf 12953559213)) (lf 15906709733) (lf 3244399)) (node (node (lf 352291) (lf 9298023803242437673012) (lf 352291) (lf 352291)) (node (lf 4899528773) (lf 1153040261929697302) (lf 4899528773) (lf 4899528773)) (lf 130307497500845) (lf 16107724912)) (node (node (lf 26941189349391) (lf 1130504670935449612) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327403610181) (lf 9076770970644182138950) (lf 64327403610181) (lf 64327403610181)) (lf 974935) (lf 7379481339386699038744)))) (node (node (node (node (lf 1204363) (lf 954846689524039704) (lf 1204363) (lf 1204363)) (node (lf 4362477615) (lf 118757658394656) (lf 4362477615) (lf 4362477615)) (lf 65426780905495) (lf 7047159865)) (node (node (lf 2214715401) (lf 12885540928) (lf 2214715401) (lf 2214715401)) (node (lf 4362543129) (lf 76967961526280) (lf 4362543129) (lf 4362543129)) (lf 6376054863) (lf 3424567)) (node (node (lf 48930482233365) (lf 1080950779504345118) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819226783) (lf 7305586271203111387150) (lf 12819226783) (lf 12819226783)) (lf 15638257863) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 1008911876090413120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127556839325892) (lf 972886377069330464) (lf 127556839325892) (lf 127556839325892)) (lf 1974385) (lf 1080962874132160564))) (node (node (node (lf 13221601413) (lf 10603905054) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 107762541953072) (lf 1482805) (lf 1482805)) (lf 53332287332377) (lf 139104127525053)) (node (node (lf 10134659219) (lf 123158993305676) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 3221487624) (lf 516139) (lf 516139)) (lf 1153045214564942040) (lf 3342661)) (node (node (lf 118759605084310) (lf 94563771990060) (lf 118759605084310) (lf 118759605084310)) (node (lf 581699) (lf 1153056754067488782) (lf 581699) (lf 581699)) (lf 15638241481) (lf 11678277678)) (node (node (lf 15570763942) (lf 137998775795720) (lf 15570763942) (lf 15570763942)) (node (lf 1062970472097464460) (lf 8707755005684329529380) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577896691) (lf 1135039060579942512))) (node (node (node (lf 13355901063) (lf 98967723868206) (lf 13355901063) (lf 13355901063)) (node (lf 9002839869819446395028) (lf 1130522266074546232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12765570287955020955674) (lf 141304157569216)) (node (node (lf 7822230218758660702340) (lf 138553498501216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1400987) (lf 1044942872669356040) (lf 1400987) (lf 1400987)) (lf 1925283) (lf 3375457)) (node (node (lf 2214846489) (lf 8265042160611307880494) (lf 2214846489) (lf 2214846489)) (node (lf 8412670170696942895236) (lf 1153049057888632852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68726792233005) (lf 1597518)) (node (node (lf 90673421238059478307651620) (lf 129752774836232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7584096333) (lf 1153029269094957112) (lf 7584096333) (lf 7584096333)) (lf 134706483601589) (lf 6420178589958019465240))) (node (node (node (lf 112161729912964) (lf 116560312827956) (lf 112161729912964) (lf 112161729912964)) (node (lf 7010591510958326464662) (lf 1130533262130511942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321741) (lf 3473695)) (node (node (lf 711652314142883974) (lf 8855220868584682405918) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16980091053) (lf 639588115048153100) (lf 16980091053) (lf 16980091053)) (lf 16443613413) (lf 3252619)) (node (node (lf 1400995) (lf 900819986267308086) (lf 1400995) (lf 1400995)) (node (lf 7047028807) (lf 90163174998048) (lf 7047028807) (lf 7047028807)) (lf 9298240007368015970476) (lf 86866653634590)) (node (node (lf 61026049810471) (lf 137998239006734) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 1153052359779008582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986667575) (lf 8855220865286147522584)))) (node (node (node (node (lf 1597587) (lf 1134990677303214104) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 882795697320525860) (lf 62126769446957) (lf 62126769446957)) (lf 103367511432038939215052822) (lf 1693417238545760312)) (node (node (lf 270351) (lf 131954281152576) (lf 270351) (lf 270351)) (node (lf 12953526455) (lf 891790796242665480) (lf 12953526455) (lf 12953526455)) (lf 6375989279) (lf 3522875)) (node (node (lf 31338296188937) (lf 7084333445201925619756) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806208975238779568160) (lf 78068547059726) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040911015) (lf 3506559)) (node (node (lf 15503646887) (lf 1080973869248528456) (lf 15503646887) (lf 15503646887)) (node (lf 5302231115) (lf 1044953867785797664) (lf 5302231115) (lf 5302231115)) (lf 7584210993) (lf 107214598225974))) (node (node (node (lf 882795696851353733) (lf 95669054717996) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 93091568025198314593337380) (lf 118757658394672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5973286937) (lf 9445872513899808129212)) (node (node (lf 1220629) (lf 704590) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 118753161641992) (lf 1564861) (lf 1564861)) (lf 106994141370981130044981282) (lf 3293515)) (node (node (lf 1269907) (lf 8264952088618760306734) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 828743699054985236) (lf 1630403) (lf 1630403)) (lf 7449960523) (lf 12215148598)) (node (node (lf 11745468587) (lf 137999849668616) (lf 11745468587) (lf 11745468587)) (node (lf 7449731087) (lf 1153056755678101542) (lf 7449731087) (lf 7449731087)) (lf 16577880243) (lf 98966247473176))) (node (node (node (lf 9597722763) (lf 112161863598126) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796951) (lf 1130538758749208632) (lf 31339772796951) (lf 31339772796951)) (lf 2056413) (lf 1157563658807279808)) (node (node (lf 17044108140563) (lf 7822194193255813709854) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548349) (lf 1044943972181000200) (lf 1548349) (lf 1548349)) (lf 7315726437) (lf 3539297)) (node (node (lf 6509830175) (lf 95663283617838) (lf 6509830175) (lf 6509830175)) (node (lf 98531217785703672605851654) (lf 972859988789952534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127639725) (lf 1335382)) (node (node (lf 130303739076749) (lf 138005084798984) (lf 130303739076749) (lf 130303739076749)) (node (lf 794697) (lf 8560181070686570725444) (lf 794697) (lf 794697)) (lf 134705544077493) (lf 7822131139562495524888))) (node (node (node (lf 5301854223) (lf 138550545711156) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651826838) (lf 140750777180230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 3309861)) (node (node (lf 819742003734659206) (lf 7379517371482252951582) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532543) (lf 828739301008474124) (lf 532543) (lf 532543)) (lf 16443547813) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 8265060179407863906358) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028805) (lf 101158828245024) (lf 7047028805) (lf 7047028805)) (lf 7584211023) (lf 918841537910636588)) (node (node (lf 91277957943850287122169870) (lf 738675560972320788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307415701) (lf 1153052362060709992) (lf 119311307415701) (lf 119311307415701)) (lf 135805928259766) (lf 8264961083723387158552))))) (node (node (node (node (node (lf 1204357) (lf 8265006119719660945432) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 1130538756333289492) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9003002018649834406036) (lf 7986913337)) (node (node (lf 783713206178758790) (lf 116560447045686) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 1130533264412213352) (lf 3825655861) (lf 3825655861)) (lf 16980353237) (lf 3326247)) (node (node (lf 48929945346069) (lf 8265006123018195828766) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 828739301008605196) (lf 516143) (lf 516143)) (lf 7047274535) (lf 3391869)) (node (node (lf 12148056197) (lf 9298167919530025418806) (lf 12148056197) (lf 12148056197)) (node (lf 7047028745) (lf 972878680487821344) (lf 7047028745) (lf 7047028745)) (lf 132507192090799) (lf 1008913530592428078))) (node (node (node (lf 4630585349) (lf 98966650126366) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 137999849750566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53332287348809) (lf 1711436585663037532)) (node (node (lf 3288604685) (lf 13422477384) (lf 3288604685) (lf 3288604685)) (node (lf 12416622745) (lf 828743699054886920) (lf 12416622745) (lf 12416622745)) (lf 6510321697) (lf 3473729)) (node (node (lf 84628054252200188107210760) (lf 8264952087519248678956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115624304824) (lf 1071934784022118414) (lf 106115624304824) (lf 106115624304824)) (lf 7584161865) (lf 1008913529116033048)) (node (node (lf 15637733541) (lf 1080987063388209230) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 1099005860212703264) (lf 1679437) (lf 1679437)) (lf 141303419363561) (lf 1080976073842098252))) (node (node (node (lf 2617434119) (lf 112161729380396) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 138004682096688) (lf 101716973625493) (lf 101716973625493)) (lf 123159866671256) (lf 210014103650366)) (node (node (lf 99516071190661) (lf 123159530176596) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564851) (lf 108856349163528) (lf 1564851) (lf 1564851)) (lf 1876131) (lf 3408215)) (node (node (lf 86441664369572614550798350) (lf 7527136368864564609070) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 97926681079912863791333380) (lf 1153011674492731412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 13422362691)) (node (node (lf 8633859947400709554314) (lf 107762541953032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 647245) (lf 1062958370958917680) (lf 647245) (lf 647245)) (lf 8389566549) (lf 10201186328))) (node (node (node (lf 112711552835723) (lf 131953073193006) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 1130531062973005892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1826971) (lf 3178761)) (node (node (lf 87421443301523) (lf 6715398556030482104350) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 140751984590856) (lf 8389107765) (lf 8389107765)) (lf 7852564549) (lf 3211625)) (node (node (lf 6510092321) (lf 8264961099116549947444) (lf 6510092321) (lf 6510092321)) (node (lf 1035937878814244998) (lf 9076626829067826954262) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104396091597) (lf 15033983072)) (node (node (lf 8707709974640019669132) (lf 698136016963354636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1153049061109858372) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428) (lf 8264916047727113371672)))) (node (node (node (node (lf 1204359) (lf 900803494129762328) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 1130511268676403222) (lf 35737416622125) (lf 35737416622125)) (lf 65426915254343) (lf 7852597337)) (node (node (lf 95668115988614) (lf 138550679928886) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737953542169) (lf 1130538762373087342) (lf 35737953542169) (lf 35737953542169)) (lf 6510338127) (lf 3375413)) (node (node (lf 48929945346057) (lf 900806792664645662) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 9076626823570268815372) (lf 12953575583) (lf 12953575583)) (lf 6912794663) (lf 3506557)) (node (node (lf 8412526040113556504708) (lf 954868679890862144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 1044942872669356064) (lf 128107668906181) (lf 128107668906181)) (lf 131957436268718) (lf 954862087988478004))) (node (node (node (lf 4630814725) (lf 112160789856286) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 1130538757541249062) (lf 12282388627) (lf 12282388627)) (lf 48934106505241) (lf 14020088509751603462204)) (node (node (lf 270345) (lf 13690847308) (lf 270345) (lf 270345)) (node (lf 499763) (lf 972859988789870600) (lf 499763) (lf 499763)) (lf 141302345474265) (lf 3178821)) (node (node (lf 119309428007061) (lf 8265006130714777223212) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922744) (lf 9076770939857856561166) (lf 140750441922744) (lf 140750441922744)) (lf 15638257865) (lf 13087522846)) (node (node (lf 127555698213028) (lf 85222083428360) (lf 127555698213028) (lf 127555698213028)) (node (lf 1062970472097464516) (lf 140753863868448) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140753663541480) (lf 1008922875703066708))) (node (node (node (lf 11208351879) (lf 123156845821996) (lf 11208351879) (lf 11208351879)) (node (lf 6936804533563976614036) (lf 17181925424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 761939) (lf 141304224555201)) (node (node (lf 810731505810817156) (lf 16107044950) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466539) (lf 972878680487821320) (lf 1466539) (lf 1466539)) (lf 1892515) (lf 3391835)) (node (node (lf 999886538786652302) (lf 8265006131814288850990) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 112713432342661) (lf 9076626827968315326484) (lf 112713432342661) (lf 112713432342661)) (lf 68727060930605) (lf 639011)) (node (node (lf 59926672416805) (lf 118757658394632) (lf 59926672416805) (lf 59926672416805)) (node (lf 794703) (lf 1108016358136594480) (lf 794703) (lf 794703)) (lf 68727329169461) (lf 131951596797976))) (node (node (node (lf 918828891447050372) (lf 109963242962996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 140750642962500) (lf 135801968418983) (lf 135801968418983)) (lf 9224371956932425629850) (lf 3359007)) (node (node (lf 100615582834823) (lf 7822203200455068467230) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980123837) (lf 140753461166088) (lf 16980123837) (lf 16980123837)) (lf 16443580645) (lf 3285391)) (node (node (lf 417827) (lf 1008905279020580916) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 1153049058022850582) (lf 57729259987013) (lf 57729259987013)) (lf 139104127393965) (lf 16912769148)) (node (node (lf 26941189316623) (lf 1130511268005314572) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972254741) (lf 1153040265150922822) (lf 48933972254741) (lf 48933972254741)) (lf 974903) (lf 783709903281045528)))) (node (node (node (node (lf 1335435) (lf 83568655712280) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 17181138976) (lf 62126769446959) (lf 62126769446959)) (lf 103367511432038939215151174) (lf 1693418338862825528)) (node (node (lf 3288457225) (lf 116561118134336) (lf 3288457225) (lf 3288457225)) (node (lf 106115288719541) (lf 76969035268104) (lf 106115288719541) (lf 106115288719541)) (lf 778327) (lf 3359035)) (node (node (lf 31337759285257) (lf 954849988193189918) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 7969669057857863204878) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 3408255)) (node (node (lf 12282355879) (lf 8855446067257749012544) (lf 12282355879) (lf 12282355879)) (node (lf 1044953874296258756) (lf 1044943972181000224) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7584211053) (lf 1135006073083625524))) (node (node (node (lf 11074183301) (lf 123155906297886) (lf 11074183301) (lf 11074183301)) (node (lf 31339638464533) (lf 138001863180336) (lf 31339638464533) (lf 31339638464533)) (lf 5973385241) (lf 9445872513900345131228)) (node (node (lf 12013723795) (lf 131955086458956) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 101158828113928) (lf 516123) (lf 516123)) (lf 140752589668572) (lf 3162439)) (node (node (lf 118759605084308) (lf 1008900880974069804) (lf 118759605084308) (lf 118759605084308)) (node (lf 614467) (lf 675621310113693716) (lf 614467) (lf 614467)) (lf 16175145161) (lf 13087653934)) (node (node (lf 15570763940) (lf 10402136072) (lf 15570763940) (lf 15570763940)) (node (lf 1062970472097415308) (lf 8707836070477622345764) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662547) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 100067235512366) (lf 13356032135) (lf 13356032135)) (node (lf 9002857884217955877012) (lf 1130531062167699512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 141304157438144)) (node (node (lf 954862087049461892) (lf 138554572243056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 1107993268392067080) (lf 2056363) (lf 2056363)) (lf 1990851) (lf 3408225)) (node (node (lf 35736342749209) (lf 8855337970971087274030) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172895966150788) (lf 1153051256911921172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507057873101) (lf 14228414548)) (node (node (lf 90673421238059478307651596) (lf 130852286480392) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 794701) (lf 9076897063737167347768) (lf 794701) (lf 794701)) (lf 139104664461525) (lf 6715326495137909162008))) (node (node (node (lf 1171471) (lf 12080300084) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1130534361642156102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389402717) (lf 3490079)) (node (node (lf 819742003801809042) (lf 9297942726354516951070) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4362592311) (lf 639588116121894924) (lf 4362592311) (lf 4362592311)) (lf 15906676933) (lf 3375481)) (node (node (lf 1466531) (lf 900819986804178998) (lf 1466531) (lf 1466531)) (node (lf 4899528713) (lf 1071946878649925664) (lf 4899528713) (lf 4899528713)) (lf 9298226494919463764140) (lf 1080953531370700830)) (node (node (lf 61026049777679) (lf 85221681004558) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530389) (lf 1153056757825585222) (lf 119311307530389) (lf 119311307530389)) (lf 16577872102) (lf 8264952076524132401176)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298113859841822457880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703085) (lf 972867689868099620) (lf 7583703085) (lf 7583703085)) (lf 1777753) (lf 2072827)) (node (node (lf 401423) (lf 138551351017536) (lf 401423) (lf 401423)) (node (lf 106115288719513) (lf 972855590743293960) (lf 106115288719513) (lf 106115288719513)) (lf 778271) (lf 3350935)) (node (node (lf 48930482233353) (lf 783720898397323308) (lf 48930482233353) (lf 48930482233353)) (node (lf 11806208975238779502624) (lf 891790796242812942) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16577781959) (lf 3539327)) (node (node (lf 100617059360903) (lf 1135017065582280776) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 1071975465952673824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129722695729) (lf 1080963973643788342))) (node (node (node (lf 1105927) (lf 98967589650476) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 127553751547952) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123709622493385) (lf 9335178535360133824700)) (node (node (lf 46732801155093) (lf 15033172046) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 127550328406024) (lf 1548467) (lf 1548467)) (lf 1892581) (lf 3375445)) (node (node (lf 1269899) (lf 7379517380278345973806) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 972858889278324756) (lf 1663171) (lf 1663171)) (lf 16040960235) (lf 13087719478)) (node (node (lf 11611234443) (lf 10402267144) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 1071957873766367280) (lf 61028197523471) (lf 61028197523471)) (lf 9224480056519836713138) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 11677581358) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 140754334187576) (lf 31339772698647) (lf 31339772698647)) (lf 1810587) (lf 3350935)) (node (node (lf 30238650343447) (lf 774706003098042398) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575925) (lf 1107994367903711240) (lf 4362575925) (lf 4362575925)) (lf 7852597349) (lf 3195235)) (node (node (lf 53330676293663) (lf 1008901980485697582) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821732469624815622) (lf 1071939182068498454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130307900154029) (lf 704579)) (node (node (lf 846771849111306380) (lf 135250333057032) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 925769) (lf 9076689904751377694788) (lf 925769) (lf 925769)) (lf 1135041812513980628) (lf 8264852997332330070040))) (node (node (node (lf 5301985295) (lf 105565330604086) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 140754334302278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3326245)) (node (node (lf 1253401) (lf 8264961087021922041886) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 1098955282677235724) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 3539321)) (node (node (lf 88255274414894044026257412) (lf 954863182198456374) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899512329) (lf 118753161773088) (lf 4899512329) (lf 4899512329)) (lf 7584210991) (lf 1080971124496269356)) (node (node (lf 91277957943850287122137102) (lf 85222083657748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771093) (lf 1153056760107286632) (lf 134704738771093) (lf 134704738771093)) (lf 16577773750) (lf 9297978751853001097240))))) (node (node (node (node (node (lf 1335429) (lf 8855301930079440338968) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 140747891441684) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9002984002601856041108) (lf 7986815065)) (node (node (lf 86871016292486) (lf 12214517814) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558553) (lf 1130537662458789992) (lf 35737953558553) (lf 35737953558553)) (lf 16980353229) (lf 3457325)) (node (node (lf 18143619768329) (lf 8855301933377975222302) (lf 18143619768329) (lf 18143619768329)) (node (lf 516127) (lf 891789696731316236) (lf 516127) (lf 516127)) (lf 7986864231) (lf 3416479)) (node (node (lf 15369412773) (lf 8265060184905422045248) (lf 15369412773) (lf 15369412773)) (node (lf 119310502125765) (lf 140749836845088) (lf 119310502125765) (lf 119310502125765)) (lf 132507192058031) (lf 1080959579020197934))) (node (node (node (lf 2483134469) (lf 100066161770526) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 1130504672680280102) (lf 12282405043) (lf 12282405043)) (lf 6510288983) (lf 1711436585663037500)) (node (node (lf 270349) (lf 123158724870216) (lf 270349) (lf 270349)) (node (lf 12953526425) (lf 972858889278226440) (lf 12953526425) (lf 12953526425)) (lf 6510288929) (lf 3506497)) (node (node (lf 101715094462613) (lf 9297969755648862617644) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 1107963581577953294) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13282160193960349040712) (lf 1080971123154092056)) (node (node (lf 15637880999) (lf 8855446078252865290324) (lf 15637880999) (lf 15637880999)) (node (lf 7315497029) (lf 1108015258624950304) (lf 7315497029) (lf 7315497029)) (lf 141303419347177) (lf 1135019269370642508))) (node (node (node (lf 4764917767) (lf 11543363628) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 138005084799024) (lf 134702591025317) (lf 134702591025317)) (lf 119311240331416) (lf 1720439936224313406)) (node (node (lf 117108257235077) (lf 131955623329876) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564843) (lf 118753161773064) (lf 1564843) (lf 1564843)) (lf 1925351) (lf 3424599)) (node (node (lf 86441664369572064459407374) (lf 864786791201767470) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 1098959680723877908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68726792478797) (lf 13423370312)) (node (node (lf 1417261) (lf 138001863180296) (lf 1417261) (lf 1417261)) (node (lf 6510207049) (lf 1062968266563715120) (lf 6510207049) (lf 6510207049)) (lf 8389566517) (lf 116558433779736))) (node (node (node (lf 112711552835717) (lf 138550143057966) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 1130533261996294212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 3211529)) (node (node (lf 100615582834835) (lf 7084333437505344225310) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 1108013059601661960) (lf 8389107757) (lf 8389107757)) (lf 7852564517) (lf 3309929)) (node (node (lf 303139) (lf 7822284277342989189172) (lf 303139) (lf 303139)) (node (lf 126457193447558) (lf 1153030366324899862) (lf 126457193447558) (lf 126457193447558)) (lf 139104396091565) (lf 16107462768)) (node (node (lf 1062952877763625100) (lf 85221546655756) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1089987672217763986) (lf 1153051260133146692) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 2023543) (lf 9297933715856727310360)))) (node (node (node (node (lf 1335431) (lf 918817892102406168) (lf 1335431) (lf 1335431)) (node (lf 3288719405) (lf 10402267168) (lf 3288719405) (lf 3288719405)) (lf 48934106488855) (lf 7852597305)) (node (node (lf 783713206178758790) (lf 109964048269376) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 1130538762775740532) (lf 4362543157) (lf 4362543157)) (lf 794719) (lf 3391797)) (node (node (lf 18143619751945) (lf 8855337962174994251806) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292335) (lf 8707754992490189996044) (lf 12819292335) (lf 12819292335)) (lf 16040927463) (lf 3539325)) (node (node (lf 1368103) (lf 8265096213702441074752) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 1071964470836232224) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 131957436235950) (lf 954870335466537012))) (node (node (node (lf 10000375941) (lf 10603839518) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 140754334040102) (lf 16308953267) (lf 16308953267)) (lf 5973401625) (lf 141304224719085)) (node (node (lf 401417) (lf 116561923440716) (lf 401417) (lf 401417)) (node (lf 499755) (lf 1107967979624251400) (lf 499755) (lf 499755)) (lf 1153045214564942040) (lf 3195205)) (node (node (lf 101165338640532) (lf 8855301941074556616748) (lf 101165338640532) (lf 101165338640532)) (node (lf 140750441906360) (lf 1153049057485979662) (lf 140750441906360) (lf 140750441906360)) (lf 132506789388489) (lf 11544059948)) (node (node (lf 15570616484) (lf 137998641561608) (lf 15570616484) (lf 15570616484)) (node (lf 990904631520952460) (lf 891802890870849572) (lf 990904631520952460) (lf 990904631520952460)) (lf 140753663525096) (lf 1135023665269669972))) (node (node (node (lf 13355835527) (lf 131952938975276) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 1130511270958104632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778323) (lf 141303419248833)) (node (node (lf 954846693886673028) (lf 16912449622) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466523) (lf 891820483057057800) (lf 1466523) (lf 1466523)) (lf 1990891) (lf 3490139)) (node (node (lf 999903581552459926) (lf 8855301942174068244526) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172896167502018) (lf 9002893894868871446548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129722466349) (lf 1335374)) (node (node (lf 59926672416781) (lf 127553751547912) (lf 59926672416781) (lf 59926672416781)) (node (lf 925775) (lf 140753863868464) (lf 925775) (lf 925775)) (lf 139104664576213) (lf 138548666662936))) (node (node (node (lf 112161729912970) (lf 112162266251316) (lf 112161729912970) (lf 112161729912970)) (node (lf 135802505322663) (lf 140754334285892) (lf 135802505322663) (lf 135802505322663)) (lf 1810525) (lf 3408159)) (node (node (lf 100615985488019) (lf 783713202352799774) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 140753863868424) (lf 12685058221) (lf 12685058221)) (lf 15638241477) (lf 3309935)) (node (node (lf 1351843) (lf 9298167918430513791028) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 9076897045045469675542) (lf 40136939708425) (lf 40136939708425)) (lf 9298240007368016167116) (lf 16912449603)) (node (node (lf 61026184060967) (lf 140746883817484) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 9076843028238220197958) (lf 64327135043605) (lf 64327135043605)) (lf 7986667575) (lf 7822203197156533583896)))) (node (node (node (node (lf 1597579) (lf 1008889885857792024) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 17181925408) (lf 7583703087) (lf 7583703087)) (lf 103366625961301253300994070) (lf 1693418338862694456)) (node (node (lf 122889) (lf 12885606464) (lf 122889) (lf 122889)) (node (lf 12416639157) (lf 1107962482066030600) (lf 12416639157) (lf 12416639157)) (lf 6376054815) (lf 3391803)) (node (node (lf 48929945329673) (lf 9298113863140357341214) (lf 48929945329673) (lf 48929945329673)) (node (lf 96716463925156082222497824) (lf 8781325797102559870990) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16577847527) (lf 3441023)) (node (node (lf 15503581351) (lf 109956934778952) (lf 15503581351) (lf 15503581351)) (node (lf 127557845983430) (lf 1071965570347876384) (lf 127557845983430) (lf 127557845983430)) (lf 7584211049) (lf 900819991971561526))) (node (node (node (lf 13221666949) (lf 131951999451166) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864357) (lf 108862053597232) (lf 64325255864357) (lf 64325255864357)) (lf 6510288969) (lf 9445872513900345131196)) (node (node (lf 14161207443) (lf 138552156323916) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 107756703186952) (lf 417835) (lf 417835)) (lf 140752589668568) (lf 3293511)) (node (node (lf 253979) (lf 8265096202707324796972) (lf 253979) (lf 253979)) (node (lf 680003) (lf 7969669061156398088212) (lf 680003) (lf 680003)) (lf 1080992019110461640) (lf 12080930868)) (node (node (lf 1400875) (lf 90170355646472) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1153040263003439142) (lf 7449731143) (lf 7449731143)) (lf 16443662515) (lf 94568200896536))) (node (node (node (lf 4899151881) (lf 105564793733166) (lf 4899151881) (lf 4899151881)) (node (lf 9002857885867424645268) (lf 1130534360702631992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810643) (lf 1157563658807279808)) (node (node (lf 954862087250813060) (lf 6420241643651337650206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056347) (lf 140750642249736) (lf 2056347) (lf 2056347)) (lf 1990819) (lf 3490145)) (node (node (lf 53328528793625) (lf 9298059828740921819182) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 1153055654958497812) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 14227767363)) (node (node (lf 95119232770189) (lf 138004682096648) (lf 95119232770189) (lf 95119232770189)) (node (lf 925773) (lf 1153056756886061112) (lf 925773) (lf 925773)) (lf 139104664461493) (lf 7084261376612771282968))) (node (node (node (lf 2080497675) (lf 123157382692916) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925142) (lf 1107994370387132486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820749) (lf 3178789)) (node (node (lf 819738705199775878) (lf 8264952079822667284510) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362592303) (lf 1153002877862707212) (lf 4362592303) (lf 4362592303)) (lf 15906676901) (lf 3408249)) (node (node (lf 1351717) (lf 8855337975369133785142) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 140748494503968) (lf 57729259986953) (lf 57729259986953)) (lf 9298240007367613317292) (lf 1080950779504255006)) (node (node (lf 91276186993368266130636814) (lf 1130504671069667342) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510599237781) (lf 1153049062452035672) (lf 121510599237781) (lf 121510599237781)) (lf 135805928259766) (lf 819738700300075032)))) (node (node (node (node (lf 1089541) (lf 8855446045267516456984) (lf 1089541) (lf 1089541)) (node (lf 7583834161) (lf 1098968479434702884) (lf 7583834161) (lf 7583834161)) (lf 53332287348821) (lf 2056435)) (node (node (lf 2214699017) (lf 112163608428616) (lf 2214699017) (lf 2214699017)) (node (lf 12416639129) (lf 1107963581577674760) (lf 12416639129) (lf 12416639129)) (lf 15101321375) (lf 3375425)) (node (node (lf 48932092911641) (lf 8855220876281263800364) (lf 48932092911641) (lf 48932092911641)) (node (lf 11806208975238511067168) (lf 972855590743441422) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16577781927) (lf 10939990040)) (node (node (lf 127005875364007) (lf 1080976068271784012) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 1098997064119549984) (lf 15772262603) (lf 15772262603)) (lf 7584161841) (lf 1008911880586788928))) (node (node (node (lf 2617319431) (lf 100067101294636) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740197) (lf 138004279394352) (lf 101716973740197) (lf 101716973740197)) (lf 123709622493337) (lf 210014640652382)) (node (node (lf 99516071190675) (lf 16107044942) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 135247849324552) (lf 1548459) (lf 1548459)) (lf 1925349) (lf 3391829)) (node (node (lf 1302559) (lf 819750794927980590) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1098959680723746836) (lf 1728707) (lf 1728707)) (lf 15906726059) (lf 12886237248)) (node (node (lf 15772000427) (lf 16844718088) (lf 15772000427) (lf 15772000427)) (node (lf 5302231113) (lf 1107986671322202160) (lf 5302231113) (lf 5302231113)) (lf 2007157) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 116559910174766) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 1130512371275055172) (lf 65424767508519) (lf 65424767508519)) (lf 1827027) (lf 3416479)) (node (node (lf 47830836387863) (lf 8264916051025648255006) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 140750776483848) (lf 4362575917) (lf 4362575917)) (lf 7047258181) (lf 3228003)) (node (node (lf 4362346521) (lf 1080959575597367342) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 1107967979624333334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104396091621) (lf 1597526)) (node (node (lf 1062952877763674276) (lf 138005219033096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 925793) (lf 1153030369411907652) (lf 925793) (lf 925793)) (lf 1135041812513980596) (lf 8855148807692109463576))) (node (node (node (lf 43433863667727) (lf 109963377180726) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 1130531064315183192) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 3162407)) (node (node (lf 18143619768341) (lf 9297978755151535980574) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309023) (lf 140746883858444) (lf 4228309023) (lf 4228309023)) (lf 7449944167) (lf 3187075)) (node (node (lf 12148121765) (lf 1008906378532208694) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 129749620228128) (lf 57729259970569) (lf 57729259970569)) (lf 7449960527) (lf 1135014320024813612)) (node (node (lf 96218744414351) (lf 882790749048438804) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 1153055660864077932) (lf 134704470204565) (lf 134704470204565)) (lf 135805928259766) (lf 7527136356769936703512))))))
set_option maxRecDepth 524288 in
private def p20236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afe687852686c314741b045b58e0e1afa1f3c5b507ce11b2645c05519150d1e1988346832705a40c9470185e20b620f6c50503d91bce02783668b33137c27f85990a4d1ba628f85f48b3b167429346dd80a634621fac3f508d914e629c858309761ba438086dc8dd71bcc3754d2b8026023a694c3f9088d00de277803699c70704100403787f600da34ac7130d2a0ae2205c51319c507b60b481ec880f101c22b840a9a4f0bac0ee435386720d4a690c33900663482692c4cb099a0072691c33304c609ec68b8d139a261ada1c4c33b09d600cc1c48d2187520d42671c4ef1a410d9619d851106c909be317865284db09b413782d88a1705a401f850b19c534861c485369a3f0cc401283469a3b168464a4037867200da649cc930add346e0e182d89a33144c19d836587160d9268ac5b30be900de01b8d149a2f05a428681929a2b0e341a941ed83da0642689c6d10d05344623083ac8b23133c2c84d0f8d6a1b8a686c5711927133c2ee4c3380aa324a284c339186509ee284841306b909e613c82c504f501160b48044970b0004079466582d206443328058808b14140228192924f0cec1b04257809e0d92129c257057a094a490c92712d60b9c490492785c20b7416f8926967703e459d8117170903e608a8121167903d607c800d01e9179617c84911979178623e843d096115de2f284c10bc115ce2bb84bf0ae5342e240870b8c9212d2378c47b00c632fc2a981d50e161a1e37886869323171c2e489909a13194c25b4d07879e22f2682c05b00d1340e2d985de9a0312043294cff861e09ca67ec4310f8d33ee03188b299f3016c042406d80b601b22fec61d0ca917e62fc84c90bf933de2b6865099e70f5c4594c4b8272312c23644b9996a33ca25bc4b908aa12da355c64f0b191a6e38e82b90d561a6a67ac2670df71c5c349c6fb0d2533ce3e5815310691f7667987dd02ca056c3eb47dd99e61f740ac880499e7054c0b0815f120933c60ef81e7037a01aa31dc63b19df05940b087be99db127c2584ceb99d6057c0ac87b499d71efc0a9882899d3016c03545bd87c616f2673c05b010d2bd604d80a701622bd2672c173037a0072671c25f03253386185832499bf14341adc33306b53376199804906b9336e11382d88a3705c428d84d88ccb19fc33243e7816e0f9a57ec67f0dc51c4605480b115f91af638887130d7933660068013010d335e1c28373139533561f88cd38e121b0637d86c08b73136430f85b908d905f60b38c7b02f91c1617b83188cbf1c1432f86d50951334638486f98c2e198633086f8999f0b84313434586620d1237fc6770d6b1bfc35a417982ce05e2666c50f0a6d16d630f85b499970cc426f837b068916d62da846c999306ec02e8084998f02a404e8af2998b176431c40738166033a037c06f000601ca61ac311186932f665e84a8998704dc17f80dd0285328e09b830300fe05122eac2f71945173e2ea85cf09b133062f5863e997f0b9c2a9862a997b0c7465dc6d70db21a9a0a7c139029d32e620c86c70ce132de3e68153106d32d60b0815b0f6918ee3e5815f11310cbe243863a81af187431c863b0b6613cc26c40d181a2001406b432d865e0aec1964cb38c8a32c660986d2995f13bc1a74cad89c205e2655c3fd088932761388c9c995308bc16c4ca789060eca652c22704e9328e170831c99430bc4179818c993f13f401c83508d631b4435846798e0219e264ec5b30bf5326e2898c9a8cfb02cc01a824b01a5197632e867c80c304f4030436386760d8a64dc33b06c9324e19d8c92993331e44fa4c9183020072336cc910cd9325e2bc8206992b14f42c44c938a420d920d0c1710341324638986d2818f0304063801c991f120c2014c8d8a3a0d9e19d836699170cec2908366991305c429081a0990f0bb41954c858b661772641c47f075d320630e863a8d5f1c0435746c38e261b0a63fcc1d0da931f636187130e051b2636c86c88d8f19843634c7b8d621b4433d4c79827204f40434c778b8e0b94314468d8e221c4c3464c758376080a639c5110a6d15ae0dd856b0306077a638c4bd0bed31be26484cf0b1131b625e84bf0b1131ae24c8c2098d3145c2fb4c6798261c0a632c4990af618fa631c2eb064931861758c5f854e0c92606c2a31819317613e820b859a082a62dc17302ea0b6262bcc57063531660dd81e298af0c843224c098af6302262ac2bf0405314e30e82f30ada18f2628c6030c022e6a627cc3f063531360bf82ef03b9312e05b814e8d1f1c1c3474c49867a0cfc2364c4787c21062622c2271881310e17088aa988306ec17782d8987f30743504c3d82be1f0261dc22304cd30e614f8132986f032409a4c35827203ac0a74c3389f20d4a33fc6ff0cfd30c6321858f86420c7a2c6c58d098e163a046c07b182d022e045800b01191aa638e83190cc7198c3544c2f8afa17b43204c2d89321912615c645185307ec613c7190d131bc43444c258afa308e24e8644984315ec3224c1f816600720a8c13902a106c60c281b0983b1c1c3824c1b8d3e3066389866c982f126c09b857b060e19140a28c158e3619d636c867498271c4c3884c11857a09d2607c2a1181b0ba41924c0b85de077a604c2fb09321914603c31d06431c44389869e863f0c84155831e980b04dc24882f90285300e14382f5063d) (ReplayFast.packedGroup 6 0x9940bb8523031e06b2701c64b065935ce151832c997f123c6b942b188f632fa11ec2b1047938061f08421083137fe36083f29bfb067467f4dfb8ac6155c26c4df985f636de24a8db69bef17ac6fac2fb0c85097612e882a9a8f0c246a34df38d9210626f8c29b064937be6098ded891e35d26f5c159111d1af61f084210bd60fcc35e86429bd3125c6098de7860e36da6d2c2f31b49379623f84b09843126c1838c209bc7089c6dc4de18a2a14da6efc57d0c8937760bf81aa9bb7089c12843b388c20eca6ecc4f506a5375e24e8d749adb11e430b8d6d0c51375618c869f182635ca6e9cc3f0c5509760ac825d111d374617f849701c617bc0a382671b9f1a4c3384da5890236926e6c5ed0c8635fc30a40b987ca02e237ec6630df936963248da49b97192425b4dc9983a18a26e1c8a51b6f17ac3214da78e1218a212ec2eb1b8609746db832506120b1c1628593065a194424e830710fe17b432187170d26371443682850446369c1328523031e06ca6e2c17f1b8e18bc0ef4da785d6370c192830910fe127418385ed0c861c5c3308693058a369c30c8615083a16fc6e38dc510d9371e0bf824e9b8b088c13380d90265370e1538da69b7f0bac6be4db79b4e35bc6e1825d1b4e36dc14e82a310fe36fc4554dc38c9622a26dbcdb7115537062e486169b6f36dc1758325061221fc6dfc49d1aea1c5460e88a708ea31dc4364dbb8b0225ca6dbc2eb064a0c2443f88ab05d60c94162849d1aea1c5460e8db71b7536f606485bf04a136ee45180c91b7305fc1264db785d60c9416385c508f218942a28db582fe077a6d9c8a91b630a9c3684daf8bd617b44ba425d9b4e09746b74dad8bda107430b425d9b4e0a9c32788a91a661274183825d12a2191212ecdad0afa09726d6cd3310b11aae63683b284bb34cc175832506121c6c33a87190d121274183887f00f2085c0a381fd04ba1aac5de4dab8c56189c23c85bf0b8e228c4368da9819209424a8c57d0af625426d3c1530f8136962b38c809b470a2c2f68d750b8a10d46c04c3b84fe0a8443685ed187536864558d9f88f231da6cec07f1141366e2bd88a0933301fc4cc4d99893e30d26cbc2ed1af9365618386431b2730540a24d918a3a249a6c7c5810c89363638a8d8b983a31da6c2cd85117d362612a82cd03bd361e23c85c50c5136162c088649b07319c3144d818c2e35fe33087168d331a6438d4d7d86160caa20dc359083535ee2f986429af317b407082669aef12646bac3011ae717b43214d7188fa12ca6b7c2a7065935b633087088d931b2438d4d6b8bce190a6b4c0d90bce09da6b3c1950401359602983629ac70c2414e8328804f13a40134c1f8096307a0b4c50d02d11c062f185dd044e1c02695c04b1a5603ea6b0c02f00e124361f7890c89ff13f427f4d5f805e03526aec8190782207a6adc30918192e9e0128058897f133c25f85e289ff00e41a9423589fe165c1db823495d72e9c575417b846e05ea273c4e9068905ee273817a9ab30e7c2a14d57844e09da12bc51304ad2e9e0568ba68d7f0c2460742358d7e0d6a013c027039605e2015c02b046a05ea6aac227061e09da6a9c2ef18b135461858c0e9a9f117c2584d4d8d6619740bd4cc1881e0dc40c843b58a1e3302021c50500850ec61d884590769352e286804903de0edc3324d498ad216a21fbc5030dca1b8c35786b519960f141ad43f587ee0fd264ec51f1939351e14e83249a8b0c241934d4389521a5c36a4d41844e093269fc1c309b134f624086349a770c2c19447078a320d9a021c0430b3e1c1a69cc47f075934de06180b89a4716cc687490d89ca0d1a47dc8fb121a03744ba48fb81c2037c47d4cdf89de0d42662c461096933062d2853692b7256c071893e995b144468a4c6d88c212c262ec21b1811053624f814c95fb0c3c62e4713859a09f2383cafd0dd91bc637684df00561b94357834683db109c21c880c8087010c0f646ed89be149a370ccdf0dbf344c68b46658cca337a36ccc6d19991b5e6378d0e8da3193c19646cf893e0542332c6b90d0a05a21f3cc4907cd179601f86648b3b05742f244db89b61672366c2e70de109ee0248d2282cf0ccc13d411b82ce32b207cc11b01f11b2e30e8cc486bb12546604145826e05120bdc16702f50d0e198834286930cc41a44147826e051a0a1c1370285050609b814083230ccc1ae416982d206421afc33306bd1a6636c86988d3b1b6436b46698d3a19a21cec6d107391ade36886b68d2f1c1c34b468b8e0e1a2a229c71308a51a463898690844b1bb411244bb8dc212ea35dc6df0975114e36584528d331b3c22946978d9a114a1cec6bb07390ae634c82b88d171a5c15c42258d160892686c62f09e6343269ac519124d345e0248d1684af0cec12b45bd8c3e16f266fc04919bd0cbe30e832e9947126c6514d338616318a650c16f194132be19c8cae817304ec05c41c582e607121d1c33d074530160ae8c04831b05bc0c6435586720d522a1c6210a8518e630e86388c6f187431b46358c3a18d20a6c1390299052e09c814a8c7b187431e435186720d421a7c339069d322602a8c88993f0ce464f4c53890e314a698c2cd058e09d20f3c0e5003907860f082bf03cd34be0668d2d802601a2690c53d0add346627a8d20988b0c3c62246858d3a1a12687c5170be9)) (q (ReplayFast.packedGroup 6 0x13ac4e084e113c218bc27386b30cba05e401581c7135a0ff430644e7805a13a42738347074a0fa464944e19382277430289d887ef274c27583f71bc20fdc4e984eb199a008c4de802313a613844d44179805a13a40bc44e19a320e221fbc9d30b4e008c4f04389939227544e289b906d6352a1b2c56900d5049e28989268237098c49f4023815e008a01ccc9513a5008e08d8127146e0dd401180390a220d94692403980460b4c16481390072025c4fa804d0cee080c0454345868a31ec0bc43659492025c4fa804d0096288c13d8a0a824f049c027809713e9049e19d811b1482288c01f802313a604ec09e89e5003a0fdc1c4816f14662864274837d06ca28ec0938a0b021a016433386af0cf2139c0bc83a5143d049e0b781ab1476119422e846909c2049c201895b141e12c425387ac86cb288c16482cf06ca1b741c58a4904fa282c13187968d5b144c68e46779a3a274a332c50d0cc917de27582c1059e16cc2f185f7052e0932306c5a71a1900ae274802a8047274c4d4802306d2346470e80231352274c1b48d1906fa298a011c023015e28f21ffc16f00620072011c023023700040578039812e3262011c023135200e44e9813d015e01a408d8c7b0c1900e601c833b148226a44e9813d048b01c40ed81ae804700e419d89a913a604f400f802500460084520824509ea0ea468c835500e20e1c0ed8a1d07fe27ea122ca1b13fe13dc0ed818d048a06ca01cc9a9015e00e451b460d874a0ea46658a328237274c0e381db023628621fbc13d0c1900e602089d3027a18344e9813d007201ac03483a50752071c0ed8a3319962864359865d023500e62818033006200e45198a1907ee01bc0e3811b0cee19ec35a86b106b60f141a243f7806628cc01c8503074a0d1435683f70d6a1bb41e7835a8dff046c37f835a943f071c038460d803e00940118a3314320ea40ed80708b47137c1a2458b8a7a168c2c543ff87fe183450f49fd8e8605743b2495b93fa0fb451943bd83ea0ef44ad88ea9c5f0b4c160813d00d601bc01881de948304ec09e817100aa00724e9ca41015e274a716c443124d38ae24e81448d4b306c18d46878d0e1a924f4c49d1bae305466149a99c5626a44f4809f137926a605580a5135138ae50789e7014226d2013c02d09d2009c63d834499a702f46694e1585a60b2470a4e2988120fbc3ac4e27854a06aa712c4eb0b423332711c5a713c138561018e149c4304e470d4e1f93920db44e24e1d870a0dec4e24e1b842226d270cc53d0a350e5619c833b0729138609d813901e500e626f84e1146600e450c4d25827604f469249e593ca27a405189bc93cb279405489a893cb02844f24e178922374270ac13d0272023a709c5350725384617c831a93cb04f409c8095010e2792365c48505e21b2a6e0c1651b8115860ca829f036515562aa856109b1383e19c833d075938362e885d709b1382e2478ded196212a26f3c1b900fa379a704c4c9097a178a702c3990722144c1b34deb862203ac0a54de7841e30ae1828581185537460a2866d8cda12a26e0c15b105136f60ca820499a711e42e6862d19a60f8421183f2828f0c1c0a341d585be08340ea4209853e06640d5420584120b1c10241d5837207526ddc565075936ce24b8de69b3b065413c4d31861e32fe0ca89799a62080a4bbc4f103191bee3218d7f051e370234dc5eb1c0109761908642842308446f5882a8423097441586fb04221a6a4abc223050a01e46e8493d88ea31da34dc843054e1a6c6d988a91c0624f4174886c927b0a9c6a38325058a21b44538e09115621fc24884751aea1c5460e8d870c5236f4451469b9b660c1c4538d9d12e612441718137127a25540dc8d470d3625da49ec973054e380c6a3830709220b8c09b893d197e1a6c38a871703721a3c34986611c0a255a49ec979127a11d463b8703182636ec6114d9d89220bb44558475060e367463b4dc385da19346b14dab85da32024cec2ed0c9a0caa4a9c49d060e17cc70542118df620ac12e82111085254617482a3065108466b78dc312a625443268715183a08442a682e7054e0c941628daa842325cc4ab8211133925ce1538ce092a3254414e849d184235d44b949519b8633844a88c229bff37fc3844dc385b60bb417488ab0a9a21b42e38307093a189c6cec7031826370a611c3071845267624e8307037215f432287190d1207ec03f899c92a7254c15382ed0b262666328832c92a7210c1538ce11b3a254c1818211037212742be86450e321a244cc81fa9b3b12446708859060608440dc857d0c8a1c643448d9d03f530961818c249c130b9c4554b578616303234dc5ed04461a6c32146fb8df620ac12e87c1060e38244218b5711560bb43268d7d1142254442c8c6b0372084403f8c2896af1274173854d16ae1c5438b8c1d0d8e18ac22688a501be10bc2f584189877304c5abcc21114123ee1748328901b0ba46be46fb8df622a2405c0bd16ad1bee4158e090da209fc32784b7083a127418386fb05da0ba443688a51156171c2f587eb8c2e35fc32146fb905612741838d7d06560c2443f87eb11f6228442c85ed0b0230ec37d86468fd71274183880b101a1fac2f6807f0b02382e0718647028f30540a34c9780ea325a704c7c102ae229a703c1950405381611183010b8e0a142f6823b0c2a) (q (ReplayFast.packedGroup 6 0x17b43218641893222f2129c26105e2378c32081bb04c20bc40bf825303be18bc5058bc08c830984178817f049a05e4444828905f60c7c34f8c1310c630bc46841798ace05e20f9c1f30c81334e0bf81e084c3098446941d58d0e0752666c1bb19970bc46e24cc98cb22e1a663c185049933060c282528dbb176436e4cb981b204ba658c19502f5326e1978c9985e205fc2b38cf102f2325e062824c992b0c5c426432f8aca0cba58ac4991b1d09861528260947719545c1412b8256053a486c2f90e0d0ace159871c84c3098448682e105f628ec113830f162a0c7410c819509c209d40bd80d90bce237c24e8c93894e31ee60a8142962b0c3c34f8c1918262c5441a849d18e3129c6b48142962b1a7c6098a489477098451d8a638432213251dc2fb05c20c7434f8c13111235dc45e49d9819208a405c426184c228ec4ec4261921a09840bf819503550ffe6118c971c55098617d81bb05de0b840bf81df0a8a15a42ab8563003e270431587030e1e198c444831b0eca1d8413083ff062620d24ecc90d148228444ec4a49861e03ac45e8277093235aa520c88905122dea51eca15142e311251dc21f11a10ece22a83b2941f15a467449d9941e3112486c863121a27624eac621037e0b62486c2f704260b8418e869f1832304c51d890d13a928ee113831101d609dc2f386410b0222f249cc49d1271276644486230caa276251bc26105652756715883483cf03a40f349ad85c226b418e496393aa258a519c2ef05b209340c48ce48173039405c4a238b7e151431342b782fe06b20f9c2b703e6099250fc3030289287609d82291881271604189c49437062406282529433171421a8d6c94170a2444449ff906a1c1c45e40438a6a010a3fdc29305121fea3cbc4830f2d27ee60d831c93eb0be414986a506c127761a583b093b30a245c349d580f224624e7c3a11031273601780ce93930b3415f82d313712716040801c938311ec45949bd85de310462d822b09b119ee241834b0cf610024dccc5b1a7e0b624dbc97f00f623f24dac2f905ea23f24d8c0311a0926a617b89a8935b1a8460e8168856308641584091998e2be40488b1a9357332467c8c4c93530bd44a149a781462be24adc22b05b124e603c814492231304638423f85de08fa486c90d12ba01ec478490d80f201f44884819829e054402580888f5b004c07b479786960eb20e2c05d03891c1e03d849b02891bfe10f821912711b761a58441080d08fe0ef823f05b11b361778213043e258c0bf86768d6b084c2ea46b3837e3562159c66306350ac617082b10d9a1c3c159866306391ac618882d88d5b038c24b81428d0b0bbc0bf8d888cf7119c1d64679844e10da0c5c2ef031619de0dd81de8b0b16142c384d88ccb0c046e6423586e608d232ec3051bbd07c624581f08c1b0b9466945f78932379a280c49d1b2910de1778dc683db10dc0f6422582da08921cec3350739129e24e850082cf0c042534047808e059a2c5c30d0d9d00f627b803c8ab7127c21f84b28a030c1c32144e785e203242ec825089c3065467f44a7892a35ea234c49505f617ac12e83ec862f0b7c10c831684c3127460c8c13028609843214465891e12a21ffc3f709b2187c1158c4087ef065c2c38c7487db0a4c18f438b9972050a1c4c2c7070f0aec0ef4361892e037c0a14355842a1c121a2c64b190d09ee24f864f0969095e2548cb10c8507c620f8c4683b70c3c6b3417b81d60c441394179859a0af46da416985c2361a08dc40d162901562b6832e808705fc0da403d8062076c0c64039805a13a41a3402b827604f41ff402389e6324a00fc023137a007c04e89aa803f008c015804f1392007c4e6804b136201344dc850d007a26f44e983711a96330413d89d50d722774342851702d207a42c589e08057007c01189cd1352274c232845d027226d425884a7007227141bc821107220e6419d8139139a27141bc8211094e04ec09e8535005627144e689bd13521174234802f0d5a26b420189d507da166c4d34039827604f419c803300571d8400e402989d205ea00fc0290676008c4e989a9137a00ac1b4838b070e273c4e2859f09be010c520801f005e00c44d689b70072276427980550dca166429389d50a0214f428d85b313b901563578679199605e41d281c700dd010e1c389c50716273c4de83691372010c4d5804f0e0e013c70a402b8052008c01589cf04ae008c4e980290056273c36e89b1137a0cec16982c9059e26ac71289d5040e0eec0f88c9b06c201544ee827d023626e2015c02b1352274c68c8e1c8057008c71040298046274c09c8029005626a468c8e1f1c3500ae0158023139d0916024866482f700b41a240298056008c4e9813d13520e4c01480330752091201cc90d04723532014c9cf1392140c0b8836913a604ec09e8393067213d401983a9003a0d54038803d009a0fec0e381db135626b44db83b900521bfa015c02313a6388c01183f7071a26f401583890a1e00e2015c02307ee0e344e289c9137a26a41b489d309d604f40b88515034a069c4e0802b02f616cc69189d50b360edc3d484d909c217742fb85590ab63582270c44107fa206464e89ad020626c20bdc9c1136e00b4274813b05820b3c12789d902f619ec3588347121a0fa46af89ac8057069c011838d138a274c0d289b706d2) (ReplayFast.packedGroup 6 0xc7c57c8b7f16e61a8c0e886610fc9343649689cd0ff628ec178817915f627cc44c892b16f526e61208d1d147524d617d8d0d11a1090649681790482237e37f8a40848324b44e687fb02f2378c037826111be0c4c51d82f10c3a04e462d89f30aca16fc2ec85d10bae20142c2892b1bc2090449a89b89bc3273449687fb16f52736129892d8542098451d82f111be0c4c1924097812e2aca46fc92d1bc21fec0bc88df1bce26d418b88351a7e273434f4de79bc222624c7c30b068924b61298a3b04c20c2c4a8864b125924de17d8c6a83a70b7c0e949358a5616a2495c219125624d42f687e509321bd46098df48fcb24ac3f285ed126d2016402898f131225c421a8d770bda3602618c2f50bda12646184cb1854a32c24d2c001019d260e1288035049d24b641a892d134a01ec4c14de3802e00240344ddf9a9601a409e82d8992f061464b4dc7893a0c1c0a14db585e21764242863c99f70c1c7154a3b91a628ec67d86551bbe2e0a51dca3b052e33ec0bc8a3b04fe36d267dc2a11477371c67d8a3b1b8e22626f0c2a11b8d27c64f889049477086451d4afb80de33cc57d4ddf843222623fdc7fb1131373618d8c1b0e1d371e1308dc585d233824cac253181a098418582528833113420c492d811a22f237fc6ff125a08744ca4db5925a24ac49a82e11b2b0bec24c831b064235d26c9c80504321f926c7c57900ea0812647c34b191d018600e89c503820182078c0f11bf913ce27985709b13147c2fd4d7b80f614026b6c17302e2080a6b5cc23060e12746c948df8fca237c4f4892a89ef13dc2b84d69832e08126b3c5f30c8d346e3108d1a83ff07fc67f4d6189060d2c2004d5f81e203bc00e4cb1844e32c24adc61f12b5352e16681c100d2331e0178cc69a7f17b44444d258002022268ec2f102f20cbc6798afe99f705e44264cf399f621320eac1d519a533c63648414926f16fc2ec8617086a24da669c2df0639330624a85f302ce108c1f080e11be531c624e83071832304c63846b1844e1ac22d0c49708461682655c2e71b0d325638d8646985f01e42804ba1860e1c1a4f9c4870aca18f2478c9f311e1292638d867506c1273660984a693530314660426190c605e4130469185f60c720f9c2fd18261a440f986948e4b00cc68246f9987e0c72366ccf9000234120fdc3050afa07ea28dc30d1819066e149872482f3066c0bc8c530a36159c6794685843e0c7a28dc1790336314c0bf82ef0d0a349466941799742066c0bc85670c5e2264468821f170505e6177817f0cee32ac0bc829704fe066c2ec85bf185e1f2c4628863111210d41098c030bda1be4351417983360bbc0bf86770d9a01545d08c2f0cb2175c2e885d902fe0bbc0bc8cd3049a077c4e68173037e006c70681ab0a56146c6a446cd985e32ac69f82971352325436688d1111229244318d1d0d3d32566558d3f052e066c0bf82ef03be33c40b981bf0012383429581af0a3e218c4448213192934fe0cd8d3f19e733cc4684d3f82fe0bbc0bc8cd3049a34960178cf08717125c1c54c818cb23202655cba1113132562f68b80992702bc55a4c2f9742094e1298898982f03b46fe4243859a090c0ef4ba185de066c150832505420bbc16282c71b8a0cb2579c2fd185d28ce26584d10b11260e28085ed130527ce046895c93e31274183822704ea26ac4ccc5e701b2324a4c9c5eb0a01066e4c982a11332066c16382ef02fe077c19689b78b4e06d22d0c3e10715066e2d0819b1131260e47e898312fe26dc60b419b8542066a4eac3071929066e699819a9357089c139419b8336264e2d0889883370a840cd436586ca07723cfc14f00960542276c5ed0a01066e2d082ef064a1e843cf894d1bba05fc69282270332066c21b824d036a13b44c98905135601e454c89f1163627cc05089d505b22bcc26c802f0b66339405982769327089c21b817f036a13b4177824d0b420c943cf87a1027228cc4ea89931956201426c842f0b6617ac5d04a338272089c05f8c3508c628ca692c17f1bba0bbc192894d036a14540d0804d00a2052c4828079153202bc58d406185b211ac03049439a4a250a63dc497060e059c0718c7a9a4b260c64d88fc984f0c146db41fd860a26242c0849903fa309c3234c9b8606326a68ecc13185d28ce17782d9146603146724c958376080463a80750af232547154ccd861a303a64dc57d1272325660a8c228b430c542d04c4784420952620c3131881062e2b1818a9783108c62341fd8b0207f240fc0dd04cd1c3e24e8cc283fb01f40fe45a19476087c4688a3b0e1e207c18781bb05de05fc14b819503be31d42d081ac8e1f234c5e081bb05de094c3e58db505c215142b489c10c561c3c331888905ea0a1c18d4bc19476207e1098862902f207c604881694931fec18f4a0b85c218a22fec5fd142d27fe0dd82f10ace18f412381de8f0b1a7c18f425384a6298c129878504fe0a6417d8bc119291e16129878519320bec18e869f1832304c5058227149227fa3c2c2530f09326616f884c8f0b218c130c84d0bee22f2129c2a504a6087c468825304c20bc464d8c990ace084c1788c5302fe05e40ef8ccd02e606fc3c28e0d0a5606d2686cc6b1179094e1528253148319645c1425384c2159c12980c5017e0bc4520817f0412077c3b28ce497831a7c6098a0b9112)))) (q (q (ReplayFast.packedGroup 6 0x14b4287820314ae07bc122857b12a91e0e5188a270c420b5430f82cb09b239bc1018a5703de09143c1857b0a6a1e2a737ca330b4a29723c0c2d5059615e40f782030bda1e02736c6210c3e05bc19d8e6b14aa13c44954e6b8a4606ca53fc6050c162a1c53f8e6987f217725d3c58913ad29d61bf8ba694570b541658203147228ac53a894184be07bc2f589409ccf29bc1b789e28f3717ac3cd4e6585860b2c30e83250ca5364e6e08d9294bf0dcc1bd8a5e8c4b16fc2a2862494a718243038a528a33165c51c85191489398e30f85f49cc312f42fa4e5f8c42187c0b7833909fa136272ec60914d509160f7824494e329c4532836f13a1325626f84dd14d12c0e0e68b02860b12741828ca30b0219d464a4e5385f611d47294e5b829e08421d1c2890745396624f8cdd861a053a271c02509c60d1a0bec4e902f90d262868cdc84bb0bec24a825d1c7905f60be8348934b00344d2463785da18da72bc0dd05fe19b2531c22314c5395610d8cd29ca70b8423282570daa1b6c60e86631416181418d4da9844e0a646d44e5199a2282a727c2eb1a8d3936176864b065d35661478df08ab315646ac47a185ba1e82725c48b084e12a26ffcd9f0b9a37fa724c30504ad1b7606486dc9c672bd404849a982aa38ca37fc29f0dfd1906247864081830a944d440b9818202e24e0c47513812c561828b148ab711f42ad42d385a6007c2a282c103c51af624a86bc8df70bec37d4cf5827633d2723c72d02ae1c82659c48f196612a2722cad106f62b82721c2e70c5127f64fe872c849b13bc1264a9f8eb217143b8409b815a026c54f4e1b80f2386a719c2f906c1287e03c8a1e9533002c0008068812f025c71980af15312a7604e80af153918f6178863c9c83123c6fa4e3f858a0aec12743e582de38fa114c3e5045116f611585bc8d6304e43584a1b8ace36d2126c03306a5090e17781891436090c1264e3f82e6077a71ec2e10d2138ee2a2801e9c7338e44208213107538e610c820f10ad38de2778352915f11cc23888ae9c4f17b44434915884e10c448a424385de090a54ac2f11c1a18f212bc48f04ad02a605489a7815a029c0588a94815302a44d34d3782de389a114c2291a6d38d617c831c9c67027404b45db8bb6093a718c47508e622da2dec5d30b7938ae23a84711191389e0b881aa9c4b13d41a74cfd85be0b844284ab3887233f204bc097163519b6248866d02852a4e031882c815302a40578a92934f269c559498d884e10c44c6478598321e12711c04b009a26aa15bc2a5056d388661f831e9c3f132425e85dc9c3b013462746f985c21be45054c4f82fe389a5d8c16905c2313a584cb0903a22ec270dc3031c2d385625087dc9ba3124417c8dd09bfb14d465747ad80161eb26f8c2fb0d5236da68dc1551a35106620c8c769bcf16fc31c4de189f6177a692c04b01e5000e0018d249bbf000c00080869b9f0a946e6c1850355066e17f819a8dff039c37f4d939132056441a4d678d52059a62dcd7f0c31273e14e832c91f70a8447d49398602316a492c30512710ffe18783fe88a30b7416f892483e7304c0f984511ae916e628e85b8903f11844e7470f903e1c3a524c2a71c05207e33886930bda088c141881e8b2313242c84999860e258e5248db692870c3c0ca8307093a13844cc82749233250c4b184ed1231015617980549a9715e46834d2f85e60b62691c195053e05ea68ec4f90bc5021600a800f010925a62f784210c2d004e009800d0111237e68e88df12d13476147828512e1346e1838dcc9a1b065418789d48477088c11d4d07832a0c3c63a4c5785f6315a604c21f181133d630f823105b133ce26684d30b113326009800500d53266009806a84c3306460982608c7f15e431f4c7985ba273262fc3091be1316e24a8d6683e7088c0f94b7f84262e0a5b9c18103692bee1868c5e94c703843184a3b845a09da4f8c30d13cf0bac19541f38bda07ca4e6c2fb0f4118d62b2863493731a7c4cacc131b6d25e629a85ae926b341c468492d861637c2193c30905360c9a495c51309b1237e1448964868b0c341a24817832a2bf2402c30f032a0a6c40286750e36129c61185e70af225e2402c29b060e127467d814300ea03643f2c7e503b51fee101829f0fcb0b3427047a1851e0c6a380c02f1a5d1bfe11684e08d5b01d40ed4631860217cc67a81668c5f067410043ff9832304c63882cd04c10e8e17a831a84c30c1c1ff425385fe1ab2120c4bd0bbd066e071849704ce373c0a14179802a001c03540f193e61962030c24102f20184078829511bd03c60bc82410d7e226464c80610dfe26546648293102d0186120829714760984120830f044e0bc403089f30aca065413a8cad1a4616a2030c17904c228ec12082530c5e1c044c7830f044e0bc430e8cf315f6279c62d8d1b05b213840ca81c115f209d46c987e501e203bc1d18631049e0614030819b0f4118c630e85d90c62348c1f381491b791f9614989f08e030c3c11382f10c3a01bc4f985d90ba2175c6ef8d4b00021c0463c81da8c5f05e451d82f1065e33cc317425384c228ec4c782528c5f01bc57f4241925a05e44e687fb04821bfc44c831f064224d2120c92d048228ec17881790c5e27cc6798af914c62262317c92d139a34344dc87fb048228ec0bc85bf0bb218bc12388051256) (ReplayFast.packedGroup 6 0x2f45e9873905421d0c0b18765090211fc3b885750e96154c5f3412d8e4204b412f876513e2058c3a1412d89022a7a038c4870986002400b8ca105e618cc178873100e21ce405e8b4516aa074457b40d386722e4400d8009019e1d641f78b40807b00f4624812d01a608dc50a42398e421d7c06f872c846f04e425a825e825b0ce4536833f08022a0c1f5875881a70ce401e8c4914da0cec53d82c1059204e4069812d13c20ca450a836f13fa110c10840d3867229b419f8e29140d00f616882c3004205b401e80d3046e0084510833914de0cfc5048409049508de0108a21025a297411b823881a70954096824e807b00f41f4801b00120ce453783ef019e282201ec02105860b4400d8009007a034c3c780cf04a900f619c8a6f0042288401684e5067e10241fe8233081a0da46a6803c881b1d1c19d8a7d0672399a1fec01b0012033211cc4cb09aa17d4285879081a70084510801b001208cc11c80d314110fe6122876a846b1b5460e8d9e83230cf419c8dba82db064411a816c84eb120430e833d067e09d21cac5eb16590e3e1e7875283230cec19c839103210d5e3a583c50ea506460c8835684eb04e413a4357872a05b21a4c3490f4a154c3be43498a9615343bd4347808a2d6a1a1c2ff0e1d05b60b6874685af2f145d781d1160d09d624f846c84bf391c3b2424783962c420b6c16d048d05f6016817c84970fbc11c878e848f0cec19c824715a20dac56c424786760ce41ba837d17b109161e58752846b0cec19c8535071d069623f8e0e8323132c261853682db0e0c19d833906f20dc4567416b844e0bbc6dc412182d605b43454115842a1752085cc131629028e189814e81430cec19c8e12812b12b42558c4880db14f429f820680b317646d440479b3217e2022c04516b210445cc4045881e10345af404188fa12c201fc32d064a0bb4328403d805a0d1a012c7a90b36290a010c03f191600940108244804b008401f81a3034a188430f816f13a2270c4e5833b0a42010426c4021804200f44e38025007e06944e885030346270c30f861d008a183c4ed89e31bc217741258e6507d226bc2c986f0808b00fc0d2802113a2068c4e1804189f6294201ec03f034a00844e881a31386397c28f8a26804b00fc0d2802113a20d5c66b402186ea00fc0d281a30042295401284fb0089009601f81a50346008452a8041007a29940128045950e18140c98a88804b009401f81a503462954310861f0c3a37842ee817f04960fa4501811500b2199c35784e306862a141d28574807b00fc0d281a314aa187c30e8e5f0a3e29fc5444021807e008472f851f007a183c30986091502294c547403d807e008472f851f03460fe452d402186ee140c01f81a3008a00845188a4f14b200f40c2817f008e06443764047804a1b9435785a3074a028404a89eb00da27da010c045007e0084023860903262a3a023c041007e187c30e84fb007a092c0238a750cce1abc2ee83e904e9011e08a810b13f232743048a04807b187c30e8de080430114534802101fa048408a810b14c2280450683fd0cf900860228a69146a0ddc2818041008e1ae435b86690dce016405184db004227b45338a01049600f2023c03f06ee011c5068e5d0c3e147c13885fe808f187c02386e914d5011601f81a30089064e30f86e88323164c4aa40458c3e180430786e914b500fe01f89bb015e289201fc1930dc619fc0c8803f04be091c4ed860113be17e412c826b008a26ca0c9c191007e26fc12f85050c4211ac16b846308b605bc0c989c7067213f42cf824713b61374300852713be16e466b4193832200fc4df825f0a0a064c4ed861f0c02277c4f1823506da272c28e85f4846b187c30e86ed0b32164c4eb8653053631a20c9c247032100fe12f8193032202bc01f8247148e180411a8e63149509d626f837f1a3d064e0c9867f0dc6097c2828191048e09d472f834909ba02bc5234349870a149c2cf851884eb064412381930cfe1b8c34086af04be32541c285050a4e09d42cf8a3484eb1414293802507ae168a0c9c19104be02bc282803f032609641238a470c0217e452542478c3e1874123423589ba18045258517046a2912123c2471bc1097e0c881a913a202bc51f419183661e043c182cb05a2064429585110a5a143c13a825f1cca0d244ba850b8bd62a421a4c5ed1521097e16882cb04ea05bc278892b06ea28ac53c419182de13c449587810f06188430f8e5f09b20644122c0af1471051e24e814683230b2c1688191004a0dbc7318275048a0b44165827504be0d2429a85ed0f310d267328a2e84bf097c2f58348848b0b541658a4b145a143428585351466080c54681ef048a15ec3c5450b8a6e1e6414585e5152207bc2d28a8c86931b7c1a441918c3e06442fa8a6a832328a4286850b0d061adc02085eb06ea06423c0ce6b0f0605bc4e884f11282397c3c089c6928326ec4df82d505960b44288850f04ea277c101894113ad1e0649586210c3e13643c08e6313bd1e064df89bb0c420b2c16885e704be09d452b87990f0214d45d34a5786d6272a495c6210c3e0cec4954a5389fa187c30e8e6894a3183c4ed4a278c12277a1fcc61d0c02294c52c83f91c3d1e0e3c18a4f1cbe39ac52a852b12ab399452e47838366270c7368a5106de289c16a82cb02de13c451887830a56)) (q (ReplayFast.packedGroup 6 0x17ec3ad85ef17ae177418a80fb0ca9047e3b686b70e760a243ad85ef023e1d5407d876108ea109c26f82a50e6d047e23c85c50842394207dc6b70e761d6c2f784cd09ae17ec262800f003210fc35e80fb0e52038c35c80c90bbe1cdc08f8b6e8d7b10fc23e8cec8d73003c00c813f01f604c235bc29f1a6d1abe0ae84750d4a31fc72546ab884e19b22eec73b0eb61d543b684cd098a135c2ee85fb051217bc2e28bd48d4b11d450546838872382a340c42f0bde185a33fccfb1b1e308a33ec43109a919a624884390ccf11d4254465f88661352319c4cd098a05c40b78537035d18be23a86f88b9f1c7c2e787548c2711d4721460f8b0201fc4a945b9887e12da2cac5950c8916862dc85c70b411826003801500d202a2302c0871c65047e2e3876c822705cc0ba82eb07ca38ec16c41118ada0bcc1f240f981f2044c08e811f154903e607c8acd02222a9a07cc0f9021e2d222b7c56f0c0a041c0878b368c0b15bc55380ff155915be089811d02122a820f2c4d3098a05cc0b781790ade07921b2c2eb000e05cc0b7801506ca0f922ffc47f0d55179603c87868bab0bec6cf8c3f0655173e05e87368b731e542e487ae8b470aec13945a18b8a1e322cfc1810355166e28986f28b3306546524585894216146ae88108b0b0f2c1e9880e87f7081c1fd82008aeb0f7c1e689128ae3081c6b684c28ab3002c000806a8aab0c344ce45538d4a050a29ec22705320942296c2f9042627ec50f452786261b3a0e1c1c30ab1148606f84290cd9147e16e8d588a330834382450b885212a2282c48b09a9140e72c84d90b1513f61708dd3063909d60ac827489cb0bc431c44e385f6095a26fc5c7051e394226ec0df0b41136e28885bb0691136602d802f00110e1e0dd838718e9013e027836289ab11c425440098012307a268c0091529132e0048d5e83cf00240f344c380122712256c0091379121600489c887f7002470c43f9801237ea1f7c0090b09031e00480c6877b00242aa43a7801238321c7c00919c90d5e00485ce81af002406b43498012136200ec00900390cfe1fd8446804b11d42478024867b30f4447433b88f237fa143c2871a350ce648e807b11ad0c5e4f180af14990b0e28885f484eb1ad460d892483c700240f181df00b6324211cc009061e06ec1138c45143a04f41698cc7003a388c317402b801200ac4f241a5800a2e120c8cb15182a328a0b6c2991aa902862098b92812b0864669403d862203ac14c8d56802f17ac37d40098ebe005c3b284cb09aa17d4004816d06761d1c3a985eb06b208e453b8a790129005e01e8009814209d400b80088037089c6384017888605b2008c5c508f21af2004c0110eca002419e8339002e1d4c1e783c50e96320c0d280690ad21daa008c01b00221d0c161872105260fe41ab82fb1ca61dc40c886d30db6304c3318ded063e0c5c39e82130e62341c39a419183221192195c2dd051a0c6a168c2e10b390b2e1be836b15710b0e00882d10e8509d61fc876482570c240954269861631d2122c2eb12e506861758c5e82570a546ab408f8b8a390a008c0110ed602840474011802209143b2408f80221d9401ec747078e1d4a012c65f0c55006e21c872080230d5c26884c3067605b401e864f0c9a12b425580110ae206941a489d3189229cc54583b700490046175835702da00f425584ad0c9e006c0088017011e151400f8c49059639940d08e590256206463a826901ed06860d0816d08860e3c1f741a18996130c19d83390a6e0cac3a3408f858606947178c4905aa0cfa01ec08f08fe005c004806b090211f426184d50bba0d5c22a84d1034215d401e85ab0779068600880171b7e0224719403d86ae134426185750b560d2401e8bfe811f12141d3801b011e09d400880fb099613542fa8d970341121604782ed064d11ae1b98385159d023e3a9846b0996135404785f508da0e9c11c446d853a1b4211cc357067630041db8bf4811f11ac13d808f047211b439081530e5911b61ab833b163a0eec5cb42c180f6264a047c35708d609ec26884c3003600440048017011e36fc6be85ab065a15d416d82e904fe033416087210ee21d643af85eb143108e600d801101e60d5c1dc83b704722c5a235c38f0ed50ef626584d50bea13442618571034a0d2457589cf074d068600884cb0342005c0478357067630045fa8b7116660ef45dd43fd88f20f8405e8dfe875f0c440a7435794660d5c1fe8765034a15a419c833d08fe378c1d742c1898613542ef82c0858700444f28c4905860b5401081dc88b7056c49241d185d20742206c2eb15f50ff65198753078e02843a3434986921ecc3bf854f0f4d0fbe3bc87270f620fae0a98998874f17b43cd433f8042077a195ca5f14e10ca601082d50586077a12fccbb06350646237819104bd0b460b187208593362c36a42c186720cfc241840884bf11cc3a54255890a192c2b38daa849f159c33b424b8c961b2a11bc6fd0c3504b617d812c83a30a546a2419b8bd60e2a096c2dd13722732069c223050a01c62f7819a807f0b1401f403d807a01c423e84830e961d941e0875280e300f4069812d03a2006c00480cf0eb21c8411b825f0eca058c3a1830d153e01c4195423786722d4426884c3090211fc2ba8b55074e17143d341d1825a134426183390eb21c8439883ef0222) (q (ReplayFast.packedGroup 6 0x1f240c5889681e734b4079449b974224ca0c5c5950b82193c0c580b51066054c45d849b060e2e843378675183a1c6c32285790b5615142b4884b05ce189c4f485c7110e074443a418b831622c22e5c21d109517064668571879e22ea1e1c8cd11620f0c45d418b878a22ea033c313027215a417781bb0316354c4ad832900ce05c450e857083ab018c0ea45a1943a311407b44cb899626022cac5391195153614887208a730f3445d444f889e18a2297cab3088a2df21d3c311074e016c36743e582e60f92284cd8718ce37b2281c445174509ee17d8215180e197205ac47f04f5014605a805089d30a4c12f44d99b0e31fc33e405180a203da26bc69f0da61c0c18d86670c221a92191c227052e250a190c2e11aea0c841d14295856a127418382dd063a1a7c60986450c86141c60c8cfb0c5e1cbc19185c10b960a52268c64d1b7d132e2fc873a852b0eec29c401b86120a5400d434d869a3812262c4f9069d114e29785ae880f07040f243bd852a3712198c6030c510ad6198875d084e0ad21d5c54d0e1d0b2616484a8856b0ad43ae4335835a052a199c31302f2052a15ac33108a61d0419982b5077a1b1c38b8334866f17ac19b433588e611d43a4876f1c9a1da42f58c650ea10cc61988762856b0cd415a840686630cc43a283c90ea10cde1488616866b0cdc1998335092a0eaa261c4810c9a12ca24bc5d918a511be019850886a3249c1b184bd00020d42219c4810c9212ca1d0c259001d0cc61d0833108661dbc2378773079e372c3bb446f866210cc30c876e88a70bec203400f8bf2003a219c43305f610743ae8407866e0ccc229433188660cdc1998407083a10f417d83310f56114e2f58db7092a33c2198c433083a0cc2203c45308fa33b4203446784261c12229c4330eba1d5c2108330889f16fc31585450cf510ce3a08751079e101c3b4827b078a11fc3a444078e560e861d084070c921934183875100f60f3c3d1815903221c1c28087891832179c2f6869f0f3a31e418785990f2510561708e1087f3087c23d854b09f90e861fc83a1082a12dc3278740882b1da41e78750880f0fe425b43a1893a1dbc1d083f9080e11bc23d84790962117c20a84330a8a333c3818c131b661d72219c4610eae1e5c3a444158b7e1d246b08756880f04dc19b833508a61a5c38187151416180c25343a1880e1d72063c3a1018d0cc619883370b8a11e466a816887571a5c1d543f9883a110c1fc8723080f125c19b83330bd6101c20a43f98eba107424b83f9080f1b1c38b8db287f30cdc19980df082d0eae36283aa87df16fc72143e583760af411681df18b200c400e43bd889a112c1d5c5eb08290ea62198d9f06761c34227869d0cbd033e0178c99019d0e9e24f81e5029d00e623a8d8d1bd900b6016803886cb0c3c14d8cbe86af0c242708d9d032a0b342f3863f04050d2617d82e11ca611d418d860b0c22360c720420b858a082a191c69f18260bec24785950e5d001e00384d884d3001c2814239800e08e20f1c00703c50026003800883cf001c26841e5800e132a0d6c00703cd05e600384c282e7001c1fc4171800e0fba063c007018d05be00383bc823f001c1d34113800e0d5a06bc00701ad03ee0038348803b001c00e408582ae395a01cc03909d23532014c2df023d00663cb8467191d00562438634800f05c40b7800703ca182417581c707ca09a45088b8302261b9419181ad0b4e1adc042400f8bde1c9a003c01501f613140038173001e006426b816f0e7e18243a382eb06ca071c0ef817907560e941d48d37054e0a6c1508633019a177c1b48029080e102421e845f01ee337425c4029898a135c2ef8007003203340b785cf0b422d0c0148b4e808310fc0204743841a06e417b87428e8f05cc0b78d270c11042e085869e8e872c542c08c288e7b330c60d8c02895f11f421e84ae8e7717b439347398bd61c9a39bc1690e061cd66098df88e67360c6d947318cb62ea2397c47509f9060e0c186768e5b17ac6db842f18b51ca602983668e4f2e040578abe8e4311d42e38cd118ed1c7e14e85f8800b001400080f68e1f0b9c10d8e210c551bf60dd81da83ab08340ea46b3891e37da26dc13918810a0e1418a6282eb05d426d405985e2016216ac2c705a915762ae86b283ab0bdc0ea4243818a090a378c15d1ba11bb61458d788dd30a246184485854a325a16ac2d5090917966f486d28b130be404a425f84be12a20eec28503b9134e32789f084d31cbc13481e50e660d9410b8766899b187469742698e5e134c266817103ca09a41b2858883cb1cfc07dc01501f5047e08f8e1083bb088c318408599e62eac0b78cf316ea005415d81730dd20c34185860903ba071c1f2808503ca0ea459083a5171e17941ee80288dd3005432946e7888612da089c1130c11163e10a858f1849005600a8761079a1d3a127c2f3049d1b9618581128bcb17943ba46e384920aa235cc2f10d6109f6187827c8c0b0c841f64111893e12d200ac6b90c920444240800f002a12d424f86048d731d9c1e7874e8223001c00a8069022201aa35bc7330afa1d9a30cc48119d917ee6f7869e8bbb0bec5d84599852e166207dc17102de03ec38f829305f61d6c6db842f0bd61c5c33086190a4606ba26fc15513e9047e34f8c19182619fa07dc6b70e760a2408f84cd09ae) (ReplayFast.packedGroup 6 0xacc359479182c604b4437476f8eda058c1ea879111611db63cd876d07aa1e7c3ce8891116e0c3435f888102ce1c5460e876e8f3b1e743cfc34511211e7621488b70a9a21ba3b6c79b07aa1db44cc882c8f370f5445847998cea1c6c49c450b8916142a3cac29713551576250855c8eef07043bb44bb859a0afc1284407880e1ac2112c22509751e4e30e8c45047211744ff4791885217ac27145038cb21b2c281478f8be637ca3c6c27f0bd61c823c5c5f304ad15362f5854c8f03059c3c0478982ce309c42a428b82ae17ac35f85f901ea209c070828b05422d923c3c5ad0b52159c32a47838bf21ce2290c3070a411e0661388e489af17ac724434986061482198c2e105f6123c729834909ae1a846098c1d066239022fdc5fb07451dfe16f88448efb179c2bc88168a130b9c284477b830a06d21abc29b06ad18de27a84f90c6d1de62c38d688eef0c3c66d45298b0e14a2389c1950e26076a015c02100551dd617088388ee70a4c414477185be20823b6c76d0f851dbe49e8c0f10dd1db60ab882c8ed7056c0b087d2891b123424d454f8a96153c3f347678ece2bfa3b4c5790a6a16b23b3c06310751d962bd88ea8ea710c43f7473d82aa1cf208cc74f0ea503e607c81188a0b107c282442385be31721fec42307f919a60ab86688e7f0b7439f476382b22432322c2f30c89166618785988ec30a842bb455385f2154a11fc329047d1a0614586808a43055c290452d82b214b211cc2ef04711d7e50d886e8eb711d43ad475d88ea0b8412f47598eb213a23adc2e109d310e4274475985be24723abc47310b51d5617b820d19a5146616f85188ea71d4c4a7821d12351d4e10b820f125d1d3e10f82130432247a1f2ccfd0e7e2482015c1bb00550b4e00f874f05a50d7e2b4897885b314341af419d854e06ca015c19d07ca00ac16c47518ad233da3a7c5451c5d0f96117819f07c91d2e2bd87ec8e93115468847479c1624fa3a2c08b012d13c60d984f103550e3e1c781e282332cec5518ab502322aea3a0c3cd07be22fa03ec07900fa1f6239fc2e511391cee400808d0fad1cbe1e683df13151aee39786bb12011cbe03d807d11cd14a629485ac8e57128432a470b879a1c2a391cded12f91c3e21888c88e1b084c43241e7890e079a385c3d511591c1e21888b88e0b10c412f46f9879a224a375c58111cd1b9623a889c8d8b11c444a46bb80f2251a35bc3db114113c627885368d6b0f341ed83df1335010e15280428d530be43d046a58426087c3f94697843e084c479467b85522e1a333c99112d617144b3465f85f61b4c51b86da8a87150c07d43f38b8a0fca32ec3df079a0f544cf43a9817a0ea2322c56718b1133621c8431102508b611684cc8c7f0f544074635858e1e7c1c7462f8b92173e6f685ed050a36022dbc5b7028a031c1e182ed064e279c185883310c2389c61745b7818e0f0c4f845ab85da351a1e1c145018e1934465864b0b810ad626784c70be9031e06382b50c5e225a15ac1450b2a120424f870b0b2a031c15a849f078615442e788cc856b225c0af87c8822305c42d540c7828a165406382b5022212046d285650c9212d41d98a9919ce025a088c1450b2a1204063864902210ad62ca8145018e369415a806f0c922bfa13ec227033e09f2063c8cd112e031c17d88bb0af61912063c8970b2a087c45d85b70dd2031a302c34b087a0e422dbc6050c6908060ce8afc818f221c6cc87c880a30144100401993ba1e5c00c8a99018d1576559850289f7314c12784fb037604e418984cd07ee16dc0b8855d01f5184650d852e8b9701bc15a8afe8b8323341e588ba89fb11cc458418b956611145e54145919e05140c5859509fa17046d8814509fa172a2d8c30f1c0d13f60c584fd05d625cc2ca8145031613f46d888cd042e218227ec5b1112e13f4308862f82b220ca308c8331a1a1274190888689fb0514058818b0b2a011c6cc84fc8b6316c40a245cb8b962332304c15b106509b613685bb1b11170644b8219109516c644b821310c115c60458b26828b05144674551888637920a2c595031605142b888cd0c9e1b4414e871f1c4e2f420a2c897031616542d882fb117620cc24c807b02b215440a245b185c2366417d888711760a243548d768aa3306c71e45478a62158227ece270e4d126e17384d8863b0b9c24784d8856b22c4031884a8317233c0c587c8850f12740ac82f907f211ec17084fd0df20c742a885470d3e30646098ba11bea308c28385b10569062e30886090316057c2e082fb050e0864669869f183218ba143c15f05c20a1c32e869f1832126a2e0c5950b821844304818b02be0b8442582190cbe1a7c3508c13183a0bec45d863f0dd2361c44388c30cce10f41e488a48ccf0b846c388c31176199c04183c9114a0d2c70246678af236f232fc21902be0fb22e0c6110b82062a32ec2fb02be38f4195821912460c8c46e449b8936237215ac5830dd60ad2143c929050e23722e0c15f0b8119163178c150c7f30b445d4635926e22ea319c61f195118be4198707117518660bf8c0a8c2318240c5815f05c222ec24c82930642315c6a588868c1318240c5410b82161ad2304c86102be1ad434f8c130c072c5445d45df962a26822e7c3dd079e265a15ac2b50d7512ee15a84ba8b8322c4158884a829b01d406c814c8317))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0a168c1f708e21f1a0fbc2f70d8507ae1708475026e0bdc24584270d5e392c3ae82d10de216fc36a827f041a07ac3458221086e1eda0cdc15d022a010c3eb81570606066c4048475084e385c03f8800833712840cd880301e20ce43ff419b88e21b0a08ac11502ae0574021842902c6122c0cd87f105ee142c06f834906c2113423a86730ce2306434486c70d3e105c3aa88510ad218640db821307b601e41e6873d0dc207da285c19b0fe20bdc245875b1071066e214816305e227cc2ec850b05ee1fe406f8349089a066a3fcc50b05ee0f64361450b8a160c0c1b086750e36309a285c903079711c426b411582ae057402185c1022a0f2c3da87cd042a109c2854425884a1f0a285c2d10f9d0f2e40383cb100104563f88115069211d446a83cb11810456284850b0db6198c41b811510711fc6372834910511e663e687990f791fbe63d87f88b83128432c87f082af010c06385c1101e055c3f7814482af20cc0ab87c8901f010c0ae8833032222ea3f8c6cb0ab90f061e0879d91061c1c705476b8a6a0e5a3abc191117d1d4e0c888c0800f001c09947478d7e23fa395c7d10fc20c743ed4669879a20ba2c0c5810afa244a30bc331119d18460c888ac8bcb01fc423452f8dca0c0c70b807f1125142623a883888931dc465e43d988e220c21e3c475119d0e2e23a8471122d0e261c4890f078e244a1c4c3cb07b2242a128c2df0a590576429801b8036010c224815d05d211d441182511a8e21546eb8715183a0e22128c82305460ba423a8509019220ec6ad8c0d10aa0b146eb825107161c52284cd5b10be20ec28488548a0716dc264c5e51c950576021815d089211d419888568893006c22488670fde184201fc03f09cd1126021844902bb208c0ae88568893010c2248867094213243ab80f102f9132626482f90d862182264c4a1129637a43698e4b0a0a11cc4a480f11289112647388f511de0bec36184a108e611c447480f111d90d7e07182fe823339340b1401b90a6010c08c88750f721844411876b06be19a4369801b0ed60d7c21c8475079a1d1a1afce4d08910ce623986c2823321d402181191c2a0ce4264835f03d9132608c80430e56385419c84a10fe2286c222852f1c2a022c04e8b1e865f0bc419743398fe20ce426486170a061124168c47505a1185e1e688ea867321d425080f1067210e43a9433986721324281c2190c2d13261e68946867312840788e1501162c6c19c848f0d760b7c17d8cbd02fb0f342388958823312840218e150232071c264865b03da2e0c2ae879d07d2058c1d2834b172205f40bf880e8993128470a87f10a05046625080431c2a0464520424189920902482c2ed15f523964d880a88087010c0ea48d788ea1b0a3f1c1610f75123644e88931082123444a45db854209420c3c1870bb5023e4048803011e1f8a466c3c51125232e2fb88928087010c66686f89163309c2db44d7884e135a43ac1630f711fc621c84270fe1206621c8813884e1f222c2c1630b091a1e07782288c071e24301442588ea107420f84250f8e113c3e0404380861192308c3df079a257a232c3cd10b911261e689608087010c0eac3cd10e1010e0ea84490e820f6c1e68043114111260ea821308920c5425084650cba121e243856d0d0d11960b284a10c210756385844903aa1194409821302ca0bdc40a848f197a0b7c40bc3cd108d20561e6870688cb0bc42ec86dd13e61ad20eac449102a058c0b284651b6a15143db81d50f85205618a84a101e2119610981651026119436d86630eaa0c7c14987b6902711c4408c3cd117111960b283cd099a1192078c2f10bb203c436546c39c9626543694449862a128432a816516fd07b625081ed08922e8a30bc3cd123910662e386170dea1bdc3618c1d0831203e3ee8b7681cf039c51d47fd9c8a1fde1bc838107062b4a086cb3d166a0434551468d858e0b3414f827284770b742f6823b0d1a37d23f9c9f30ba2175c2b28171038616a429581e68fdf192c6b944dd860e17ac26e47e98b4a08122d1c2bd0b451e9e17187a70a311f9e4a689050322262220dc42b08351a1e1788c8083a706e43aa868703a51c4e1878712841308240de80be8f4717ac6c08c2687f70b3411583fa8e6702fc09744cb85f6359a062c8890742132a05fc0bf018a007203ec07d0fda01ec3e946998f461f0a23bc4950bd6380463e8d8687370e6c2c084768c8f171c172873288ef11dc2f583e10d32191a3cdc2e50f750fce1f083f28c4b062400e43558372083461542678e06304c3cd41fb8af61f120a6c28915e61c7433187190d121c5c34985ed06aa0abc15681fb029a099a1c4c17f0542303c1c486251c7d1ece3fb85f310291ec62f587f08f5f0a6c368440588fa10123d5c5630b5d1ea63de83a10f911e9e0f9869e85670acc6fa479984a615f43cc47918f222bfa3d2c7d108461f623d1c3c50f891e860c78ddc8c0f1c9c6288b9f0c0e2e92116c1bb061e08b2332c5250cc91e7e10b879d8d4a1fa23cdcb150f891e4603187b68e9715f43a5478f811a206a3bfcc7b0ff91c862f7872087df10a424783010be61dbc226825682c7058c32e438b983a0fba17fc2ff0bde0e2a3b7c16701c21e3a3b6c7170d8e2f022a6c4290a9913f621c82c882c70f543b681630ede13f471888af05f61e4450d877f0526) (ReplayFast.packedGroup 6 0x12ea095c00501b60164095824b004d04ae06d80050cba1b7435a411f844e138206dc48f004a036c08f88db000a19f43698c1311ba1acc5ab88d8823f036c4248471060e1b0c42540db8256009408f83d9027a2454012800501b620a416f84e30bf6179c0db413d804a047c1ec8837027a20a410d8915004a072208fc1eb02da0b7c08f843103cd047e0f5816d05be047c0f3c5fb03cd047e0f5816d05f20b7c248812b08e21354378825f0da601d413f811f0cbe0ffc1e0888082db04ac00280db0d8a05b206dc2f10546036a0f5c1ed05f207ac4638e550d3e304c35988c283db07b409e889483db11c40028b5702db00144c6830704ae382c33685e710fa03640b641eb88e210c417c82df092212a42ce86f104be19b436d821b00ea09fc06c86630fca0e8c445412b825638ac00281eb16ae0cc442041eb90a204ae012812b03d5072624782fb089104ae0f68e2b000a07bc5ab82e7092204ac26c88948257124425486d5183a0b9c3158e430da6306409b82f90b3a1bc43ae8c05039201d406c86950692096c09541ef892212a436d86630da630640028b57113a0b7c3788c0500ea03641a483a3111907b671580050e1e2d5c198898c83d720e418e8830838710c4424415188ea214209ecb57000904ae2e288848243171444a41159b8a195206dc64b1a7502161138c17017e01ce09e8776804b00146588025004f1e0c063402586263034002c233022a00142508025004e0ef42fe82d3188900960028233022a128416885fd004e311450a80250f261952012c0050942196c01284971566284a013c0050f0616da012c65b092e1112002c025000a058c4094005804a00140a84025804e0094409402781b612840138085011e009424881eb09521b4c609807281e3382c3de40db800a00943da408f9c9a03c2042c025010a04840028233022a1cac24884a90daa307406d808f0242124425486d3060e33f412f865f04fe0ffc3de412188ea11c440e40db810a00940f580050f6a124425486d3182630646e38cfb094e308c06c85e702560eec1454085804e08cc0288114804b10e404280db0242394c4f48233022a21f418788410466009408a40db810a27a406d8085133204840138233022a12840e181ed01e207ba0f6c47113d2079e1918884838727a418384911c2e32cc27480750af233f416f81c30aca20fc102819f03cd036e09084a101b603c444e40db810a0c1c09080270466045444e86c50aca19b4659825701b215e42f381c310fa09f40f34085810a048406d41b78b32209a06dc0051ca620a2042c121000a036c25080f11212142404240db87b220a4042c2fb091e1dc4274402588ea124425486d31826129c2f486d5183a02141738e43004a170c2a480da824310e435f8233022a0c2c0f68229092211d425486d31826129c61186d5183a02142f48883107e15fc17386130b86036e6098c19026e0c1c1308dc71846129c0db80db0a0e0484112869484531afc0f68475000a1a0c41342078e7205120f6c6bf03da009c72689e9111907b60138e4d000a142421c8e0b0e8d07963eb87a50fbd05be63d8884804f009c0f281630ae612843e687c30a9e05bc39841e58b8205be35f802702c61ea20a8c16305ee123c25481630da6304c3da80739b661f22034c0731bb5009e03481510d960014119811502de06541878795004e061e66c8d2482df1e0c0a2406980d2054625082d10cb215720a4c37517d104465718aad08262b62065c14b029e34141d94009876600cc3a44005800a0bfc09c8233022a00240f6855d142e032c0b18783188a01bc3c887c281971e0c343834b09060c4c08885d307c616f420480cb066605e40f2827119c50446294816f08a60442004c009016f058c1e6863e80130024034c4a105a201a2036c3cd118101a60788654805b0b340c382d4801308cc08a800901020c4c0168195052e1e546e681e4805b12841198115000a00b432a805185e21fca016c2ff15660014245864b1c5612a41e6828a801308cc08a800506261284168865505e227cc2eb85d102e2081c3bc82d4800b197419c8005001208cc08a81ed0aba0da41a583e904522e440bc802d030a2dda004c233022a0ce44068005010602041898139029217040f6855d142e0da41a583e9090616845c8802d16ee26c40c28179001202dc6258409073e13cc1d840058466045419c880d0b8207b42ae8005004f16640ca86d7040900161b48233022a0c4c0a88461142e2e0c0a580050f5a014426d858500d20e941a58ca715fe2e4403684f7004e2dda1a4c2970fc90ce625082d10cb10146166805085ff031c168c2331aa20452145c6d318261c8c238879c83df0f1c30b8896823f0bc42b289f30bae17440b881c3040a16a428a811e8317055c0ae8043022a062c70a81ef0d7e1ef430787c483df1ed40c5c28b1c29045608a86bf031507ae23a87ce831707ac08a815702ba010c0c581ef06061dfc23a82d083df1f543f082fd11ad062e17f85f901ea1284125864b088a2acc19c818b16d62fe428284130da62fb46098c89176e07bc1ae43398fde1f6a17fc7990f690b463de80e30d5507de12980e318321b4c725844d09460bfa0f5c157022a010c4cc86bf07de209a0cdc6d318261e0208ac15d02ae04540cd80430f6a07ac3e782d1094207dc07882f788e6)) (q (ReplayFast.packedGroup 6 0x24ea074c2330315032e07e816280770b341364009902e1c2c004803b01960b9c2208475089e1c0c609862301d236cc0a240cb829601b43a0811501d2056c4c783d50195052e3a081151c9a01b201dc3db079a2282004c03b0012212201fc15b1c35002601f80090076006c41e88511b3e1c0c6098307028336dc425403f8076050408a82ed022a00ec0e185c90b9e00fa0a0c01b1079002600488210077204401d8145003615dc08a80090282052c2e6812b015a02c4564414b8916006c0a5819a8283051420f847102da21ec41c85051c36050436941b78b021d9201dc741007610c40ad81151c9a01bc32584711c36263c3b3885a80771d0401d81151c9a01bc3258009152627bc57f82e30c960bb4304898f1ac6208c41381b9044600e417e8661057100ee08a84710012006c0a5803b0862386c4c7815c8283219c0a0829d07fd066e00d849b10f50646726864b0c6e0d3a0c2c7031b4105b60ad883882af056c41b415182a22c240e78b0282a32ed41238bc68297056c4124007800e04d20a0c8c90c5e223209ec53b0b060e74377412f9bd21a7a095c2350a09045638586f9102e123c3a080091b82006c16f80e90432162429686a70cea1a743b188710e9a0a544608565022a006435b411591721c1c26a40e9801219a2072c08d1125038e0c888a08197184442d4095812a0572060c12d10d9025609688608077006c412400980760c3400483c3190e051201dc009018d009611182810c610026385874100763934004801b07b60f340ea806d004a03ac14e80951141009601288828077006c1e68871079a00ec4494095888204ca00cc4410031023e096887080a31474379403b82ca04b201cc5c9011d00264088051012a010c2388009091e00ec40a80c109521b5460e8d9f0b5600e442840c1801202542478471102a12a43698c130c061e244304051812a0bec02840bf853e367204ac53900121e0c04a86f908e2123c40a84a901d61b4c6098356812b002400d812d03a9020e096804280a3010c00482dd091e11c4147870480772104465885680130024385403990ce17dc4604025884e00ea004c4a51022006c00487411c9a0094075829d028a0f8440a81d500da0cec05d812e804b393400d81d5079a220c01c88c08013031c00d8083083e0f843a0802501d60024028833b01761e34097408382ca21aa028c16511390026012831101d61594004402580a2059c2f987150e2e3074363866103e2036404180431b3e02544338025113902562b28009057627cc2df808f850a25a2041c01b062600242a2856507ca18ac036403b850a1c82012c7150e3a30743318d9f10a2223414085188037006c01d8cef004901fe17d8c6b105d00ee0128233003637040218cb10036128401d8655004a031c2f585f900b302c45e84009829e0024065405182ca21f201dc025003608cc6e0804306261d04152805100de00ec4ec85d91b6a139c060855f02f20fea01dc2330086014402c80e901ca2bd4152808102f202fc0c2877b1bfa00ea02cc2a50626052c04080830e65006e119805905d208cc15180e3011e02543118233094201fc00d88210bee20ba071cce10085025628d808f1072025472680db87aa20b204ac575011f056c012407f8546045419640599aa2062a01fcc5f107d00b60b68848804b08cc012804300b200fc284802c80b3016423980db007e08cc0128043000a128441686dd011e0e2202cc233004a055c2138233004a010c01f800501b601640ab848b033612a201fc233004a055c213807f08ea025401f8233004a006c37281510eaa1a7c60c8ca3118101fe119802502ae122c25486db0cc6006c1818e1700fe025401f88470eaa14ba04ac233004a055c2138005007e025423a8d5b0255025611980050546036c012801b0606032465c866c807f08cc00280db007e36d42a280590bb20bc4012801b060604dc0648157012a038c0dc8755041a0b7c0e9869f0d2a05dc62340e383ee20fa01fc00501b6128412582a3007d036e11980250086055c245814101b60e2c48a813d0951036e0a08233004a055c715842701b608cc012801b0282055c24584a90daa1b6c60e866301c61d5424640e390a221240b4884081b708cc0128157084e08cc00281411c56009400d830302ae122c254866d0daa036407185b501b602ec6ad888d07e622120a0c233004a055c021814100360f2c41841418466009400d8141036e11c436288490eaa1a7c60c8ca3117106de119802502ae20540a0801b0606122c70b84a900fe1b6c33181b70eaa224a0dbc233004a205400d83030bca385a0cbc079132505b612886c4828308cc012801b06060bc40ab8c5f102a1b0c226847106be221209ec6d31826309c00d40db854604ba016c233004a055c26b801a804b00b406d8025027a208416f81410a120cc441c4141800a01642fd8826827b00b4002802516ae20a2095c88d03ee233a04ac87d03ee225a016c12b01b600b417c813d18321a7c0a28141012a05420a0c6d31c9504f600282a5019232e4602402d825605140168475064631ec446402d82560514725812b092200143698c19028a094c09e887d000a0a9406d80c9005904f6152813c805b0c2c1748c131832098433f8197005904f6113830f032a1bfc60b82731b9e007406c81c10d5a0502016c02d0ba6) (q (ReplayFast.packedGroup 6 0x3ea009c17f05de31341048d40801700140b1809902ba05ec0cf8081001615142b3856903261cfc4e085c70c5a1c0c6098d7701962572005c1630132026c0cb8081002605ec00b800b071e0bcc02c4017800a058c0cb809b01320204009817b033e237c0ae801d009a016417989a719d2314c2df801703be05dc320823b0141005e04c816303ae06fc0d780c70a56044c00b4059833e17b40ae8655032601642e389111a0602ac5e7408182f6065c04d816303760c4c0bc83f70bf200f404080b919ea05cc05240b985e60162052c1bb19ea19dc0c181710346080a040c0050626065c04d8081035a053c230816302f600f42fc80c707ee05e40dd809911be2efc0528017161a02e467482bd046215a42b581710a8505ee0cb809b02f61bfc0bc417b81d60a7c0b181bd02f609e411785f51a1e14ac3c341bd82c6031c04c815d031e02c400285eb0a3e07f44a641978136065c14f859f00070654001419f800a22220cbc09b02c6065a055c0ab15dd065e00281811a7e17e402c824f0005026e0028deb018a17e401e809a802f001444c8005092a231400b8876813300140b180611b2624d40cb81611bd617e469f819f0c32159c32a8bd101322cca0cfc2c7037a0cd20b0c19702c206ec0de80131c3a00720cbc2ef054a2dcc12184850a5608ac0b94193800a234a0b6c00511a1058e1538c611ade0b14163816302fe332c60589b70ca1058e00282451c9e0a9c206816d02c6246400288f1000a085c5bd8c9b11fa0a1447b4163881a393c122816d02c6059410b803d0bf22b2c049857082db10347278245054e380c0b6416f99f2025a0b6c005028a0594444883512ae21da0b2c00510c5058630c8a0f189902860028898808b0114050872682bb001443b415781b230e200ac565002a1d2423783b2829b005c42540838106052a09ec7fd0fee0e141be8be0827700142284119800a1f9a02cc65500b103c62dd85870be903a60ca87fa81b708540a640cb850a07ca05bc00512fe0f144bd4095800a24d2042c495002d020e34f8c190ec500f60028d3e80370f84210833a8013026c3934005800a059401e800900361be203bc57906c9006e041830b000a128465a813900ee1f8c00d81bb1a6636fc11f8751016d01de03b81f68107001404180e90fc601de311807681071ee404a81ea80ef15340a240098df2002401e82eb0c4605140028d470bf201b62f5803f816202b4565403d800a058401e87cf007e227201ec03d000a1284036863b068a32d2036c03d14921be201fc16d081a002201ec00502c21cbc0418009081a00141ef8156805b0cdc37a86f718261a3c11e8642800b01b400d8005005a06ec01f8313032e0bbc35880eb053200f40c989aa807f01dc0368005010a00fc1d0882680ef01dc036800508ea082a042c06d003600140168b57094217f40e4407780da006c002803f005a2d5c0658077107220a40398a1b05f60f64042407780da006c0168593000a00fc0f48c7b01b60e942b483290392223424b807702dd036e0368005007e0c1c00d823303a61b0a065c06d000a006c0168b570942032c41c848701b5032e036801b000a00b45ab84a1007e31ec06584870cae28f444640cb80da001401f8c7b019622041e9888a819701b4002801b005a01cc46a83d3116d01ce30e813b00e501b60ea80cb103201b2065c06d084e00fa036c06d08ea123c164406d80da057409e8197019604643a040cb81e2032c7268082832f17e439c803e82fb0f0c193415d827a0bb4496802c827b1be409680c68257304c63588b881070f7c3e640438f1e1f82015c1bb061e18cc0b881bb061e18cc63a819f005605cc0ef403f8b6e0022016c12b01061d0408c802d079a00fc021412b879a00b40218893025a22ea01fc03f1181020e1e687c50106002417585b71a8e1e0a04ac47505ca171c133862881070f343e286f9001216dc041802d805a19a2042c9150f16209a01fc475091e13f2016c465005a0514042845b0cde30741ea80e9012a11d401f85210f36109204ac02d0ea5021601680090b6e02140ae886708ea191a016c02d027a04ac04a85b702f9025604a82551c9a00240f3412b827a04ac0cb817d818e192c72685ca8257065c2db408588b619d438d8084805b00b40be83cd1022057409585b7001225841d487b882fb00b4715803f079a13347158303044a0022016c13d041a08a4726802d02fa086a016c0090922116c1e68c190da6133401f84d5005908a618385b7032e05f436142258d8616da10dc009060e12441e687ed0eb2251a106c0b7115e082e2818008827b15d4105820d10c901de1838491026e11c420f83e1079a095c70b8cb31a8617c403b813c841b0234105885c82570574433812b10bd082e105845b0cea1c6c64d85de8417116c33a871b060636da042c8b1001101ce177829900e602141138d41182e1892102c219043e23820fbc3cd0f8900ee01d820a83e317ac71341ef817a22520f6c2910f45025604a885683d703a43dd41e7819613220dbc581036e23ca0e9c4731c621d7c45741c9853208e200bc421002d021614c8084821b15bc08641c38926106a0e0c28f0f4d06e623c83f2833712543b7418b8b261e7a01dc1930075058e0ab88d0823303f408c415b892a1a6a0a5c1590b11032e06582f6827704ec116411582ba) (ReplayFast.packedGroup 6 0x572031ca49001605ec0ae82a500c6067c037817f03c617b42fc8b0c80c705ec00582a5008201bc10c80631609026e04d80fd0c760012052c06f15f2078c03181728137064c0b6809b068a060204dc0fd02da04fc05281790972263c0308e4d016e0d0c2f68115060a026a0bcc18302a601841a18178814b07fc052819701fa04fc3ee806103460a3433d40a5827e03f40fe87dd03fe065c0d6806103460cac34f8c190ec602920ffc0fd027e1f744f441fd82da192c0c941e9859a07fa0ebc19505360c3c1968c5f057e0bb40f4820283a70a6c27040ef86221ac40a780ef0c6905260e9814903ae2b620fbc5f9042207c439341f38b8e172446441ef81a20fd46b841ed898239820f5c2411a2907a60d985a50ca1051e0a38c208197147c063406380c6032a087c10f020e2ce207fcaa901fe2ac20f3c1ef10d5078e031801a81b7216406d88a8838305740b2819f012a002c0e0804083bf164c04a416b852e05aa080cb6d15d204045a941d783a60dcc57041d382920e041b88ada82930e141c18148822f115c6a7410d83a60dec23541058ade04340828101022e2d6a082cabb020a2aaa0e9c1d306fa0dac56d41d395a60dd45ed41c388b233120dec45918d9056e0ad8db6833721e405e88c6829b0bec15940f7852203da0a0c5c705c210542a981bd0d4104de24084e4809700cc66f4039896e3404258401b8096044c00d81c31042127c02088410986214472c80d900721edc0eb884b01ef12542f5842f08310106020884f009600e43db82dd02be3024423404185f6006c02581130386208424f84331bca2144422847b18ee1c0c60981408073212c02581c31042044c6cc883f0446127c0eb863101b239640a78841062638e428f401b8096070c41081130082212400d87b71b3220fc42580391afe059a00dc04b0082006c4244041822603dc20e804b0386208424f8041087a212c3db8843092a0a0c0eb85eb107e0c440a780d90832214432686491082213c17d85250e5903de20e804b0226070c4108137109e05342ad843d0f6e212c42181d70a4a03dc39682fb108105364248137109e012c425849503361edc00dc0bd1096125402581c31042044c0a6801b10821554428419b8096070c41081131b32110c41f8843050a17243324137883a012c0e188210226066c3db8d990ab620fc424884b026e17cc24a86fb1081066e08981c31042127c68584b508fa212402582330336212a07bc1c31042044c72c80d90096212c2aa81d7092a17ac20c88508097212c0e188210226127c02580f710a2211c4208737109217840e940f7908e03dc0898649079e213a0ecc481096903de0258841107a044c0e18821093e211c24c80f702be1edc6cc855b107e212414485ed1bea1c5438b8c1d0cc205a4428848105e218e425985bf1b5903de42384990096210417d81c31042044c07b885119fa0c8441f8d990f6e0a4c18d869f182637e442540f7908e0f3c427883d065e0f1442240c3892a1db46fa404b907a012c35f883e8097044c0e18821107a212c2f584950b16396402580d9061a0c040b387170d261b1c3308e011092030c60687b68187096417480fd0dda1a0407b82210b7e030c2ed41d7838620840898291050a1edc6cc883e8387212c1838db70e3619d40eb88410386213c1e7884683af1d8c42341d581be36cc0adc6c902b5047e14b811e838704fc0ea81c30f6d075608981370c9e16e20e1c1130c9e2084425813701be12dc21e8847108617ac6d986c90385074e1e48842833721441fe883c826f044c32788490336075441081370616263c4a881d310a10756089864f10963964186855501b22544428883d05ca11da0cdc84b1092066c3db41378226193c09b87b70dce210c0ea88511c9a21141df884683ab044c0e982a30da1074e4248479107a191c42541378226193c07e813710a212740e94137907621247268845093a0c0c09b88470736212a0e9c8490f6e188c2e28da3107e074441e80d10aee202a0cdc3e10226193c21a819b107e074441e85c907fa07b4428898f107506fe3cb84610bc106f62258dc882f702840bd8289033d05ee05081bd037e0a3c0bd863b00c106fe05081bf051e05720dfc227014209fc04a80611b2603ac61a8deb09c2122403a816102ca02ac1aa811282e30c3c0ca80eb1a461a341178e070a8e05c208ccd93023106f614980a08377187431e8db507cd031630e82f10d620c4424f81390902089c26784c70a7e15042fa863d1b6a0f9c14b8276800b00140624061800a01820d6c0051369068e0028964832f00144b84183800a26120c0c005106905fe002898682f700143fa4179800a25ba0bbc0050f9505ce00289308227001442640fb800a229a065c005116502ae00288bc814b00144bf409b800a25b2040c91118e501ae0808b40803f02a400f82eb05de07640ca81af035601ac040829f04fe148c04d88b707ae235204dc0ab0d32171c05280cb116a11ec04d8a0a8197152c05cc3cf115902ae43783d710f1029634c82db0c4e026e38486610c3610bc0a2408191360f5c448406b803e07640ca81af0a6a00ae015805991420f1444f402b87a20f24456401f8dfa016c0dd8059003e077c018806a803f15142b1801f0055016668386fd032a06ec2ac8cc919d2078c0c08d2109d606ba00bc61f0c42)))) (q (q (ReplayFast.packedGroup 6 0x5ec00980e90e8a14c414f843f014a065437f80ed035613fc00b818d003a369437e805f003e016c6414017806205fa009c52b053e03a40098017014a16640ca81291a2a06ac25d88e503b5005e05486cd012d004e298852b002e313c0e48013033205ba0bdc1f7004e0a7c0ca856109e214442878d3080c703a46c9806102f6324c14f8063018d05e655b8abd02f22ae20fecd3500b905fe6ef8090823b047444840f1905e02fe0ac8892814b029405f80f109c103a60bf8d990bf203a20fbc1f703f3226c10b885683ef087c0964193841e006a0bfc17f0326058c0b282130141064e0bf801b041e05920bfc17f012a366405885f90e4e17ac0fb417f816205fc0c986d1131e1c7c103419382fe3664058802682ff02c40b88004804b00945c6817f172900960c98025171107de06383c31add079e0c181ad1589068e0008352823b056441641118bd60512084c1a30221041e0848b69020e2b8a084c727023a042455741e3834e032a079c1a5153203ca0efc2e70035073e36f81ce83b317ac0ec41dd915a22fc1fc88c083b335ec4494151912a0564418412182b2048444e40eb82a2060c075414d892a17ac0a641cf86d20d6a012c37f004907361e4802483970f7401241c186fa00920dcc37b004906b61c18024834710b40124197885600920c9c3770049063e1ba8024830b0dcc012418386e200920bfc36f004905e61b6802482e70dac0124141870a0092087c381004900ee167803a80231084008409b85be026a07fc10f01fd03161478140801703140054013854a004a0b6c1e70f7d04ee1c6813a82b70bec0ad4137826e002a0b3c0010699058613a8286829f005c2564149824e044a09ec37900490116022834682771a6421f8cae825b1c3444d405780ae0092008c0110372171423c82ab0d82369a02cc13100b104662928024822b21943ab88368217042c0124113827a0e64012410b8596042a086c3590049042e55b8375171100f62fc803d01c503ee2f580e281d70b5c0758b01039a2c3a075c1cb039e2eca074c1f101c700fc39340cb872e0524012409b843237c2044c15d025a028202ec393021a0092005c6230016017403086bf0c750176178861d0136032c14c83110d6237ac075805d1c4607a404440cb8c46002e0ef800a813701846c9809b0546032c055c5f70155036e24a85eb085e1faa065cdc502c903060b280ab0e86006a05bc43b004900b6148842f0bd61254016408187722e5a033c5eb018d01660828698804b03ec02c88ab004a084441580670c9a192444788a9093a020443682dd051e366c62b4081816e009441580fb00b222ac0338307093a1924326888f0422030443f82890bda1c9c6fa814d01021c5c15682df0d260994421818f056d030605b8025105603ec02c88ab00ce0c1c24e864911521934447821105320c8c42c8c2504f615f410a8719055e0b7c34481f90f42210a05bc025105603ec02c88ab00ce192445487c1016e30ec34f40b7804a20ac07d80591156019c32488a90422193444782930b1e21644f4887f060e0cac0654067804a20ac10880fb00b222ac033888f016e370c3e08999114902de01281f680cf009410880c100ce02da060c025042221b409688a480cf00941088067170e20ac02c88ab0d960a6445187c109ba2292033c02510560844144828f10fe21b41918066804b03ec0608d9910fe0164455848101b622942f7849f096610742aa888f05120bd405b8495004a1fac16d8de681b703ec02c88ab0aaa223c0608d9910fe0a2417a849f0c92036c4548313043e22940a784cb01b20ab431840c181f601644558555111e1f0419e80c10c9222a410f83ed0d3e304c49b88a0818303ec24f805903b222aa02cc059111e0304415830d01c6303c43640e380b2223c07d80c11056396406c88a501c61f046cc81dd10fd038e02c888f01f603044158e5901b203dc45240c1914a04fc10880c118f621fa060c13f0422229402c888f01f60c1c6d989990e2a1c6c60987c1183a19d414e8dc701b20304451843f0265030645285eb0e4e07b431183e9002206146c38c85017621b416d853c80cf038c42c40598c46310c45280e9092a044c02c882b0a5a31ec42c8d0d10fd016602c81151152044c45280e91142042c42c80670181045645280e90c46310c60488a082272294074801b043217ac12e40e9862a0cf407d8211093e30d443f862318860a24012c315067a03ec108849f186a21fc0b3871d0cc6119c2658859043e086418985271152210c72d816101b2009443640d3892a17ac149814c81970c8c43640b78bf236bc39340a5861e03a204dc11302c612e2031c15d033e034c0c040418c9e1b9a005c09b02ee064c0b6800b1c9a01040bd806309f60294152819f0bda17e40658bbe814b00f4726806309f602dc00d817b022a0bec10c80a4822b393405040b782760282052c3190d3e304c320864280c7393403180a10132029416e815c814b05ec055819f03823652031c165015617dc00d404182da064c0208004801705b40c9800b0082292403180b70c8a0294065c0a10432006a05bc0b70231018e0b681930ab2002c6738097008329246c9400b832605b44828063022a002c0b980410432032a0b9c90501410456050817b033e0b746ca80aa816f02ac05b86e904260592031c06300c2) (ReplayFast.packedGroup 6 0x30cc00980070226096c11b83631aca13d42b4800102623764064818d035d00f6075818a800f004c00340338066060c13b403383ce2e4a00ac1850585001e00a81731a3200f401980cb1c6e08e40ff817b00ba0194025808b009a0e1c0d480068097005402581c680bb00540e381730e4a012e54e80af013a060c54d403d82e6012c0654015802a2a641b1401584d234d40938d488027004c07b803c8027083410a8013002a031c085828300b9042e06385eb02210056009820d040e06440fe85ac8027094c06380130bd6083409380fd027600540e785f8802b083400b401382c200541058012802b042c1068215002a3894262825500250056106821503d6005401e4191841a08540c8803c8217083408540e38bf2145c2fa830f0b2100f60a285eb0026083407185f9007a073e112818f839a03c2088c20d045e076a009c1110e4e17e401e8145041a0734009889304ba23020b0c20d045e049c094414f97ea063c57840f7841a08540f5820b002b00540fd40e9840e224a015c161017220bc015820901d2088446040e981d208cc186804101b223ec34c887101ee22ea074c89301d2057c0bf81fe81d3224c17d8209047622e44d68893115a0ac400d8209047622e409c80e904261a6442e81cf12f2175418985290aae053c4384161817204fc14380f100561d344568893051223040b0809d0ed235aa144c22d0036022445d821903010a1e18380b90056010434c815312c622ea05cc287017222d2143c3c507ae22fa136c1cb0f9906161f185b304a105760c2818f02822e52094c12902b9037613680dc850b2b5c0a08be483e708241d7408783e621cc2e2887a809b01340434283869e07b42f5827d84fa2b9c0c78bee83b7049c6c881da8503054c4194129828204a20c2cabd030a2ae213dc27b0502063c5744281830a09ea0d1c3630346249a117c215045e0d8c0d1c4bd034509f60c2814115b9005e00b81c1031e2f7213dcbf102822b7a13bc185173503763e480dd110d09d613a81ad03062b7a13acae5031e2fb206bc1f701ad0386289817881bb038406e883284db038406f88268203050408042698ab20d8a132c15910ad06662d38c7282e706641328ad102e62b6212dc351029104f609e825a84cf03c42bd801c84cb063c0e08bd884c324041e7890684bf022434841b3991606ca08ec11d078a03c212dcb8b02e62e4a12bc2090dd6240201ec46d0079095669e803c82ff05fc01e42539b6200f2020c041007904ee09d803c84a3101401e41ef83de00f2127c555007906fe0df803c8387070c01e4117822e00f20dec1bd007900e601c803c84971b9c01e42478f5e00f2122c4d10079090e269803c8483154401e423f874e00f211ecde5007908ee257803c84731af401e42378bfe00f211ac2690079011e023803c8467396401e42318b1600f2117ce2d007908b66d2803c84571b3c01e42299a1200f2112cd990079088e368803c8443342c01e421b8bc200f210bc4ab0079085621f803c842310f401e420f88fa00f2106c4430079082e324803c8413127c01e42078c9e00f2101c64d007907fe25b803c83f712d401e41f7890200f20f5c47f007904f60c1813d1711079e0878b94830317ac0c041db83b607040dc8ae683b72f8c0a08ad483af181401e41d1861230446a341cf8a621eaa0e3c1e7158e063c5e1403b8dae00ea0dac42f16b500d60d581b3006a25da0d8c5f901f5067e2f58106833306b40c1813d159d05be0b78c7283272d9c2088bf48317078400d40498092073a0c0c49505f6301c6fa417f88861f242218699087a05fc3248565038634e41c685ae82ff1f1c05a87cf0e6e1efa0bdc16f0769041e083872682f305bc29b417786160c9436c8c5482e3012416c416f8a6205bc29981cd117d05be29981ca82cb0eec1db8b1c82c711e41d5415d956e06e455e412983822e32060c785135102ae5768bfb031e049c5f940a19b2234d46b28afc813302640b9818f15ad026656f81c117bd02561448dd481130b7c00d4063817a2092030c14117ed00f6055803d00c202242ca403d815618ec01e815d0156018c09480a0807b02ac31d803d0132006a01ec0ab0142071c01e819f02c6057403080950c76364c6f5807502e20302092c0570249058e05580a1043204a628f8594807b096401e40ab807a0a6c18480ab03ae0592055c0ab18c6006a08dc5c7051e08dc18f40b58d32046c72687cf0d32046c72681450bd602d43e281770c9e36cc38d867502c607442fc812917a1058e34c811b1c9a051405a85eb0f8a05dc32787bb0b8e058c5e781eb17a1058e6d9871b0cea04a60588ba0816b1a6408d8177016a1ed208dc7c5079e1f3202ac5b31a39010e34c8055023636fc67587cd03f61cec02182e1025230243ec412998461c74331821f1c79046e2c6808b00fa2c8c65b874b166103b60c586a5100d02961138599032a101c4c18cad0361017e3ec87d708461f4202dc0b1167d00c607b886a804f009c018841108262ca2018c11b1625009e5958b2d081e2c62012c0b119250016058801f000a0a9c196864d0221007e2fc8726800b02c4002801f01620094031880502c900960748180803f018c0b18192802702c4009401d9136056441b401795aa05cc56e4013804e018c21f829f002606cc0da8c3309fe00940bc401380c6)) (q (ReplayFast.packedGroup 6 0x424484a70e3619d40a180d9032a00ea017c013018e08241f5807c804f01d400bc013018e00344c940138002031c10485eb19d61c9c2fc8013005e005c013805d01a6060410987d2805f17e41048d0f01c616442dd819504e6061c37e802981e638ca013c0c70bd6082467587270bf2000400b808b0d76095c5904013818e17ac1048ceb0e4e17e436b826119d6004c23487b4802f08246de85b1030e07a2009c2051a0e1a5a000c001004e085c01480130052009c10b8017041233ac0bf804303c9004e1048831105e20a400983cf106d00a6063827f041233ac00b80270052266439d803c8053085c104814d133202240bf8042804f005c1048ceb000207fc0138029041614d4017851d00d500be104802719d61bcc04b4029804e082467580290b36025a014c2090452009c6758001005e00a41b386f300a6269402c8c5315320242014c02f004e08246758028805f07fc137802f0e9202e2017c027041233ac00084f9005e0aa402a80d10bc6382463783670de6014c1008105016500be1048297049203d408287a8805314743034027841233ac0138187012d009e06580170a6a078c104822919d609fc06380450bf21b5c65680b904b2314c01387cd0166006c02f80290e75009e063842f17262de428680710091005e0008447041233ac06381ff002e04f4019824d195e38dc2778237034a066402240178346052200ac217013900361048cea800302640008217042200da000c001002a0264089800d06961a640338106801b031c0cf80cb124e013c0638209001a1de403e819707290036065804f1916082405980a119d61ea2000c01508be17e40658c8d0a3a00340008d15004e094200ac099018e082400b859b008a005c1048ddf19b217e400a8027852e033200bc45508be005c0f68cad0802009c639834b0171009e00b8209005614d46c88ceb03fe169404040178132031c1048017034e02dc05a802b0a5614d40368927005e1fa401340b5881602d205bc45508be10043718402816b031c1048044802f026406380b5002e1a6405b81d704d902de22a845f01c2102c05b8400802f031c04c80b508aa117c00b80e10816100405c80b788c21e5c13781fe802f005c05c834b00ae042205ac209005614ac29a8713124e009a04cc20901ea09ac04c80c681671f34104808b0b1a1d2c03e80ed164902be2f580a2815b104406340ab8012111a053c15f1129028e051809f000a0372051c5f9000a03d45b180af155d02060b2808116410266675873880e30edc5ae840f173901ae70f860680c300ac45f4037806e0184291892704f5018601b80610282148c13d851d15e206e456b806b0c022bba035c0091a5100de01b8ae9013a01ac049817880d7145428785130a222b045768adf029e098c1db841300e100de0518037024e026201bc061001200dc049826c806f0274030803701fe01aa051c1c1050a09ec030800918660cfc5dc8101009e364469a8b2f17fa02ac1dd81f50f6602843d8406184ea049c030810f035a2ba2030c275024e0184572409f800a02d204ecab1015a2d82049c1cd005501c668b8d1302e101b6086802a80270a4c02e883300ca0bec06d8085002616fc09b882480cb17ac23b80110206286202ec089045a1dd2013c02700fa0ee42f5842f17d501365cd8597173900ee13c8cff0b4600ea022cceb0089011e05b8124802f0e440b94009800a031c2f5820d000e0024070816f042a005c126804c8013083410a800902ba068c0944009841a011c00280c7041a17ac0044047808e00140c740358412028a017c19317d90026088827c800b001c002820d039a072c45f4005800a06740028c8b01950016003806d006a0014184829d01ce04d435f81d10a2a05e405c81d702ce0352002c06d006a07fc15381350786002400285eb0e4e2b2c04f809316162c9c0178ce880130a9c01a81ff000e00240bc86d90a2a05dc02e800500c900261538135026602cc0eb81670012354406a40358bf20a746a3813502660bac13886bf006901b628982a70e5204ca026c04d0e4d01962fc8bc9177a182c5e6405d9b0a15ec2be885c80830a9410a8c3680570174104804103f607ac015405d800e1f14025882f133222ea025c153105d010610380410096057c449404b800e1f12020c20b000e03a4025881b0082268a025c0e905c2001c45d80d30f89010606982e11181002610680091a560824186823d064a0bac03780a880130f0c2f58008807b05fc3e64019800e1a640bf823c8027137c41c400780ba001c02080131052006402e800700820474009803c8033004c02e8007008201944148007041a07fc10581bd0082012c02e85eb03d6004c253889d0e2a16d460e80190ad206fc1d6815102420d041f0847908420fc200cc007041a045c0f580410036077c655889506960064511840080cb004c02e8007008220a401ec007008207640254013800e00f402e8007009601c429a8013013a17e40d9827f00da0192038c00700e209fc29a81b3002501c6038809d800e14d4009829f036501c60258159000e14d400981b3054a01c40258159029901c615682dd00e221a2032c7750299017611281b10095013605380ad152d012e0038041018d00f6105824a8027001c106876a800f004c00381ff009605cc06585a7046e327c01e404b824e) (q (ReplayFast.packedGroup 6 0x43e24003813e00060018001000a17e412780fb0289001600180150001000e00086bf0006000414d800b01f2084402b81cb006e0a440128ac2800700040028231000e0034054823f1362000c0d5400d85360002003c1a10001001600086bf001a000414d80051062002c0078001104a20cc2e48b4b000e17ac5a6400f800a018a006c0010d7e0014148882480170004005800d0d7e0052006c001001600540d080fd0e0202a2005c001046a02a2003ce090aee12fc176820301ad000600380130001001e00780070526031c0af800d008e036400580350095002e0af8468800f072c0194001800203f46758005000220c40038011107220a4017800b02d1004600287730003000400d8011000e0f3c4608001003600441e780170526057c0b188b8802f000400d8011079e224a008c007006600ec018815f052608647108caa800300040f58007003200aa005cc3f0d0900060638007001600442bb8023000205ac07e80cf03c100460f980fd00220bbc14b801680030bbc01081890001005e113898300d10046008800702be029c43583fd11390046003808700322eb2003c0070022233444840118526057c008803b05f61a14095869e80230044063800b0bd600a40614011800a0a4c0af802f0d0a1a7c609800500fe00ba003c00f000e007c063800b083a07cc06c801102be0a4c00684690246087c022401181fa2254435816d092a17ac14885c9005a0aac3f5400f800a03f4414802f19d6087c23480c6800f001c005c0c703e217e4393815f014e330443e400782720bc430e81f7062207cc00880070456207c021800b0ada0712006c7350cd5001e007811e800b001c1e7800d000e01ec09f804f000a00cc00e8083003601242768d0d0079003600b800d004e00ca006c00702a6005c5d08c190d3e01ec276803d1ad615e409f80491a0e0032013c153000e04fc00b804900f613b401e85010bce01dc6b5401782a60234003400d87da00fc3548323006d001e02680bf000e0034030801b1126087417c89ad1172004c0e54007804e1f1400280bf1126018410f800d05c238d4351866105f226b445c8623000e005c020811910e2046c062828f0b8e02b430a402780c201444498027018d01460a9806100a20c2c0a989e913aa0654441400d9182003402980050f8a018400d81531936091442e405380c2014c05f8050804f0a4c10f802680a7006c45d80bf133231ec44188930f8a01cc047405199362172006c04d017e224c0a5869f1826306410c82df093a00346e38cfb124a37d4611888301b201d43be885c809b01340e58060809b001400988b90f8a054c26e88ba8097013410f804a800f001c0ee404f800e1f32026c00703f1012e003812c8093001c08a401d800e0072000c00101dd0116003819a808700040dd4039800e000401c403f800e1d3a011c007004500f6003888a8077001c4634037800e21e2019c007113500c600388d4805f001c41b402b800207ea013c1550181007e000823c8033001c329401780020902009c0010435004630e86b8801f0a5c052400d86020252003c0130032001c3df80130032005c007800d000e21f444e8027112a007c01581df02d602ec00880c680570194063401f81a205b42bb8667167d00660068145048e1e0c00bc001001e00340a280190446081c123809f054207ec00b8979041e151444688690c1a221200cc00700261efc0008007001e004c43e8ceb03e603640068145113a00c400c801f112900660088477017605ac0ef40138002004c0af8018805303640f940278002007a009c0010026007e10d80928027000400980198032024a009c00d028a004c06982e11191004e149800d028a004c17d8737010a026c0ea80db02b616fc06c81f311f2238c14b8678802f00040fd81ff041e02aa009c001001e003404980190436057c446888505261772007c001000e003c10381fb03d61a64111800d041e1d8418b845d0542070c0f7808700262f3c388801f00de02f412180171061007e000800f040e07ec10782230542001c0f58699001a1d84043871100de090c4128017816227a2009c05b168d003e12c800d0026005c0af800f0289005e12c85ed000e1ea42fc803e8027001c3df80010bda004c00b80930436029a00bc259003d004e66080c6801b0884000c00d0412000404f8013000a012c1e78cb68027005c00082470025005e0068001013e0824140400d800200340a282ed02fa0004104801583e2028a006c001041202bc006824700010036009800d042e0004196829b00010036000800d0026027c06f80d9041217ac39386d703da0ad400a8913085e2e7402681b702ea074a00ac0010bd61c9c36b809f001a03642178b9d00e20eec5c98051163d004e0008209015d00360008209015e003400080050412061c0d08028801b005400081b5013d000600080070412003441b83cf105d00360008007002e1634104808b0026009c03c857d001a2c82013c01704ca004c00b808d10b9005e0098017043e003404680c718f60004441812f08c638d412f82dd039221c200bc00d01ca004e0008007117e003416080c6801b000400380c704120074078826700f605644a9887d00f600240ab81468003004c000802b00f6005a000c0010bf2031c2f5800d0e4d000600b800d005e019c0138013060e) (ReplayFast.packedGroup 0 0xc01c8009000a00041e7804e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20236 : (runProg 6 (evenMask 217) (s20236,get4 s20236 0) p20236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h40 h60 h63 h64 h68 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s20236 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5004 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),Z6196,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,(R Z7851 u64 64),Z2183,Z2183⟩,(R u60 Z3054 60)⟩,⟨⟨Z340,(R (R Z5129 u14 14) u78 78),Z340,Z340⟩,⟨Z1414,Z6648,Z1414,Z1414⟩,(R u109 Z2358 109),Z3500⟩,⟨⟨Z567,(R Z5260 u103 103),Z567,Z567⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6950,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2577 49),Z3868⟩,⟨⟨(R u84 Z921 84),(R Z5693 u107 107),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u40 Z1835 40),(R (R Z7432 u80 80) u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u63 Z2807 63),Z4376⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5058 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R Z6400 u64 64),Z1254,Z1254⟩,(R u60 Z2245 60),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u8 Z365 8),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u84 Z1450 84),(R Z6748 u68 68),(R u84 Z1450 84),(R u84 Z1450 84)⟩,Z2435,Z3615⟩,⟨⟨Z585,Z5432,Z585,Z585⟩,⟨(R Z1632 u64 64),(R Z7078 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u113 Z2617 113),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z988,(R (R Z5824 u103 103) u107 107),Z988,Z988⟩,⟨(R u109 Z1906 109),(R Z7472 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2867,Z4536⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5091 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,(R Z6474 u88 88),Z1337,Z1337⟩,Z2283,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z489,(R (R (R Z5170 u14 14) u78 78) u103 103),Z489,Z489⟩,⟨(R u93 Z1487 93),(R (R Z6817 u64 64) u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2508 113),Z3710⟩,⟨⟨Z746,(R Z5526 u107 107),Z746,Z746⟩,⟨Z1712,(R (R Z7201 u64 64) u80 80),Z1712,Z1712⟩,(R u113 Z2726 113),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R Z5986 u68 68),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2032 40),(R (R Z7642 u64 64) u88 88),(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2953,(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5109 u14 14) u78 78) u107 107),Z244,Z244⟩,⟨Z1370,Z6544,Z1370,Z1370⟩,(R u109 Z2319 109),Z3333⟩,⟨⟨Z522,Z5218,Z522,Z522⟩,⟨(R u29 Z1504 29),(R Z6863 u68 68),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2526 49),Z3771⟩,⟨⟨(R u8 Z795 8),(R Z5564 u103 103),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z7306 u64 64) u80 80),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,Z2772,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),(R (R Z6026 u64 64) u68 68),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2084 45),Z7748,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2995 u124 124),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),(R Z6232 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2187,(R u60 Z3061 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5133 u14 14) u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u60 Z1420 60),Z6668,(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2382,Z3540⟩,⟨⟨Z572,Z5266,Z572,Z572⟩,⟨(R u93 Z1580 93),(R Z6975 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2589 49),Z3876⟩,⟨⟨Z926,(R Z5727 u103 103),Z926,Z926⟩,⟨Z1847,(R Z7444 u80 80),Z1847,Z1847⟩,(R (R Z2834 u103 103) u127 127),Z4407⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5062 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z6412,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2249,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z5153 u14 14) u78 78),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R Z1462 u124 124),(R (R Z6763 u64 64) u68 68),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R Z2458 u64 64),Z3619⟩,⟨⟨Z595,(R Z5448 u107 107),Z595,Z595⟩,⟨(R Z1655 u80 80),Z7138,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2660,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R u84 Z1030 84),(R Z5954 u68 68),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1969,(R (R Z7482 u64 64) u80 80),Z1969,Z1969⟩,(R (R Z2889 u88 88) u104 104),(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5095 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,(R Z6486 u88 88),Z1349,Z1349⟩,(R (R Z2293 u107 107) u124 124),Z3304⟩,⟨⟨Z501,(R (R Z5176 u14 14) u78 78),Z501,Z501⟩,⟨(R u93 Z1491 93),(R (R Z6826 u68 68) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2512 113),Z3722⟩,⟨⟨Z768,Z5535,Z768,Z768⟩,⟨Z1737,Z7241,Z1737,Z1737⟩,Z2743,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨Z1099,(R Z5994 u68 68),Z1099,Z1099⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z7669 u88 88),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,(R u60 Z2962 60),(R (R (R Z4915 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5115 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1394,Z6560,Z1394,Z1394⟩,(R u109 Z2324 109),Z3359⟩,⟨⟨Z543,Z5226,Z543,Z543⟩,⟨(R u93 Z1527 93),(R (R Z6873 u64 64) u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2532 49),Z3820⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5603,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z7381,Z1818,Z1818⟩,Z2776,(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z1148,(R Z6054 u88 88),Z1148,Z1148⟩,⟨Z2136,Z7776,Z2136,Z2136⟩,(R u63 (R u60 Z3000 60) 63),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5025,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1205,(R (R Z6304 u80 80) u88 88),Z1205,Z1205⟩,Z2199,(R u60 Z3068 60)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5139 u14 14) u78 78),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u60 Z1429 60),(R Z6712 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2386 45),Z3572⟩,⟨⟨Z577,(R Z5287 u103 103),Z577,Z577⟩,⟨(R u93 Z1591 93),Z7017,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2603 113),Z3880⟩,⟨⟨(R Z959 u20 20),Z5736,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z7452 u64 64) u80 80),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R (R Z2839 u103 103) u127 127),(R Z4448 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5066 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),(R Z6452 u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u60 Z2254 60),Z3196⟩,⟨⟨(R u40 (R u8 Z373 8) 40),(R (R (R Z5159 u14 14) u78 78) u107 107),(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u29 Z1473 29),(R (R Z6778 u64 64) u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2483 u80 80) u104 104),Z3639⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z5476,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7169 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u84 Z2667 84),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z5966 u68 68),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1973 u104 104),(R Z7505 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u49 Z2895 49),(R Z4680 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5100 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,Z6500,Z1356,Z1356⟩,(R u45 Z2305 45),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z508 u78 78),(R (R Z5183 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1495 93),(R Z6841 u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨(R Z774 u80 80),(R Z5543 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1761,(R Z7256 u64 64),Z1761,Z1761⟩,Z2751,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨Z1114,(R Z6008 u68 68),Z1114,Z1114⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R Z7687 u64 64) u88 88),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,Z2979,Z4922⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1406,Z6580,Z1406,Z1406⟩,(R u45 Z2330 45),Z3463⟩,⟨⟨Z555,Z5230,Z555,Z555⟩,⟨(R u93 Z1533 93),(R (R Z6883 u64 64) u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2552 113),Z3830⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5658,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1823 40),(R Z7397 u64 64),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2782,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z1158,(R Z6110 u80 80),Z1158,Z1158⟩,⟨Z2157,(R Z7786 u64 64),Z2157,Z2157⟩,(R u63 Z3016 63),(R Z4973 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5032 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1215 8),(R Z6354 u88 88),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2212,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u8 Z361 8),(R (R Z5143 u14 14) u78 78),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1442,(R (R Z6733 u68 68) u80 80),Z1442,Z1442⟩,(R u63 (R u45 Z2396 45) 63),Z3593⟩,⟨⟨Z581,Z5303,Z581,Z581⟩,⟨(R Z1628 u64 64),Z7066,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2613 113),Z3884⟩,⟨⟨(R u84 Z970 84),(R Z5763 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z7459 u80 80),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,Z2847,Z4476⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5071 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R Z6460 u88 88),Z1327,Z1327⟩,(R u60 Z2261 60),Z3207⟩,⟨⟨Z455,(R (R (R Z5165 u14 14) u78 78) u103 103),Z455,Z455⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6784 u68 68) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R (R Z2487 u80 80) u104 104),Z3651⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5499,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7187 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2682 49),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),(R Z5978 u68 68),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1984 40),(R Z7622 u64 64),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u113 Z2933 113),(R (R Z4907 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5105 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1360,Z6524,Z1360,Z1360⟩,(R u109 Z2315 109),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z512,Z5211,Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z6849 u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2521 113),Z3763⟩,⟨⟨(R u8 Z785 8),(R Z5559 u103 103),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1770,(R Z7298 u80 80),Z1770,Z1770⟩,Z2768,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z1138,(R Z6018 u68 68),Z1138,Z1138⟩,⟨(R u40 Z2047 40),Z7734,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2991,(R Z4929 u103 103)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z5123 u14 14) u78 78),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1410,Z6596,Z1410,Z1410⟩,(R u45 Z2335 45),Z3489⟩,⟨⟨(R Z563 u107 107),Z5245,(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u29 Z1556 29),(R (R Z6934 u80 80) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨(R Z906 u20 20),Z5670,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z1829 40),(R Z7416 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2787,Z4240⟩,⟨⟨Z1170,Z6172,Z1170,Z1170⟩,⟨Z2176,(R Z7832 u64 64),Z2176,Z2176⟩,(R (R (R Z3048 u107 107) u124 124) u127 127),Z4995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5005,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),Z6212,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2184,(R u60 Z3055 60)⟩,⟨⟨Z343,(R (R (R Z5130 u14 14) u78 78) u103 103),Z343,Z343⟩,⟨Z1416,(R Z6650 u64 64),Z1416,Z1416⟩,(R u109 Z2360 109),Z3505⟩,⟨⟨Z568,Z5261,Z568,Z568⟩,⟨(R u29 Z1567 29),Z6952,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2578 49),Z3873⟩,⟨⟨(R u84 Z922 84),Z5698,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 Z1836 40),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2810,Z4384⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5059 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R Z6402 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2246,Z3158⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z5150 u14 14) u78 78),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1451,(R (R Z6749 u68 68) u80 80),Z1451,Z1451⟩,(R u40 Z2446 40),Z3616⟩,⟨⟨Z588,(R Z5437 u107 107),Z588,Z588⟩,⟨Z1639,(R (R Z7081 u64 64) u80 80),Z1639,Z1639⟩,Z2628,(R Z4099 u107 107)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5826 u103 103) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1920 u103 103),(R (R Z7473 u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2868,Z4539⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5092 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,(R Z6476 u88 88),Z1342,Z1342⟩,Z2286,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z495,(R (R (R Z5172 u14 14) u78 78) u107 107),Z495,Z495⟩,⟨(R u93 Z1488 93),(R (R Z6818 u68 68) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2509 113),Z3716⟩,⟨⟨Z747,Z5527,Z747,Z747⟩,⟨Z1734,Z7212,Z1734,Z1734⟩,Z2731,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R Z5988 u68 68),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2033 40),(R Z7653 u88 88),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u60 Z2957 60),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z5110 u14 14) u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1380,Z6546,Z1380,Z1380⟩,(R u109 Z2320 109),Z3339⟩,⟨⟨Z531,Z5220,Z531,Z531⟩,⟨(R u29 Z1505 29),(R Z6867 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2528 49),Z3793⟩,⟨⟨Z796,Z5577,Z796,Z796⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z7341 u88 88),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,Z2773,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨(R Z1145 u88 88),(R (R Z6028 u64 64) u68 68),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),Z7757,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2996 u124 124),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5013 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R Z6246 u88 88),Z1200,Z1200⟩,Z2188,(R u60 Z3062 60)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5134 u14 14) u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u60 Z1423 60),Z6676,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2383 45),Z3559⟩,⟨⟨Z573,(R Z5269 u103 103),Z573,Z573⟩,⟨(R u93 Z1581 93),(R Z6980 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2590 49),Z3877⟩,⟨⟨Z927,(R Z5728 u103 103),Z927,Z927⟩,⟨Z1852,(R Z7446 u80 80),Z1852,Z1852⟩,(R Z2835 u127 127),Z4408⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5063 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z6416,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 Z2250 60),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u8 Z370 8),(R (R Z5155 u14 14) u78 78),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u29 Z1468 29),(R (R Z6764 u68 68) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2467,Z3620⟩,⟨⟨Z601,Z5449,Z601,Z601⟩,⟨(R (R Z1656 u80 80) u88 88),Z7143,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u84 Z2661 84),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z5958 u68 68),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1970,(R (R Z7485 u64 64) u80 80),Z1970,Z1970⟩,(R (R Z2890 u88 88) u104 104),(R Z4651 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5096 u14 14) u78 78) u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1353,(R Z6488 u88 88),Z1353,Z1353⟩,(R u45 Z2297 45),Z3305⟩,⟨⟨Z505,(R (R (R Z5178 u14 14) u78 78) u107 107),Z505,Z505⟩,⟨(R u93 Z1492 93),(R (R Z6827 u68 68) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2513 113),Z3733⟩,⟨⟨(R Z771 u80 80),(R Z5536 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1749,Z7245,Z1749,Z1749⟩,Z2748,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z5996 u68 68),Z1107,Z1107⟩,⟨(R u40 Z2038 40),(R (R Z7672 u64 64) u88 88),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2964,(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5116 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1396,Z6564,Z1396,Z1396⟩,(R u109 Z2325 109),Z3432⟩,⟨⟨Z544,(R Z5227 u103 103),Z544,Z544⟩,⟨(R u93 Z1528 93),(R Z6876 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2549 113),Z3821⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5606,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1819 40),(R Z7382 u64 64),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2779,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨Z1151,Z6060,Z1151,Z1151⟩,⟨Z2150,Z7780,Z2150,Z2150⟩,(R u63 (R u60 Z3005 60) 63),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5029 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1209 8),(R Z6322 u80 80),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2209,(R u60 Z3072 60)⟩,⟨⟨(R u8 Z358 8),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u60 Z1432 60),(R (R Z6716 u68 68) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2393 45),Z3575⟩,⟨⟨Z578,(R Z5288 u103 103),Z578,Z578⟩,⟨(R u93 Z1593 93),Z7059,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨(R Z960 u20 20),(R Z5738 u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7454 u80 80),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2840,Z4455⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5067 u14 14) u78 78) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R Z6454 u88 88),Z1307,Z1307⟩,Z2255,Z3204⟩,⟨⟨(R u65 Z434 65),(R (R Z5160 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z6781 u68 68) u80 80) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2484 u80 80),Z3641⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5482 u103 103) u107 107),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7172 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u84 Z2670 84),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z5968 u68 68),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R Z1974 u104 104),Z7534,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2921 113),Z4716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5102 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,Z6508,Z1357,Z1357⟩,(R (R u45 Z2312 45) u61 61),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z509,(R (R Z5185 u14 14) u78 78),Z509,Z509⟩,⟨(R u93 Z1496 93),(R Z6842 u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨(R u8 Z782 8),Z5546,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1762,(R Z7282 u64 64),Z1762,Z1762⟩,Z2754,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z1117,(R Z6010 u68 68),Z1117,Z1117⟩,⟨(R u40 Z2044 40),(R Z7696 u64 64),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2982,Z4923⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5120 u14 14) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1407,Z6584,Z1407,Z1407⟩,(R u45 Z2331 45),Z3464⟩,⟨⟨(R Z560 u107 107),Z5231,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u93 Z1535 93),(R Z6886 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2553 113),Z3854⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5664 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1824 40),(R (R Z7399 u80 80) u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2784,(R Z4223 u103 103)⟩,⟨⟨Z1161,(R Z6112 u80 80),Z1161,Z1161⟩,⟨Z2159,(R Z7793 u64 64),Z2159,Z2159⟩,(R u63 Z3018 63),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5034 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1216,Z6362,Z1216,Z1216⟩,Z2214,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u40 (R u8 Z362 8) 40),(R (R Z5144 u14 14) u78 78),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u84 Z1444 84),(R Z6739 u68 68),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2397 45),Z3596⟩,⟨⟨Z582,Z5420,Z582,Z582⟩,⟨(R Z1629 u64 64),(R (R Z7070 u80 80) u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨(R u84 Z971 84),(R Z5764 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u45 Z1873 45),(R Z7468 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u40 Z2850 40),(R Z4492 u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5088 u14 14) u78 78),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1329,(R Z6466 u88 88),Z1329,Z1329⟩,(R u60 Z2262 60),Z3208⟩,⟨⟨Z459,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z459,Z459⟩,⟨(R u93 Z1484 93),(R (R Z6786 u68 68) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2505 49),Z3668⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5516,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7191 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2693 49),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z5980 u68 68),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1987 40),(R Z7632 u64 64),(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R u113 Z2934 113),(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5106 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1363,Z6528,Z1363,Z1363⟩,(R u109 Z2316 109),(R Z3316 u124 124)⟩,⟨⟨Z513,Z5215,Z513,Z513⟩,⟨Z1500,(R Z6850 u68 68),Z1500,Z1500⟩,(R u49 Z2523 49),Z3764⟩,⟨⟨(R u8 Z786 8),(R (R Z5560 u103 103) u107 107),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1788,(R Z7300 u80 80),Z1788,Z1788⟩,Z2769,(R (R (R Z4166 u14 14) u78 78) u107 107)⟩,⟨⟨Z1140,(R Z6020 u68 68),Z1140,Z1140⟩,⟨(R u40 (R u8 Z2048 8) 40),Z7735,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,Z2992,Z4930⟩⟩,⟨⟨⟨(R u8 Z309 8),(R (R Z5125 u14 14) u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1411,(R Z6598 u64 64),Z1411,Z1411⟩,(R u45 Z2337 45),Z3495⟩,⟨⟨(R Z564 u107 107),Z5248,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6935 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨(R Z907 u20 20),Z5675,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u40 Z1830 40),(R (R Z7423 u80 80) u88 88),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u63 Z2795 63),Z4336⟩,⟨⟨Z1172,Z6178,Z1172,Z1172⟩,⟨Z2177,(R Z7839 u64 64),Z2177,Z2177⟩,(R (R Z3049 u107 107) u124 124),Z4997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5007,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),Z6228,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2185,(R u60 Z3056 60)⟩,⟨⟨(R Z347 u72 72),(R (R Z5131 u14 14) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u60 Z1417 60),Z6656,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2361 109),Z3506⟩,⟨⟨Z569,Z5263,Z569,Z569⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6971 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2579 49),Z3874⟩,⟨⟨(R u84 Z923 84),Z5700,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1837 40),(R Z7437 u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2817,Z4404⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5060 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1278,(R Z6404 u88 88),Z1278,Z1278⟩,Z2247,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u8 Z367 8),(R (R (R Z5151 u14 14) u78 78) u107 107),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u84 Z1453 84),(R Z6753 u68 68),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u40 Z2450 40),Z3617⟩,⟨⟨Z590,Z5438,Z590,Z590⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7114 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u60 Z2645 60),Z4104⟩,⟨⟨(R u84 Z1019 84),(R Z5828 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1924,(R Z7476 u80 80),Z1924,Z1924⟩,Z2871,Z4608⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5093 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,(R Z6480 u88 88),Z1347,Z1347⟩,(R (R Z2291 u107 107) u124 124),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z499,(R (R Z5173 u14 14) u78 78),Z499,Z499⟩,⟨(R u93 Z1489 93),(R (R Z6820 u68 68) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2510 113),Z3718⟩,⟨⟨Z748,Z5533,Z748,Z748⟩,⟨Z1735,(R Z7214 u64 64),Z1735,Z1735⟩,Z2734,(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z1091,(R Z5990 u68 68),Z1091,Z1091⟩,⟨(R u40 (R u8 Z2034 8) 40),(R Z7655 u88 88),(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,(R u60 Z2958 60),(R (R (R Z4913 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z283,(R (R Z5111 u14 14) u78 78),Z283,Z283⟩,⟨Z1382,Z6548,Z1382,Z1382⟩,(R u109 Z2321 109),Z3351⟩,⟨⟨Z539,Z5223,Z539,Z539⟩,⟨(R u29 Z1507 29),(R (R Z6868 u64 64) u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u8 Z797 8),Z5593,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1814 u103 103),Z7351,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2774,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z1146,Z6030,Z1146,Z1146⟩,⟨(R u109 Z2116 109),(R Z7758 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5015 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,Z6256,Z1203,Z1203⟩,Z2197,(R u60 Z3066 60)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5136 u14 14) u78 78),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1425,Z6696,Z1425,Z1425⟩,(R u45 Z2384 45),Z3563⟩,⟨⟨Z574,(R Z5271 u107 107),Z574,Z574⟩,⟨(R u93 Z1582 93),Z6990,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z934,(R Z5732 u107 107),Z934,Z934⟩,⟨Z1858,(R Z7447 u80 80),Z1858,Z1858⟩,(R (R Z2837 u103 103) u127 127),Z4442⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5064 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z6444,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2251,(R Z3183 u61 61)⟩,⟨⟨(R u40 (R u8 Z371 8) 40),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u40 (R u8 Z371 8) 40),(R u40 (R u8 Z371 8) 40)⟩,⟨(R u29 Z1469 29),(R Z6772 u68 68),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2473,Z3632⟩,⟨⟨Z607,Z5459,Z607,Z607⟩,⟨(R (R Z1657 u80 80) u88 88),Z7156,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u84 Z2664 84),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5962 u68 68),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z7487 u64 64) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2891 u88 88) u104 104),Z4654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5097 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1354,(R (R Z6492 u64 64) u88 88),Z1354,Z1354⟩,(R u45 Z2298 45),Z3306⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5179 u14 14) u78 78) u107 107),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1493 93),(R Z6832 u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2514 113),Z3735⟩,⟨⟨(R Z772 u80 80),Z5537,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1751,Z7246,Z1751,Z1751⟩,Z2749,(R (R (R Z4157 u14 14) u78 78) u103 103)⟩,⟨⟨Z1108,(R Z6002 u68 68),Z1108,Z1108⟩,⟨(R u40 (R u8 Z2039 8) 40),(R Z7683 u88 88),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,Z2965,(R (R Z4917 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5117 u14 14) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1401,(R Z6566 u64 64),Z1401,Z1401⟩,(R u109 Z2328 109),Z3460⟩,⟨⟨Z546,Z5228,Z546,Z546⟩,⟨(R u93 Z1530 93),(R (R Z6880 u64 64) u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R Z7387 u64 64),Z1821,Z1821⟩,Z2780,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1154,Z6064,Z1154,Z1154⟩,⟨Z2151,(R Z7781 u64 64),Z2151,Z2151⟩,(R u63 (R u60 Z3006 60) 63),(R Z4971 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5030 u103 103) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,(R (R Z6346 u64 64) u80 80),Z1210,Z1210⟩,Z2210,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u8 Z359 8),(R (R Z5141 u14 14) u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1440,(R (R Z6719 u68 68) u88 88),Z1440,Z1440⟩,(R u63 (R u45 Z2394 45) 63),Z3589⟩,⟨⟨Z579,(R Z5292 u107 107),Z579,Z579⟩,⟨Z1606,Z7061,Z1606,Z1606⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨(R u84 Z967 84),Z5743,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1868 u68 68),(R Z7455 u80 80),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u40 Z2843 40),Z4462⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5068 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1321,(R Z6456 u88 88),Z1321,Z1321⟩,(R u60 Z2258 60),Z3205⟩,⟨⟨(R u65 Z446 65),(R (R Z5161 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R (R Z6782 u68 68) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2485 u80 80) u104 104),Z3642⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z5483 u103 103),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7173 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u84 Z2673 84),(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z5970 u68 68) u80 80),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R Z1976 u104 104),Z7547,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2927 113),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5103 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1358,Z6512,Z1358,Z1358⟩,(R u109 Z2313 109),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z510 u78 78),(R (R Z5188 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1497 93),(R Z6846 u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨Z783,Z5547,Z783,Z783⟩,⟨Z1763,(R Z7286 u64 64),Z1763,Z1763⟩,Z2763,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨Z1119,(R Z6014 u68 68),Z1119,Z1119⟩,⟨(R u40 (R u8 Z2045 8) 40),Z7730,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,Z2989,Z4925⟩⟩,⟨⟨⟨Z300,(R (R (R Z5121 u14 14) u78 78) u107 107),Z300,Z300⟩,⟨Z1408,Z6588,Z1408,Z1408⟩,(R u45 Z2332 45),Z3465⟩,⟨⟨(R Z561 u107 107),Z5233,(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u29 Z1554 29),(R Z6889 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2554 113),Z3858⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5666 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1825 40),(R Z7407 u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2785,Z4238⟩,⟨⟨Z1167,(R Z6122 u88 88),Z1167,Z1167⟩,⟨Z2166,(R Z7796 u64 64),Z2166,Z2166⟩,(R (R (R Z3046 u107 107) u124 124) u127 127),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5040,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1217 8),Z6374,(R u8 Z1217 8),(R u8 Z1217 8)⟩,Z2242,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (R Z5146 u14 14) u78 78),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1445,(R Z6741 u68 68),Z1445,Z1445⟩,(R u63 (R u45 Z2398 45) 63),Z3613⟩,⟨⟨Z583,(R Z5423 u103 103),Z583,Z583⟩,⟨(R Z1630 u64 64),(R Z7073 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u113 Z2615 113),Z3886⟩,⟨⟨Z979,(R Z5766 u103 103),Z979,Z979⟩,⟨Z1894,(R Z7470 u80 80),Z1894,Z1894⟩,Z2853,Z4499⟩⟩,⟨⟨⟨Z88,(R (R Z5089 u14 14) u78 78),Z88,Z88⟩,⟨Z1330,(R Z6470 u88 88),Z1330,Z1330⟩,Z2279,Z3209⟩,⟨⟨Z475,(R (R (R Z5167 u14 14) u78 78) u103 103),Z475,Z475⟩,⟨(R u93 Z1485 93),(R (R Z6787 u68 68) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2506 113),Z3707⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5522,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7195 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2708 113),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,(R Z7639 u88 88),Z1996,Z1996⟩,Z2942,(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R Z6532 u64 64),Z1368,Z1368⟩,(R u109 Z2317 109),Z3328⟩,⟨⟨Z518,(R Z5216 u107 107),Z518,Z518⟩,⟨(R u29 Z1501 29),(R Z6854 u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2524 49),Z3767⟩,⟨⟨Z787,(R Z5561 u103 103),Z787,Z787⟩,⟨Z1789,(R Z7303 u80 80),Z1789,Z1789⟩,Z2770,(R (R (R Z4167 u14 14) u78 78) u107 107)⟩,⟨⟨(R Z1142 u88 88),(R Z6022 u68 68),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z7739,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,(R Z2993 u124 124),Z4932⟩⟩,⟨⟨⟨(R u8 Z310 8),(R (R Z5127 u14 14) u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1412,(R Z6600 u64 64),Z1412,Z1412⟩,(R u109 Z2356 109),Z3496⟩,⟨⟨Z565,Z5253,Z565,Z565⟩,⟨(R u29 Z1564 29),(R Z6943 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2558 113),Z3864⟩,⟨⟨Z908,(R Z5680 u103 103),Z908,Z908⟩,⟨(R u40 Z1831 40),(R (R Z7427 u80 80) u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u63 Z2796 63),Z4356⟩,⟨⟨Z1173,(R Z6186 u88 88),Z1173,Z1173⟩,⟨Z2178,(R Z7842 u64 64),Z2178,Z2178⟩,(R (R (R Z3050 u107 107) u124 124) u127 127),Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),(R Z6230 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2186,(R u60 Z3060 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z5132 u14 14) u78 78) u107 107),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1419,Z6664,Z1419,Z1419⟩,(R u109 Z2363 109),Z3531⟩,⟨⟨Z570,Z5264,Z570,Z570⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6973 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2586 49),Z3875⟩,⟨⟨(R u84 Z924 84),Z5720,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1846,(R (R Z7443 u64 64) u80 80),Z1846,Z1846⟩,Z2820,Z4406⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5061 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),Z6408,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2248 60),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u40 (R u8 Z368 8) 40),(R (R Z5152 u14 14) u78 78),(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u84 Z1456 84),(R Z6757 u68 68),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u40 Z2453 40),Z3618⟩,⟨⟨Z594,Z5441,Z594,Z594⟩,⟨(R Z1654 u88 88),(R Z7116 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2651 u20 20),Z4108⟩,⟨⟨(R u84 Z1024 84),Z5843,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1936 40),(R Z7481 u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2877,Z4616⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,(R Z6484 u88 88),Z1348,Z1348⟩,(R (R Z2292 u107 107) u124 124),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z500,(R (R Z5174 u14 14) u78 78),Z500,Z500⟩,⟨(R u93 Z1490 93),(R (R Z6822 u68 68) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2511 113),Z3719⟩,⟨⟨Z750,(R Z5534 u103 103),Z750,Z750⟩,⟨Z1736,(R Z7235 u88 88),Z1736,Z1736⟩,Z2742,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1095,(R Z5992 u68 68),Z1095,Z1095⟩,⟨(R u40 Z2035 40),(R Z7668 u88 88),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u60 Z2959 60),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨Z292,(R (R Z5113 u14 14) u78 78),Z292,Z292⟩,⟨Z1383,Z6552,Z1383,Z1383⟩,(R u109 Z2322 109),Z3352⟩,⟨⟨Z541,Z5224,Z541,Z541⟩,⟨(R u29 Z1509 29),(R Z6872 u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2531 49),Z3799⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5601,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7369 u64 64),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2775,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),(R Z6042 u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2133 u107 107),(R Z7762 u64 64),(R Z2133 u107 107),(R Z2133 u107 107)⟩,Z2999,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5021 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1204 8),(R (R Z6302 u80 80) u88 88),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2198,(R u60 Z3067 60)⟩,⟨⟨(R Z352 u103 103),(R (R Z5138 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 Z1426 60),Z6704,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u63 (R u45 Z2385 45) 63),Z3564⟩,⟨⟨Z576,Z5273,Z576,Z576⟩,⟨(R u93 Z1590 93),Z7004,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2602 113),Z3879⟩,⟨⟨Z936,Z5733,Z936,Z936⟩,⟨(R Z1865 u104 104),(R Z7449 u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R Z2838 u103 103) u127 127),Z4444⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),(R Z6448 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2252 60),Z3195⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R Z5158 u14 14) u78 78),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u29 Z1470 29),(R Z6777 u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2482 u104 104),Z3633⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5460,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7162 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2666,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z5964 u68 68),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1972 u104 104),(R Z7503 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2892 u88 88) u104 104),Z4666⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5098 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,Z6496,Z1355,Z1355⟩,(R u45 Z2302 45),Z3310⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5181 u14 14) u78 78) u107 107),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1494 93),(R Z6839 u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2515 113),Z3739⟩,⟨⟨(R Z773 u80 80),Z5538,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1759,Z7254,Z1759,Z1759⟩,Z2750,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨Z1111,(R Z6006 u68 68),Z1111,Z1111⟩,⟨(R u40 (R u8 Z2040 8) 40),(R (R Z7686 u64 64) u88 88),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,Z2978,(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5118 u14 14) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1404,(R Z6568 u64 64),Z1404,Z1404⟩,Z2329,Z3462⟩,⟨⟨Z550,(R Z5229 u107 107),Z550,Z550⟩,⟨(R u93 Z1531 93),(R (R Z6882 u64 64) u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113),Z3824⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5645,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z7395,Z1822,Z1822⟩,Z2781,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z1155,(R Z6097 u64 64),Z1155,Z1155⟩,⟨Z2156,Z7785,Z2156,Z2156⟩,(R u60 Z3009 60),Z4972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5031 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1211 8),(R (R Z6348 u64 64) u80 80),(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2211,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R (R (R Z5142 u14 14) u78 78) u107 107),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u84 Z1441 84),(R Z6729 u68 68),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2395 45),Z3591⟩,⟨⟨Z580,Z5296,Z580,Z580⟩,⟨Z1627,Z7064,Z1627,Z1627⟩,(R u113 Z2612 113),Z3883⟩,⟨⟨(R u84 Z969 84),(R (R Z5762 u103 103) u107 107),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z7457 u80 80),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,(R u40 Z2846 40),Z4474⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5069 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,(R Z6458 u88 88),Z1322,Z1322⟩,(R u60 Z2259 60),Z3206⟩,⟨⟨(R u65 Z447 65),(R (R Z5163 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R (R Z6783 u68 68) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2486 u80 80) u104 104),Z3649⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5489,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7181,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2675 u124 124),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z1042,(R Z5974 u68 68),Z1042,Z1042⟩,⟨(R u40 Z1983 40),(R Z7617 u64 64),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u113 Z2928 113),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5104 u14 14) u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1359,Z6520,Z1359,Z1359⟩,(R u109 Z2314 109),(R Z3314 u127 127)⟩,⟨⟨(R Z511 u78 78),Z5208,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1498 93),(R (R Z6847 u64 64) u68 68),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2519 113),Z3762⟩,⟨⟨Z784,Z5549,Z784,Z784⟩,⟨Z1765,(R Z7291 u64 64),Z1765,Z1765⟩,Z2764,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨Z1127,(R Z6016 u68 68),Z1127,Z1127⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z7732 u64 64),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,Z2990,Z4926⟩⟩,⟨⟨⟨(R u8 Z302 8),(R (R Z5122 u14 14) u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1409,Z6594,Z1409,Z1409⟩,(R u45 Z2334 45),Z3488⟩,⟨⟨(R Z562 u107 107),Z5242,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1555 29),(R Z6916 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2555 113),Z3859⟩,⟨⟨Z883,Z5668,Z883,Z883⟩,⟨Z1828,(R (R Z7410 u64 64) u80 80),Z1828,Z1828⟩,Z2786,Z4239⟩,⟨⟨Z1169,Z6128,Z1169,Z1169⟩,⟨Z2175,(R Z7822 u64 64),Z2175,Z2175⟩,(R (R Z3047 u124 124) u127 127),(R Z4994 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5047,Z35,Z35⟩,⟨(R u8 Z1221 8),Z6390,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2243,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u8 Z364 8),(R (R Z5148 u14 14) u78 78),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u84 Z1447 84),(R Z6746 u68 68),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2412 109),Z3614⟩,⟨⟨Z584,Z5427,Z584,Z584⟩,⟨(R Z1631 u64 64),(R Z7075 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u113 Z2616 113),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z980,(R Z5792 u103 103),Z980,Z980⟩,⟨(R u109 Z1905 109),(R Z7471 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u40 Z2859 40),Z4534⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5090 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1335,(R Z6472 u88 88),Z1335,Z1335⟩,Z2281,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z488,(R (R (R Z5168 u14 14) u78 78) u103 103),Z488,Z488⟩,⟨(R u93 Z1486 93),(R (R Z6791 u68 68) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2507 113),Z3708⟩,⟨⟨Z724,(R Z5524 u103 103),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7199 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2714 113),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5984 u68 68) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2031 40),(R Z7641 u88 88),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z2946,(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5108 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z6536,Z1369,Z1369⟩,(R u109 Z2318 109),Z3331⟩,⟨⟨Z519,Z5217,Z519,Z519⟩,⟨(R u29 Z1502 29),(R (R Z6855 u64 64) u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2525 49),Z3769⟩,⟨⟨(R u8 Z794 8),(R Z5562 u103 103),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1791,(R Z7305 u80 80),Z1791,Z1791⟩,Z2771,(R (R (R Z4168 u14 14) u78 78) u107 107)⟩,⟨⟨(R Z1143 u88 88),(R Z6024 u68 68),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z7740 u64 64),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,(R Z2994 u124 124),Z4933⟩⟩,⟨⟨⟨Z320,(R (R Z5128 u14 14) u78 78),Z320,Z320⟩,⟨Z1413,Z6632,Z1413,Z1413⟩,(R u109 Z2357 109),Z3498⟩,⟨⟨Z566,Z5256,Z566,Z566⟩,⟨(R u29 Z1565 29),(R (R Z6945 u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2576 49),Z3866⟩,⟨⟨(R u84 Z920 84),(R Z5682 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1834,(R (R Z7429 u80 80) u88 88),Z1834,Z1834⟩,(R u63 Z2801 63),Z4364⟩,⟨⟨Z1186,Z6194,Z1186,Z1186⟩,⟨Z2182,(R Z7847 u64 64),Z2182,Z2182⟩,(R (R Z3051 u107 107) u127 127),Z5003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20236 ok20236)
