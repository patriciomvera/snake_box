import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s38757 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3522847) (lf 108862791794726) (lf 548883)) (node (lf 810742502000967812) (lf 8855220865286147522584) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806492703664571351088) (lf 116560312827956) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 123709958095064) (lf 1062946279485440048) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9597722763) (lf 3408215) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 103915728511141) (lf 7527082315773431414812) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 1032264) (lf 1663115) (lf 1663115)) (node (lf 16040911015) (lf 138004548026476) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 83567380447256) (lf 1062968271664152632) (lf 29139004497941)) (node (lf 131953275027628) (lf 7527136360068471586846) (lf 131953275027628) (lf 131953275027628)) (node (lf 102158438002440724053245970) (lf 882790748511567884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084202545) (lf 828737106817253384) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715094462613) (lf 1080969474624847936) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532881048) (lf 954857687458938924) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627905638552) (lf 13153894427) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577798329) (lf 972874286065123342) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 108863999754296) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 8855301930079440338968) (lf 3288653861) (lf 3288653861)) (node (lf 1728707) (lf 131948912115766) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1130533261190987832) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3514795) (lf 972874287675736102) (lf 112711552835717)) (node (lf 61026049810471) (lf 105563585773596) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510062301325) (lf 123159664394326) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 7231799291609604079624) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 107212853280796) (lf 8707908145663846449220) (lf 99516071190661)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 10403037198) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 1062968268442927112) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 1080976068271767619) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 95665967775790) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 16846340214) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634747966) (lf 129752305074196) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 114362497499206) (lf 13221601413)) (node (lf 3825606665) (lf 123155503644696) (lf 3825606665) (lf 3825606665)) (node (lf 1026932878448541828) (lf 918839882200711232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 138001863671876) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 3309933) (lf 7674674293757002055728) (lf 11745222795)) (node (lf 131404458745999) (lf 8855401011470265925660) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027382927) (lf 747682759421771784) (lf 14027382927) (lf 14027382927)) (node (lf 132507057627309) (lf 130851011411976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238650343447) (lf 10603749406) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 7527082324569524437036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 101164465455116) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651873428) (lf 15033720928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 954858786970566702) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 792724804284579878) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 129752439291926) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 16510550134) (lf 13355835527)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455))) (node (node (lf 1225005487863463944) (lf 3211639) (lf 1098997068146311216) (lf 1225005487863463944)) (node (lf 62126769446959) (lf 783713201413275678) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448841) (lf 1130533257969762312) (lf 5436448841) (lf 5436448841)) (node (lf 16175194347) (lf 8707610875103090622472) (lf 16175194347) (lf 16175194347))) (node (node (lf 7895918115861830975622) (lf 878307492130979886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 7822284272944942678060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 10403102742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443416757) (lf 972885281047347212) (lf 16443416757) (lf 16443416757))) (node (node (lf 352291) (lf 7084261376612771282968) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 7527136372163099492404) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1130534359494672422) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 8560226081394077073430) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 130853024677926) (lf 1204357)) (node (lf 8412526040113556504708) (lf 7084360455804573614104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 131953475846196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 1130537658700693552) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3359067) (lf 972874287541518372) (lf 1155085)) (node (lf 130304007577741) (lf 810733703289798684) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 117661435084876) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 138005219115126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 963853888912908312) (lf 7674737355146901635140) (lf 46732801187861)) (node (lf 1466419) (lf 864777998329970718) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1130517865075179532) (lf 16309215443) (lf 16309215443)) (node (lf 70926084186193) (lf 8560172030501967134728) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119309428007063) (lf 13087801408) (lf 119309428007063) (lf 119309428007063)) (node (lf 499739) (lf 123156845821996) (lf 499739) (lf 499739)) (node (lf 1007709) (lf 16845946950) (lf 1007709) (lf 1007709)) (node (lf 16443449529) (lf 972885281181564942) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 129754720993336) (lf 2483134469)) (node (lf 3825606695) (lf 954846689523990552) (lf 3825606695) (lf 3825606695)) (node (lf 55531042086981) (lf 1008918473160097846) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 1130512371275055172) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 3228003) (lf 972878685722312742) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 10469572636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 15033417824) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 8559964864919107715080) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117108525670533) (lf 10940022812) (lf 1071975471858434118) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 131951999451166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 1130494775464869902) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 8707908112678497615880) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 13690830915) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 8855301942174068244526) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 747687708499165220) (lf 1728715) (lf 1728715)) (node (lf 70927023743073) (lf 972874286467776532) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 130855172161606) (lf 4764803079)) (node (lf 10920724719606016802824) (lf 6346391615862070296604) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 56630687899719) (lf 105561572573248) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778560549) (lf 1130531063107223622) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745353871) (lf 3244399) (lf 9076626843361478115376) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 131951865233436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 828747552714588168) (lf 13624729743) (lf 13624729743)) (node (lf 8855504637150434525356) (lf 6125057697579801018376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650327059) (lf 94568939175980) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 747682760227078164) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 127552744914956) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551816850382935736334) (lf 16107044931) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 8855446057362144362542) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 10067378198) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 135255500439656) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 774704906270769180) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 12885934144) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 138004682965102) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023082331209736) (lf 3219847) (lf 7305793459875714990136) (lf 1225023082331209736)) (node (lf 4362477613) (lf 95668115193886) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192777) (lf 137997837139976) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 7305703361494888349704) (lf 16175194287) (lf 16175194287))) (node (node (lf 963857191810515078) (lf 107214463893556) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813337) (lf 864785694911365164) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 1130517865746268182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 82472901722126) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1400995) (lf 6420241640352802766872) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 864790092957876276) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 91269868027942) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 101166076067876) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 114361021104176) (lf 1204359)) (node (lf 6912598055) (lf 810731504266543128) (lf 6912598055) (lf 6912598055)) (node (lf 106115490054320) (lf 918839882200645686) (lf 106115490054320) (lf 106115490054320)) (node (lf 942187) (lf 138000521494576) (lf 942187) (lf 942187))) (node (node (lf 5167620109) (lf 3490139) (lf 8560118002699601379364) (lf 5167620109)) (node (lf 8707655931444491223180) (lf 954848888547098652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 131955086458956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 7674476113383164837896) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190675) (lf 734173611149213724) (lf 8560226106682844512324) (lf 99516071190675)) (node (lf 7717969971) (lf 86869874901022) (lf 7717969971) (lf 7717969971)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153393) (lf 972886380290555912) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119309428007049) (lf 131954482479176) (lf 119309428007049) (lf 119309428007049)) (node (lf 516123) (lf 11543756844) (lf 516123) (lf 516123)) (node (lf 778267) (lf 2056408) (lf 778267) (lf 778267)) (node (lf 135256306548920) (lf 90169885884436) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 108864805060676) (lf 4630814725)) (node (lf 7046897703) (lf 83571340017688) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115941660810297348) (lf 14227767350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 138003206406212) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3178857) (lf 936839990548758566) (lf 1171471)) (node (lf 97318524510375) (lf 8855355975473992138780) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 1130481580922486792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 96766150443016) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822122132367603810436) (lf 783715955963707422) (lf 118761215492176) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 7084333445201925619756) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1130511268139532302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587504) (lf 1071931486695702536) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478164980977407000588) (lf 14227767363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 1080959575597318190) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 828752501791981604) (lf 1663131) (lf 1663131)) (node (lf 1729453183866896448) (lf 8707908119275567382548) (lf 1729453183866896448) (lf 1729453183866896448)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 127557308317776) (lf 4764917767)) (node (lf 1400875) (lf 7526983236581629083676) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 918839885556187200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435940877) (lf 3457393) (lf 8560172052492199690288) (lf 5435940877)) (node (lf 3288719405) (lf 774706002158518302) (lf 3288719405) (lf 3288719405)) (node (lf 999913480043151502) (lf 891797947497889800) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 8560027915313891016712) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 918828892922937388) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258023) (lf 918828887084285996) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881943) (lf 891797948303196180) (lf 122610110881943) (lf 122610110881943)) (node (lf 1675403390463279156) (lf 9396289548) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 105014031999119) (lf 1032259) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 1080959576537169966) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 936839992360697894) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 7674728322658879438870) (lf 3408145) (lf 3408145)))) (node (node (node (lf 598025) (lf 3391821) (lf 135255903092846) (lf 598025)) (node (lf 90671650296583557193433100) (lf 7822203199355556839452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101424440460528091144) (lf 112158642372680) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986798631) (lf 1062977065811017832) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3408255) (lf 8707746009480191049784) (lf 12013707411)) (node (lf 7583834161) (lf 98966650126366) (lf 7583834161) (lf 7583834161)) (node (lf 15101206733) (lf 16845471756) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 792708309798223880) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301641) (lf 4832387126) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543157) (lf 94566456295468) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764505) (lf 11007123492) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826975031351) (lf 96766553096206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078338053) (lf 7822194189957278826520) (lf 29140078338053) (lf 29140078338053)) (node (lf 105565935485086) (lf 1080962874132201524) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585337444088922204) (lf 882802294390292528) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3473693) (lf 14496858148) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335435) (lf 3440941) (lf 130853695766576) (lf 1335435)) (node (lf 126455515504802) (lf 1080947480969265176) (lf 126455515504802) (lf 126455515504802)) (node (lf 680003) (lf 12885426230) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1130517868027969592) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3408225) (lf 118758262702116) (lf 112710479093899)) (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 963886876946251860) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033582820) (lf 81372987424776) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117110136283283) (lf 810737553593761820) (lf 1071975471724216388) (lf 117110136283283)) (node (lf 1089970077883973778) (lf 112160789856286) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544308434414017740820) (lf 1130534357749841932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 111225898279994892218925104) (lf 8560226073697495678984) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7969822186296669536392) (lf 13087260744) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564861) (lf 810743598894448686) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 16846258284) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 108861583835156) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 129755526299716) (lf 11074084997)) (node (lf 7046832165) (lf 116558433779736) (lf 7046832165) (lf 7046832165)) (node (lf 125907840311429) (lf 123153758814262) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239495) (lf 3178861) (lf 8707908129171172032550) (lf 3154239495)) (node (lf 131403519221927) (lf 8265096193911231774748) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730827) (lf 16845438984) (lf 16040730827) (lf 16040730827)) (node (lf 132507057873069) (lf 114358336749576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957885309060) (lf 86866250981406) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 1044920335231418382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085497268139327664) (lf 82472767504396) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 121506572181645) (lf 14362632278) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 918829989951537198) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 118758262923300) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 107762206408726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 15571026024) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 6420241642551826022428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503777927) (lf 954868682575216704) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1062963871671484496) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288440841) (lf 3228021) (lf 972891880533131312) (lf 3288440841)) (node (lf 4362477615) (lf 8855211861385427648542) (lf 4362477615) (lf 4362477615)) (node (lf 1071978770662473870) (lf 118757658787848) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438324271) (lf 6789149491433807593480) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118207768879239) (lf 11544059948) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 11543167020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 138003206012948) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 972874285930905612) (lf 16443662549) (lf 16443662549))) (node (node (lf 999903581552459918) (lf 702645109585575960) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 1008905279020384308) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 7674737329858134196246) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9195012228) (lf 3375445) (lf 16509829238) (lf 9195012228)) (node (lf 90673421238059478307602444) (lf 95667980976156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 14362001480) (lf 1679563) (lf 1679563)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 972891881070002232) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1008893184392478750) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430988) (lf 792718755963994124) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 972878683709046792) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261038683667218452) (lf 105564055601216) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115288703129) (lf 112161729380396) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272277) (lf 11812429872) (lf 15101272277) (lf 15101272277)) (node (lf 135805928259798) (lf 129751902421006) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 88255274414894044026257412) (lf 774702707247513624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 8265060178308352278580) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123710025179345) (lf 118759068229680) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408159) (lf 11006902308) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 114360350015526) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 95667712540696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 954862085505450036) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095056) (lf 1130533260654116912) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 3424599) (lf 8707610890496253411364) (lf 13624254603)) (node (lf 97318390243469) (lf 7822230220953321111580) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 1130537662861443182) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 864780748853870616) (lf 1071975470918910008) (lf 46731190542357)) (node (lf 1080969475564880044) (lf 8265006123018195828766) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 1130511268005314572) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186217) (lf 7305793433487435923464) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 119307280507029) (lf 12885426211) (lf 119307280507029) (lf 119307280507029)) (node (lf 516157) (lf 117659287601196) (lf 516157) (lf 516157)) (node (lf 778333) (lf 13154607172) (lf 778333) (lf 778333)) (node (lf 16577667257) (lf 8707655914397899292686) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1089541) (lf 3408175) (lf 114361557975096) (lf 1089541)) (node (lf 3825524773) (lf 105563317338136) (lf 3825524773) (lf 3825524773)) (node (lf 1613893) (lf 589878) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1130534360702631992) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3539297) (lf 8560081975002093977638) (lf 112711552966797)) (node (lf 61026049810447) (lf 864776898818342940) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 131955757547606) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 7305586267904576503816) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 918823944650850332) (lf 8560226107782356140102) (lf 117108257235077)) (node (lf 64325255864357) (lf 963857190132301854) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 16845488142) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 1071975467697684488) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 221203) (lf 1080976073842098252) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 864786790799114286) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1269888) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634616894) (lf 135249863294996) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 14497136710) (lf 11074183301)) (node (lf 7046897713) (lf 131951596797976) (lf 7046897713) (lf 7046897713)) (node (lf 1026937276495052932) (lf 954868679756546112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1130517868967493702) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3342701) (lf 972878686393401392) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 117658213859356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845521) (lf 1130494775062216712) (lf 16040845521) (lf 16040845521)) (node (lf 130307497500845) (lf 134149546344456) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 13087522846) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 137998239793166) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662515) (lf 107761535320076) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651873420) (lf 15033172035) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 8855401021365870575662) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1130500274633703462) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 130851950936086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 1769600) (lf 11208417415)) (node (lf 15772016811) (lf 7822194192156302082076) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 1008911878103760960) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 138002668978256) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080049508360) (lf 3252619) (lf 118759068008496) (lf 1225023080049508360)) (node (lf 7583703087) (lf 7527055295275178770462) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 1130534357481406472) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 747672313524437000) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963857191877664914) (lf 11678277678) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1515577) (lf 8265006130714777223212) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 16845553686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705544077493) (lf 8707745985290935238668) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 417827) (lf 8855148807692109463576) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 7822284277342989189172) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 1130537658029604902) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 8707908120375079010326) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 135251071254566) (lf 1335429)) (node (lf 1368103) (lf 810731500642664472) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 1080962875072053300) (lf 106115624304824) (lf 106115624304824)) (node (lf 942181) (lf 1107982275759226928) (lf 942181) (lf 942181))) (node (node (lf 3020005387) (lf 3391835) (lf 8560081973902582349860) (lf 3020005387)) (node (lf 130303739076749) (lf 864776894657511452) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 963882478899740748) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122309) (lf 10939990040) (lf 972886384317087812) (lf 46732801122309)) (node (lf 3691421747) (lf 918821190503039006) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 118756651261964) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 8707745983091911983112) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715094446217) (lf 112155286896707) (lf 101715094446217) (lf 101715094446217)) (node (lf 1007677) (lf 1008900882987483180) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 13959913552) (lf 761883) (lf 761883)) (node (lf 15638143161) (lf 118756786307086) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 130854232637496) (lf 4630618117)) (node (lf 3288653833) (lf 1008889885857742872) (lf 3288653833) (lf 3288653833)) (node (lf 46734412128261) (lf 13690830902) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 936856485035114564) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707914) (lf 3260771) (lf 8560118003799113007142) (lf 918828892453707914)) (node (lf 91277957880799342247591950) (lf 85770363273244) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 16107159664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 9076473698983914684424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 10469531676) (lf 1044953874765250640) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 1080950780444147742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 792718756098211854) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 1044909888931430408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 13691805772) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 792723697592205339) (lf 2056403) (lf 2056403)) (node (lf 70927023743041) (lf 7674674278363839266836) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 135253218738246) (lf 1543626759)) (node (lf 10920940896786848202788) (lf 6420178592157042720796) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12027736550504451858498) (lf 7822338327135587500096) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 1130533262130511942) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 3285391) (lf 7305793455477668479024) (lf 783713206178758790)) (node (lf 8781505959783715618958) (lf 10470015004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966907023) (lf 1130504670667014152) (lf 14966907023) (lf 14966907023)) (node (lf 1080994218401956012) (lf 6493992579054663139336) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47830836371475) (lf 864785690750451747) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508519) (lf 810742499382820908) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 1130494775867523092) (lf 135804250415315) (lf 135804250415315)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 16107724912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 123156980039726) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 882796796832153638) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 6789149499130388987926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3293515) (lf 15570305128) (lf 1122313)) (node (lf 59926672416805) (lf 7084333436405832597532) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 954875276826345544) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 138005085618292) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 3416479) (lf 7674728341350577111096) (lf 1543675923)) (node (lf 62126769446957) (lf 783713205037154334) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510223433) (lf 1130481581190922252) (lf 6510223433) (lf 6510223433)) (node (lf 16040943791) (lf 7674638242969750470664) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 954862087988478004) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 918828887084433452) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 138003206029334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260727) (lf 7674521152677973508110) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1466531) (lf 6641602569237720039448) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 918833285130944564) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313297) (lf 137999850405926) (lf 70925010313297) (lf 70925010313297)) (node (lf 3375389) (lf 107763145932836) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 14496956464) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 864774695634255896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 954868679756480566) (lf 565315) (lf 565315)) (node (lf 876611) (lf 882806692436803640) (lf 876611) (lf 876611))) (node (node (lf 5167751181) (lf 3539291) (lf 972885282657959972) (lf 5167751181)) (node (lf 8707709976289488486540) (lf 1008892084880850972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1080976069211586636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040712) (lf 972854494452875272) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235091) (lf 711654507528044572) (lf 8707800059272789360708) (lf 117108257235091)) (node (lf 12148170899) (lf 7822338308443889827870) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 1130531059214909452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129454063665) (lf 8560181037701221892104) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 828746454143238280) (lf 1335368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007679) (lf 810743595270570030) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 15570526312) (lf 680011) (lf 680011)) (node (lf 1108019664322756792) (lf 96766955749396) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 78582687194285503361908741) (lf 3424567) (lf 114362363281476) (lf 78582687194285503361908741)) (node (lf 7046750217) (lf 7896125281440327368728) (lf 7046750217) (lf 7046750217)) (node (lf 97926681115943859833552900) (lf 14362001462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819))) (node (node (lf 2080497675) (lf 3211625) (lf 1044953871946678310) (lf 2080497675)) (node (lf 97318524510351) (lf 112160655638556) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429734148749316948012) (lf 101164197019656) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7822230220957885309074) (lf 89620801306654) (lf 8707908152260916215888) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 7527055302971760164908) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 1130512367651176462) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8892402629997261095088) (lf 78074720927756) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10478164998020038606868) (lf 14228676692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 11677532206) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 882795697320525860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 90170020102166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 129756331606096) (lf 4765048839)) (node (lf 3154485291) (lf 7822131141761518780444) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 8265096213702441074752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 138001997889606) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288457225) (lf 3482023) (lf 7674737344151785357360) (lf 3288457225)) (node (lf 35737416622125) (lf 7527046288075924013086) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071971074081079438) (lf 1130512367248523272) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574827) (lf 8707601867903835865096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633258007) (lf 954857684640120876) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 1130512368053829652) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675403390463148084) (lf 6789140486433576091660) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 855771350710796430) (lf 1597566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864795044384964764) (lf 11677974574) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8523620447) (lf 1130517866820010022) (lf 8523620447) (lf 8523620447)) (node (lf 3440913) (lf 972885281718435862) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899151881) (lf 3457357) (lf 15972958318) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 7895990175650529263644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532530700077023240) (lf 1080980466318344264) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 6912794663) (lf 1130533264412213352) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 3441023) (lf 7674737348549831868472) (lf 14161191059)) (node (lf 925745) (lf 810734802801426462) (lf 925745) (lf 925745)) (node (lf 16174948557) (lf 738675560435449868) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 7231952413996934955016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759285257) (lf 442403) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 7822338316140471222316) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272279) (lf 16845668388) (lf 15101272279) (lf 15101272279)) (node (lf 13798700558169410289718) (lf 101164599672846) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 55528894341157) (lf 8264916047727113371672) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 12080185396) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695248) (lf 1130511270421233712) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490077) (lf 127554355527716) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597579) (lf 3457325) (lf 135251742343216) (lf 1597579)) (node (lf 1035923583015338118) (lf 10200989720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 105561572507702) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 138003206307896) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835723) (lf 3440993) (lf 8707908128071660404772) (lf 112711552835723)) (node (lf 26941189316623) (lf 7822284264148849655836) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 123159530176596) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657349) (lf 89620667088924) (lf 1098997069488488516) (lf 86321931657349)) (node (lf 1482805) (lf 918821193858514974) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509764628) (lf 1098963530625744908) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192107241) (lf 8707800026287440527368) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850667656) (lf 954875276826345539) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548467) (lf 864786790262161454) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 15973179502) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 114359142055956) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 130855037943876) (lf 13221568645)) (node (lf 3825508361) (lf 954846692342661144) (lf 3825508361) (lf 3825508361)) (node (lf 125908377182341) (lf 16107044918) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 3195245) (lf 1044926381605847078) (lf 3154370575)) (node (lf 105015240155279) (lf 8855392004271011168284) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415695) (lf 738675560167014408) (lf 14027415695) (lf 14027415695)) (node (lf 130307900154029) (lf 14496628744) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 918821190502998046) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8855220876281263800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 1130531059349127182) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395))) (node (node (lf 121508719730837) (lf 14362001475) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575925) (lf 8265096203806836424750) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1044925283906158628) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 108861718052886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 15839461484) (lf 13355786375)) (node (lf 11745468587) (lf 774704901438930972) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 117660629778496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 1130533262801600592) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435924489) (lf 3277173) (lf 936845488106897456) (lf 5435924489)) (node (lf 401455) (lf 94568603549726) (lf 401455) (lf 401455)) (node (lf 1712209) (lf 138003205914632) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 7674593206973476683784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532435) (lf 11543273516) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 94566456148012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1044920335634071572) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 7674674273965792755724) (lf 16443662517) (lf 16443662517))) (node (node (lf 8191210140077751713934) (lf 8264843990133075312664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 12080037940) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 1062940781927301158) (lf 8523603999) (lf 8523603999)) (node (lf 3391763) (lf 972886381230080022) (lf 3391763) (lf 3391763)))) (node (node (node (lf 83572078723204) (lf 3391829) (lf 6494001601647080685604) (lf 83572078723204)) (node (lf 97318390292645) (lf 783712105525526556) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 15033172040) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 138004279591016) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3277185) (lf 8560226100085774745656) (lf 1220629)) (node (lf 132504104607919) (lf 10603642910) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 70926084202601) (lf 8560117987306438590472) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1261038683667218440) (lf 954868679756480547) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526453) (lf 918828890439909420) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 16845766704) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577896681) (lf 135249460641806) (lf 16577896681) (lf 16577896681))) (node (node (lf 99517413499013) (lf 7084333434206809341976) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 112162266251316) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890961617) (lf 138003206242352) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440927) (lf 96768163708966) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 14496874534) (lf 1106053)) (node (lf 1026915284114751620) (lf 783709906502271000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115557171377) (lf 117659824472116) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958062288) (lf 1071953478740197424) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 11476787339) (lf 3473751) (lf 747687706687225892) (lf 11476787339)) (node (lf 130304007577765) (lf 8264952078723155656732) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 116561923440716) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 138004682244206) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 83567716098072) (lf 1098997068683182136) (lf 46732801155093)) (node (lf 131954281685166) (lf 8855301933377975222302) (lf 131954281685166) (lf 131954281685166)) (node (lf 16309199059) (lf 1130512367516958732) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 7674728314962298044424) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462601) (lf 12886237248) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 963864886713696300) (lf 499763) (lf 499763)) (node (lf 761939) (lf 16845930564) (lf 761939) (lf 761939)) (node (lf 16443580633) (lf 972878684111699982) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 872488965) (lf 3440943) (lf 14497022008) (lf 872488965)) (node (lf 2617548809) (lf 864774699795087384) (lf 2617548809) (lf 2617548809)) (node (lf 46734412161093) (lf 8456306742) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1107986673805738040) (lf 1990887) (lf 1990887))) (node (node (lf 774704907278172292) (lf 3162467) (lf 792724802472640550) (lf 774704907278172292)) (node (lf 61026049777679) (lf 918820090991411228) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 14362329174) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 7674521149379438624776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 918820090991370268) (lf 8707800060372300988486) (lf 117110136316053)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 738675560569667598) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507191877809) (lf 1108004264716713992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286299) (lf 13690830883) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 7527136368864564609070) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 2056320) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186097745982) (lf 9933160468) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 127556637229126) (lf 13221666949)) (node (lf 7046832137) (lf 1080947481909264408) (lf 7046832137) (lf 7046832137)) (node (lf 8412670172895966150788) (lf 1080969471201968192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 118760544624710) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480967) (lf 3162479) (lf 8560118009296671146032) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 123155772080156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 792718755695558664) (lf 16040730767) (lf 16040730767)) (node (lf 1080994218402152652) (lf 135249057988616) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 30238247673863) (lf 783720904101576748) (lf 30238247673863) (lf 30238247673863)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 10403086356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 114358605185036) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 117659421818926) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 828753601303609382) (lf 15101305037) (lf 15101305037)) (node (lf 3391749) (lf 134150485868566) (lf 3391749) (lf 3391749)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 129757942218856) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 131954281152576) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 138004280311912) (lf 7986815079) (lf 7986815079))) (node (node (lf 1225023082331226124) (lf 3449251) (lf 1044931879163985968) (lf 1225023082331226124)) (node (lf 4362477613) (lf 8264925058224903012382) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 1130537656016338952) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 6789194527430081380360) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 11677491246) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558581) (lf 8855301941074556616748) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1130504671606538262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 972891878117212172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 86871619387416) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1107976778201088038) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 91270471270436) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 11141120038) (lf 1597573)) (node (lf 3691372583) (lf 8264952076524132401176) (lf 3691372583) (lf 3691372583)) (node (lf 106115624304816) (lf 12080627764) (lf 106115624304816) (lf 106115624304816)) (node (lf 876647) (lf 1130538758212337712) (lf 876647) (lf 876647))) (node (node (lf 3020005381) (lf 3440987) (lf 792723702961012772) (lf 3020005381)) (node (lf 6936768500368374268044) (lf 85766739247132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 123158993305676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274569) (lf 6051162634893771505672) (lf 7047274569) (lf 7047274569))) (node (node (lf 83418980840614172431630340) (lf 10201096216) (lf 8560181070686570725444) (lf 83418980840614172431630340)) (node (lf 3557187603) (lf 1080950779504295966) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 118757658820620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 882780302345797640) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307280490633) (lf 112163272884296) (lf 119307280490633) (lf 119307280490633)) (node (lf 516147) (lf 131952938975276) (lf 516147) (lf 516147)) (node (lf 778315) (lf 16846028880) (lf 778315) (lf 778315)) (node (lf 135256306680024) (lf 82473304375316) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 135252279214136) (lf 2483200005)) (node (lf 7046832167) (lf 1080947480969412632) (lf 7046832167) (lf 7046832167)) (node (lf 55530505150469) (lf 112158642372662) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925315) (lf 1130517868833275972) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3309923) (lf 828753599491670054) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 7822338307344378200092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 698134917183275016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429734148749317144652) (lf 90169080578056) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117110136283269) (lf 13087506460) (lf 1062968273274765392) (lf 117110136283269)) (node (lf 101716973740197) (lf 10604232734) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1130500273023090702) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506789224625) (lf 8781713103371979554824) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1286173) (lf 112163273293900) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 864786794422992942) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 792723704772952100) (lf 1728667) (lf 1728667)) (node (lf 70927023611969) (lf 972878684514353172) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 13288603718) (lf 4764852231)) (node (lf 10920940896786848202760) (lf 711654506655629340) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12027664485213765386246) (lf 8855355995265201438784) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443580645) (lf 1130534361642156102) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739465) (lf 3309935) (lf 7674728336952530599984) (lf 1006739465)) (node (lf 8781505959233624260750) (lf 6420241643651337650206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 882790748243132424) (lf 16040648847) (lf 16040648847)) (node (lf 1067481769849749676) (lf 6789140484234552836104) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 864785690750533676) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 1130500273425743892) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 131954482593904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 1008901982499110958) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1130511269750145062) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 972874286601994262) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204809) (lf 3342667) (lf 135255768875116) (lf 204809)) (node (lf 59926672416781) (lf 783712101901647900) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 1080976068271767624) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 138005219836022) (lf 7449927751) (lf 7449927751))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 972885284000137272) (lf 82814444134824463330082835)) (node (lf 7583703085) (lf 7527082316872943042590) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 698139315498287116) (lf 7583965257) (lf 7583965257)) (node (lf 16040911023) (lf 972874285662470152) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 12080930868) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 954857684640268332) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509781) (lf 1130534358420930582) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975162455) (lf 90169483231246) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 954862082686779444) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695248) (lf 828759098861748272) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3391773) (lf 108862657576996) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 127555160834096) (lf 1597575)) (node (lf 127005338427527) (lf 918817891968008216) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 1008911876090232886) (lf 581699) (lf 581699)) (node (lf 942147) (lf 1130511270958104632) (lf 942147) (lf 942147))) (node (node (lf 42334217805837) (lf 3318163) (lf 1044953871812460580) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 10469425180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 13691240524) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 78074452492296) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 1044953873959944260) (lf 99516339626131)) (node (lf 16308936883) (lf 7896125284738862252062) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 1062934733606715404) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926083956785) (lf 891787501600555016) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 972861642219094152) (lf 589891) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 16846225512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135255501242552) (lf 101165002326036) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 14497120324) (lf 9463472261)) (node (lf 3825606693) (lf 112160387203096) (lf 3825606693) (lf 3825606693)) (node (lf 125908377247941) (lf 1080987063388209206) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154239499) (lf 3228009) (lf 1062968270456193062) (lf 3154239499)) (node (lf 105015240155303) (lf 918820094346887196) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898083468) (lf 1130485978969063432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429734148748914294828) (lf 107761266884616) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7822230218758660702340) (lf 86865915330590) (lf 1062977069904658536) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 7822203208151649861676) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 118757658837006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919390896) (lf 972855594232954892) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164998020038606860) (lf 1080981571400237142) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 95665967923246) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 891802896575283236) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 96767089967126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 135253889826896) (lf 9597689991)) (node (lf 7181017131) (lf 86871887822876) (lf 7181017131) (lf 7181017131)) (node (lf 15503909063) (lf 8855392024062220468288) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1044949473161969744) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435940873) (lf 3178869) (lf 972886382974910512) (lf 5435940873)) (node (lf 3288719405) (lf 7822194193255813709854) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065159822) (lf 936833943771676680) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826572574823) (lf 738665114269679624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 87421443301511) (lf 1080958479508570156) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633159703) (lf 963864884029079596) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 936833944576983060) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 6789149493632830849036) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999886538786652302) (lf 6420169582758764707864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 864790088797044788) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 138003206160422) (lf 6510338079) (lf 6510338079)) (node (lf 3457297) (lf 8560172038198548529174) (lf 3457297) (lf 3457297)))) (node (node (node (lf 83572078723204) (lf 3539277) (lf 135256305746036) (lf 83572078723204)) (node (lf 90673421184014633310388236) (lf 8264925057125391384604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663051) (lf 14227767368) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1130534363923857512) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 3473791) (lf 972886383511781432) (lf 12013723795)) (node (lf 7583834161) (lf 864777994169139230) (lf 7583834161) (lf 7583834161)) (node (lf 16175079633) (lf 747682759690207244) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202605) (lf 7305739390291907379208) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10330428896601853558792) (lf 1335350) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 8265060173910305767468) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 11141341222) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577880279) (lf 114358739402766) (lf 16577880279) (lf 16577880279))) (node (node (lf 55528357404677) (lf 8855211858086892765208) (lf 55528357404677) (lf 55528357404677)) (node (lf 70922862567481) (lf 98964502806580) (lf 70922862567481) (lf 70922862567481)) (node (lf 1585337444088922192) (lf 1130512369932877872) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3522845) (lf 134151425392676) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335443) (lf 3506477) (lf 11812208688) (lf 1335443)) (node (lf 126455045701766) (lf 83571339870232) (lf 126455045701766) (lf 126455045701766)) (node (lf 1630403) (lf 112155286896694) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1044936279022436408) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3473761) (lf 1044925282094219300) (lf 95118293049477)) (node (lf 61026184060967) (lf 8265006121918684200988) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 131955623329876) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 82472499068936) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516339658901) (lf 864780749122306076) (lf 1108004268743245892) (lf 99516339658901)) (node (lf 31339638579221) (lf 8855392005370522796062) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530437) (lf 137998105575436) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107217) (lf 936823497874341896) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850651272) (lf 963882476215304259) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 1008901980485500974) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 16846274670) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 14496727060) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 135253084520516) (lf 10000375941)) (node (lf 7046897701) (lf 117657945423896) (lf 7046897701) (lf 7046897701)) (node (lf 1026937276964839618) (lf 131949851967542) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047258181) (lf 1098986071620747332) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3244397) (lf 7231952435987167510576) (lf 96217938911371)) (node (lf 131403519221903) (lf 116558702215196) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966988999) (lf 1130493675550572552) (lf 14966988999) (lf 14966988999)) (node (lf 132507057823949) (lf 127552476479496) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 17044108140563) (lf 918841536971112478) (lf 17044108140563) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 95669054717996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 91268860657676) (lf 7986896979) (lf 7986896979))) (node (node (lf 846763051944411276) (lf 14362894422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 8855392014166615818286) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1062939682415673380) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 14496743446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 15973679214) (lf 10134610055)) (node (lf 11611234443) (lf 7084324429206577840156) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 963875881829974080) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1130534362313244752) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436219405) (lf 3309941) (lf 1044953872617766960) (lf 5436219405)) (node (lf 7583703087) (lf 774706005782396958) (lf 7583703087) (lf 7583703087)) (node (lf 53331750395977) (lf 1044920334828765192) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 972868788104249352) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118208171532423) (lf 13087637548) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 864785691287486508) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 1130531059751780372) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547861) (lf 972878683977482252) (lf 16443547861) (lf 16443547861))) (node (node (lf 303139) (lf 85772107743256) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 98964502659124) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 1130533259983028262) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 8560181045397803286550) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10201669766) (lf 3424597) (lf 6789149506826970382372) (lf 10201669766)) (node (lf 130304007577771) (lf 7084360458003596869660) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 16107044936) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1130534364192292972) (lf 16577847527) (lf 16577847527))) (node (node (lf 46730922074131) (lf 131954482479139) (lf 8707800052675719594040) (lf 46730922074131)) (node (lf 132504104607917) (lf 86869874753566) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 828747552983023628) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 8707691939896383438856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261038683667202056) (lf 954868685058244672) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416622745) (lf 8855392013067104190508) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 12349300792) (lf 14564368537) (lf 14564368537)) (node (lf 16577896633) (lf 9530507278) (lf 16577896633) (lf 16577896633))) (node (node (lf 125906229502117) (lf 783709902878392344) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601584) (lf 918833288486420532) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1013431976714764496) (lf 1044931880975925296) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473695) (lf 101166210285606) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1138821) (lf 3326245) (lf 127554489745446) (lf 1138821)) (node (lf 1026919682161262724) (lf 810731499434704920) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 123157382692916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709823844560) (lf 1130534360165761072) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 6789194542823244169252) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 98966515908636) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 954875279644983372) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 138005084897396) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465157) (lf 918817891968114712) (lf 118759604879416) (lf 29139004465157)) (node (lf 131954281685164) (lf 105563719991326) (lf 131954281685164) (lf 131954281685164)) (node (lf 14295916691) (lf 936833944040112140) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 972885280778911752) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119307280507017) (lf 12885450816) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 8855446056262632734764) (lf 499755) (lf 499755)) (node (lf 761931) (lf 13288824902) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 828740405352136718) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 127555697705016) (lf 4630585349)) (node (lf 7046750245) (lf 918817891968155672) (lf 7046750245) (lf 7046750245)) (node (lf 55531042054213) (lf 963882476215304246) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892547) (lf 138001058365496) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 3195235) (lf 7674674288259443916838) (lf 918820095354028164)) (node (lf 91276186993368266130636814) (lf 954848888547246108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 131956428636256) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 972859992011096072) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 1044953874094161990) (lf 99516339626117)) (node (lf 64324987297813) (lf 1008893186406088734) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 747682759824424974) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 118756383653896) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 13691543628) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 747687700647411739) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 6494001592850987663380) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 129755660517446) (lf 13221798021)) (node (lf 7046897673) (lf 10201579544) (lf 7046897673) (lf 7046897673)) (node (lf 1630279) (lf 12885491776) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 138003206422598) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 3211631) (lf 8781478938181588418608) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 1008892086894460956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040681671) (lf 1130500272620437512) (lf 16040681671) (lf 16040681671)) (node (lf 1080994218402152620) (lf 9127854088) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47832447000599) (lf 878297596391964716) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 8855247897879028072492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 738675560972320788) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 14496661516) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 963865986225324078) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 828753599156125734) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 135249997512726) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 130857453863016) (lf 13356032135)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 1080969472141819968) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 138004548747372) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023082331226120) (lf 3187075) (lf 1107982273947287600) (lf 1225023082331226120)) (node (lf 401453) (lf 8855220868584682405918) (lf 401453) (lf 401453)) (node (lf 7583965261) (lf 1130538755527983112) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058031) (lf 7231916385199915925512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963857191877664902) (lf 13087653934) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 936833944711200790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 711652312464211992) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 105565196386356) (lf 8523341871) (lf 8523341871)) (node (lf 1826975) (lf 1130538757541249062) (lf 1826975) (lf 1826975)) (node (lf 3473689) (lf 96768029491236) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 101166881374256) (lf 1138823)) (node (lf 3154436103) (lf 98966247473176) (lf 3154436103) (lf 3154436103)) (node (lf 106115624272048) (lf 105557948629046) (lf 106115624272048) (lf 106115624272048)) (node (lf 942183) (lf 96767426166832) (lf 942183) (lf 942183))) (node (node (lf 3020136461) (lf 3473755) (lf 972878685588095012) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 918820090991263772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 1008918475173527628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047258185) (lf 6789032397843495747592) (lf 7047258185) (lf 7047258185))) (node (node (lf 86321931657363) (lf 13087473688) (lf 972891881875308612) (lf 86321931657363)) (node (lf 7717953587) (lf 10603790366) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 138003205947404) (lf 1744981) (lf 1744981)) (node (lf 70926084153425) (lf 7674737322161552801800) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 119309428007061) (lf 116553870278723) (lf 119309428007061) (lf 119309428007061)) (node (lf 516139) (lf 1080958477025542188) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 1769627) (lf 1007711) (lf 1007711)) (node (lf 135256306679992) (lf 7674521155976508391444) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 12349079608) (lf 4630683653)) (node (lf 3825524745) (lf 10201137176) (lf 3825524745) (lf 3825524745)) (node (lf 97926681079912863791333380) (lf 1008922871206674486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 118760410406980) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707908) (lf 3342691) (lf 972891879862042662) (lf 918828892453707908)) (node (lf 91277957943850287122137102) (lf 8265060165114212745244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 1130480481410842632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429734148749317144620) (lf 91268592222216) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6641530511650192507012) (lf 774708756708950046) (lf 1071975472529522768) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 783720896786710572) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1130504671069667342) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 1062924287440945160) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478020865789331144716) (lf 14228414548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 918829986596061230) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130500274499485732) (lf 2056395) (lf 2056395)) (node (lf 70926084087873) (lf 118757188960276) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 14497218640) (lf 2617434119)) (node (lf 10920940896786848186376) (lf 711654507863588892) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 12027736542807803314182) (lf 112163071557696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288457229) (lf 3375473) (lf 972885283463266352) (lf 3288457229)) (node (lf 1450033) (lf 7084324430306089467934) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159878) (lf 1130511267736879112) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1080994217999302828) (lf 972867688592605192) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84023517546404981246148614) (lf 107213927022636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 94562832269356) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 882790749048438804) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403390463279188) (lf 135249326424076) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 86441664369572064459407374) (lf 1335422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 131953073193006) (lf 12685058205) (lf 12685058205)) (node (lf 1008927826794610844) (lf 1130512369261789222) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375377) (lf 7674674279463350894614) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899151881) (lf 3375437) (lf 15838740588) (lf 4899151881)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 13690830920) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 16846094464) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3383707) (lf 8560172056890246201400) (lf 10134659219)) (node (lf 532529) (lf 8264952079822667284510) (lf 532529) (lf 532529)) (node (lf 7584096337) (lf 10403020812) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 8560081958509419560968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 31337759301653) (lf 12080144436) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 11543314476) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 137998776664086) (lf 14564384981) (lf 14564384981)) (node (lf 69826975162423) (lf 91268994875406) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3557138469) (lf 7527046284777389129752) (lf 3557138469) (lf 3557138469)) (node (lf 12819226783) (lf 963869282075738164) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 1130504673351368752) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440925) (lf 114360215797796) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 129754184122416) (lf 1204363)) (node (lf 95668720124038) (lf 1008889885857595416) (lf 95668720124038) (lf 95668720124038)) (node (lf 614467) (lf 1080969471201902646) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1130512370469748792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3375457) (lf 1062968270321975332) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 85770363125788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 117661971955796) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145189) (lf 972855593964519432) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108525670547) (lf 783715955829489692) (lf 1062968272469459012) (lf 117108525670547)) (node (lf 16308920467) (lf 8265060166213724373022) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879316) (lf 1130533258238197772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111225898279995991998988336) (lf 972891877848776712) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 972878684850667668) (lf 1597512) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124558540946620442) (lf 98967723868206) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 15838961772) (lf 1827037) (lf 1827037)) (node (lf 134155989614776) (lf 107762072190996) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 127556503011396) (lf 10000343173)) (node (lf 3288637449) (lf 918817895323631640) (lf 3288637449) (lf 3288637449)) (node (lf 117111747289221) (lf 15033172022) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1062957274601717828) (lf 1876069) (lf 1876069))) (node (node (lf 2080497671) (lf 3309929) (lf 118758396919846) (lf 2080497671)) (node (lf 97318524477583) (lf 7896161312436369653788) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415751) (lf 10402988040) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873101) (lf 108860778528776) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230220957683957892) (lf 864780749256523806) (lf 134154915151988) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 7895990184446622285868) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 138003205963790) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367650955440) (lf 81373255860236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 103914386137229) (lf 14362001443) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 112161863598126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1130512369127571492) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 101165136543766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 13959692368) (lf 10134560903)) (node (lf 7181033515) (lf 711654511487467548) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 116561118134336) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1130531063778312272) (lf 15906676901) (lf 15906676901))) (node (node (lf 5436219407) (lf 3195253) (lf 8560181059691454447664) (lf 5436219407)) (node (lf 62125695688749) (lf 8264916051025648255006) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978771065127054) (lf 1130517864806744072) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826572574767) (lf 6494001586253917896712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171548823) (lf 1080971124496269356) (lf 118208171548823) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 1008900880973873196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 1130517865612050452) (lf 135804250415255) (lf 135804250415255)) (node (lf 1675403389523623988) (lf 6789194529629104635916) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 999903581552459926) (lf 7084252369413516525592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 918833285130797108) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1044926383417786406) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 8707745990788493377558) (lf 3490065) (lf 3490065)))) (node (node (node (lf 83572078723204) (lf 3195219) (lf 16375611508) (lf 83572078723204)) (node (lf 90673421238059478307651596) (lf 8855220867485170778140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12175328511995280900106) (lf 116556688949320) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 3506559) (lf 8560181064089500958776) (lf 14161207443)) (node (lf 106114751783085) (lf 918821190502891550) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 1130494775330652172) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 7674674271766769500168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261021641035644936) (lf 548918) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543129) (lf 8855355984270085161004) (lf 4362543129) (lf 4362543129)) (node (lf 14564384921) (lf 16845684774) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 14496677902) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894275589) (lf 94568200896536) (lf 55528894275589) (lf 55528894275589)) (node (lf 11806208975238779568176) (lf 7822338320538517733428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585337444088905808) (lf 1130517867491098672) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3359007) (lf 135250937036836) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597587) (lf 3522861) (lf 107764488110136) (lf 1597587)) (node (lf 1035923583015338118) (lf 7527136356769936703512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 116553870278710) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1130531062167699512) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3490145) (lf 6789194543922755797030) (lf 112710479093893)) (node (lf 61026184060943) (lf 8855301932278463594524) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 14228111444) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 6789077433839769534472) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525703317) (lf 85766739353628) (lf 118760410185796) (lf 117108525703317)) (node (lf 29140480991253) (lf 116558836432926) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 1130485979371716622) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107185) (lf 1044953869933412360) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 237595) (lf 1008918473160097827) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 11677384750) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 16510050422) (lf 1810587) (lf 1810587)) (node (lf 70927023792239) (lf 127553281785876) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 13154385988) (lf 11074117765)) (node (lf 7046733833) (lf 963853891597418520) (lf 7046733833) (lf 7046733833)) (node (lf 954875284410613892) (lf 1032246) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258149) (lf 1130537660042870852) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 3260781) (lf 7305739412282139934768) (lf 10671480971)) (node (lf 131403384938639) (lf 954848891365916700) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730823) (lf 747672307484549128) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 129751499767816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238247673875) (lf 10940039198) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759972) (lf 783720901618548780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 1071941932995690510) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896691) (lf 96766418878476) (lf 16577896691) (lf 16577896691))) (node (node (lf 990878240020267148) (lf 15033172003) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 792724797103849499) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 127553416003606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 16376332404) (lf 11208351879)) (node (lf 15772000427) (lf 774704902646890524) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 8855446067257749012544) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1130537660848177232) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5436219401) (lf 3342709) (lf 1062968271127281712) (lf 5436219401)) (node (lf 4362477615) (lf 7084333437505344225310) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418185) (lf 1130531058946473992) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 8560036922513145774088) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 711652314142883974) (lf 864786796906020910) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407757334) (lf 7527136367765052981292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 137998642446356) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 8707691942095406694412) (lf 16443547829) (lf 16443547829))) (node (node (lf 319523) (lf 702645113209454616) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 864790089333997620) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 1071947981182058534) (lf 1843423) (lf 1843423)) (node (lf 3326229) (lf 972891878788300822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10201669764) (lf 3359063) (lf 972868789983297572) (lf 10201669764)) (node (lf 95119232770189) (lf 810733699665920028) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 131949851967560) (lf 1925323) (lf 1925323)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465171) (lf 702645109250031640) (lf 936849886153408568) (lf 29139004465171)) (node (lf 105564995961004) (lf 864777994706092062) (lf 105564995961004) (lf 105564995961004)) (node (lf 7718215763) (lf 1130504670935449612) (lf 7718215763) (lf 7718215763)) (node (lf 62129856913457) (lf 8781478916191355863048) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122774184073) (lf 963875884313002048) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 116559775957036) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 16845832248) (lf 15101272217) (lf 15101272217)) (node (lf 16577798361) (lf 6789194530728616263694) (lf 16577798361) (lf 16577798361))) (node (node (lf 125905692565637) (lf 8264925054926368129048) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705568816) (lf 7896161325630509187124) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1013431976714764496) (lf 1130531061630828592) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490079) (lf 107763280150566) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p38757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcbc1db528588f21352941c69b0d61453634d914c83af075c91452818cf214aa93fc2b7238912a631386290041129e02084a90881126625384990b6549f62ac85b2914f19b436f485791d2229c30b47bf8f7e215a905c85b241549ee2098027086149de20d9276a4f31f5c3fc5277808a110a93ac67b043949ce0c8807ca4e314a4098526f90be49bc34945518c561bba2a6c5510a9a16ca937c895116d47e642c88b08ad310748fc45678ace16842b4526d8ae249ae2818564a4d31cfc32c8634a4cf196429391faa2bf106c8af44518cde150422851ef830e47ba932c68300b6116a931c03524491f7e31886250fbd4986004800502bd1f860028160868f232c3f04343868e0e6c1a1525f83421e642e983e90f46454c0e5519380ce464a92ec1570bca159292dc11f0b9614d292cc4f524af177c301525597ce494e1dd83bd1691494601a8075001e02a20b3d02502e63e720b1c1670022058a927d24f24a23fcc11d9026a4a308fc1238fe8a49f3af4759823d1d59493683b8ff9064e3e92925ce991d860c9c756524983ca00fc100524787b649162ea91daa4870dd41b383711425490623c84d0a47f3e74812816f1f7948f6077812e8d9f005c04c91648d971b3c30d86ca9037234c40d481f909a207a91dc253055948e632e82088a47148c2d952378102029291ac0bf00413d9e0498f66843f0fbc10f523381de0582918c6190c361bba917c5a509a123d6156879911e948b60778134a45704ac1a052298102032a913c5e30b65489604080a8a2eb069c8ba85b2a4471a1410f449387d6124a303c5970c0d48862ef85ff0c0f166c26741d78bce075a302c6070b2e181290fc35b11e723cc419c8e5106507661f781d8838706940e1521d8bc217fa90dc081014d48660d581a5014d485e282874aa42b22cc909c8e911ad48460f4825d0041483e1f58406a41b004c31a520b8ce6113e20a844e900b201446dc8cb11b548260c391d0a40f0114098520583ce1a0431a520381ee153428652018d02016410d51ff85ee1bba8fec05509a121f6472887ca3f7106c8fcc03b088547de31a879b0e8a16ca8fac1dd005218fc0fc51f38006200c47387b287f30f641fc442f882610ba225c415089521664738858a3e347c48f9900704423fca8f9c239045a3f928f8cfe7202a089c7fd51ef80ae01da8f6c05b09a147ae03384d08e831e6c3a051e9882618f4234842ea3cf11e4256427d84fa0eda8f2c5df0bfd1d063a085b2810b096c04280caa3c7478c06e80cf1ee9478e79980d71e8902be0778130815702ac00380aea3c3139407251dba3b617c28efc1a107c205040e551dd8be6476e1fe91d9913e22844244587834e075a249c25b05ee0b22247c48f0b0e124a8ebc54723ab1f1c3fd51d398c2104665387ab195104e617d8730826704cc0048138881f079401c865b0672081a03fc4110732103a03ec07f000a01f28e8c05700f91ee6022843e8f6f000c3dc87b6892f020c24b80a8a39f17cc3d291cda2a2225a8c3c2f7230d472e44d87e591ca1f928e4c64f0879471e3288698843b079c10e452b883a1f7a290c5210a5616ca8e2c1e70cf6086a8e1c7610f25470620e867908b546fe0228134a36306948d851bd81de059210bc1e7042d46ee20d8442a373106c0f28047004146de28185b2894b1954252843c9a8317242d948c591ce23123dfc7bf11b912f625b84bd0ab616ca69fcd411a7e16ca8dac65d008e11028d9c89510ad201e39683048fbf155422d47c38f86201a15ac7c30fbd021e0d5808685630ad415883b6a36316cc1d081c4a35f1ea45c6519f898212fc16447cd900217cc3e688a28fef467c3fb51ad8da20b228d5c685043946a60f3821ea34f03d40af51a581de057a8a3c5c7228d468e06482c8a3430f440e0519f91de225a8cec129022e00828cdc113024600820e0c5cb038107662f381a7019207628c8c1a5232146660f38687043d465e1e5840ca31f06948c747dd821a215446587dc917b238c45e519591d221428c9c687043921fe477887e910f1f5c44c481791d6205a441c8a1110d1f1e3e38882a32317348c7c3cb038545262e69148a29b185c8a6884ea31b214447488b2a31707bc5f948cf919e1c5a8c4c25b058923b60f78fe8919f23b447788ce91a304b421b853a8f931f2446851878792101a8a7c379229d46161d582cca307027c0e1518183d207ac1db517f84b60a4a8bec39d058945ee1138ff6a2c70f5c8b151798f921f5407247ed90861f5e47587ec8f971f2c3eb5177877a2dba8bac0f703ad20ae475882aa2e7107c21085b2a2e313f42a3516f877e2aa28b6c25b079a0eda8b5c3cf22d304742005167860a0a4a8b2c1c3037e0f3c09a516386160d6a8b0c1250339457e32c8442914b23e41fc884b8f9a212a3dac7b5114a185a47ac7a511ea209e4698826904323bc410515d81de00828adc1a703b145662818534a2af21048aac8ef0fed454e47b87ff91421ffa8a8c8ef11d9453e1e38406a29b239c452514b91da23bc4205149834a028c8a3c3d1038545161ec83bf033e0b4c1fe808f109206d48a1c7cb0fe545063f688eb0fa107060d2811f038110060d281c087ff10041c183fea27f067c2dd83bf036517de0d085d507b6072a2fac5f70b0617d289ec36d07ae0ffa89dc6a5076216ca89cc47f099d) (ReplayFast.packedGroup 6 0x87430c820705630cb41588216a6730a041998200a66f09ec1db48078576100c4035335807247ba999c87d10d54cc632d8206a65f165c2b2532d879a45fa995c15301f14ca602c9274a64f194410252278a06489a992c5c9255d4c8e2d085fea6431d8429b531f80ae01e298ec65d040d4c6e3968698a633197410253178506081298ac03904014c4e2f19284a623178c2b0530f80b601e2986c5e70b0d4c2e02a8074a613047425ac3cf0b9a1002257c4af0b3612d2983c6c10e654c168f3847911a3165c2674525857e234228fc5250a3d4c0e40d87c4a60317c441c8898a5ff16842d484d4a5fb03e401052fb91661a4a97cd26f089d4bde14f86de8a5f14bc22252f58c461b12979d18d0d254bc61f6840ca5df1d8429852e58b4214ca8f4c48523d14b663eb913ea4d318e438286928233046407c51638056458a218c645086144ee01d8ff58c9e11023c9c79300f93ece01d8bef80b601ea3c9cff103220634972879324d244ec96c8fed0f0a0d0c7d98f911fea2fbc1928fe897df2fbc2a0877f1fed4b6601a92e125b14bb637491a8a5d70f2c20052e987da074a96cc19125b14b9e18980f8a5cb49a4971c05b25bf00d403c47939fde1e4c96f52e180b201e2471c8e3212241f41169086a5bf4b7c7f6845d1fd54b7e02d91c11fd611a47f952018572480296ec5e103a94b6e4588692a5b33f947f482311fe54b5e32a92aea5ab14bc8af52d380b64b3a968c05b23811e4e01d87930c9e46ec2be8ff0a59f00ec03c48eb912a134a3c9cfef0f26016c47547939fde1e4c4754db788fa021a6dacdb51b6e16ca3c9c03b2276116c91c861923761e4c0c88ff08f2715f40cb852f0f254b1e2f381d4a52b192c38d8698a27744ec01a92699fde460e7b680d11e75459633f845aa2c7121c8f4473f8f2e1cfc3ca513ba3de3fc247dc655088123be2d085a909a123ae7f984631fd91ab645d86ac91d317848ad48e78b8e06fa472c5a10a69238e471908b04524202471c231048641ea469c2b911a31a048d448cb8bbe4902457c5e722b522b6343845a8887106c22148ab834a459210fc1a7043d22a63ce913a9143106c963489f806a01d244ac6752531224e37c92949123106c9344451882a1142447c5c911a106ce0cf81b2839306840e441cd83420732446c5cd230507e60ee81f8836b067c0da41af833e06ba0d8c19f036110ce2098432909b0d948b141cf8342073a0e5c1a10395084e0ef82128f431e643d047a78f321e9a3d1c7990f45114e20a84528f4b1e643d24801909a20023fac84d0fe91f6642687d89077228441d483f9142227a3f4c8a10fd11f0641f87c09027225440947bd912a1ef242fc89510bd21ce469887290cb234c432481191a620423eac8d30fa9218e4728862905b2394416480f91ca203a41cc8eb10711eee47587ba81db23ac076403391d600ca438c8eb10e120f6477883c905f23bc417488b919623ea41bc8e3106d1406474850084b323a412c47b391ce1eca30bc8af0c2d2226456861690ef22ac30b486d9152185a2cac8930b2921ae446859490d3223c2ca483d9112165241dc8910b2920e644585948a0321dc280447790da11da41bc86908ed204e4358476872f20f41cb47db90720e5a3e2c83b072d1eee41b839684b3204c12c40ed8fb603b2019c7c50065000e3dd80028f671ecc00147bd8f7a000a3e0c7c10005482e0d2920aa4cb171c90e47df80ca1f7a91cc41d24c9485e0f29238a403079c90052038f36485a210c42124051ee620d87b8a30f0fac8c344a5883612928e4c41b23914b36031821c8a57019429551c78cf6471a8a3c1a5228d03e60d480f88e971e6c3a5426583d2099210cc1e7043106f60d281bc837f06940df41c5834a0712104c1e50411081e0f2820684070794101420583ca081221fc41b087d111620d84448d4b1e74352445b883a116a18cc1eb06311436210850c8403079410041d5834e07520edc1a703b5074e0d381d28883106c220443d883610f2965c06323554a76341929ca593018c93a527f80be49fa8ccc067233146d620d91b4a58f127c220421b8042189c10d52c582a20082961c057030a01ea8e8c18523a14b0639f8778852f12042d9429185220e7414b52bf8b36135295ec6e90e654aee3798692a57304bc00b80a4a56f10742a99264a56b165c2cd84d0894f195425347f38fe60e5c450883ca56722642f752b18b321582957c47909614ab602c807a843f079c10f81d2a55716a42b552a983ce1a1410c52a78bce4a9623c84ce8d9f173436751ab83ce46aa951c89910f723ac43d452d8fda0fda291c52d0a4510c62098430a447018c0f39222a543199c227529f81820082041c0830b6549f634f86c48abb157493e528180ca4a0228fc51f0b65132e26585b2a53b1074032855f08b5235e47488d70e9d4a6e2e485348887011422184410a5a135a8e7c5d3239d4a663918698917723a445d44d788f216ca269c4d30b46135a94bc6450a221d52464c8e311914a56136864309164a0a949c64f24ef14a493b483591de20d41cb5291814604c2947c64b0d3e1c6c364444d882a1132946c18d2515464e0f391928a7705fc03d45378a6e166429d528b806e01ea905c5cb037d21462d485a30ac1014e42888e900a6482a944c5a90ac1129e20d84a6a50f0a6436f432f866a)) (q (ReplayFast.packedGroup 6 0x9a401d89531a2a36ca4a9c03b047208844a9848b1c6647146e542dd8b3e16c40d581a9237212cc14d8039073e0ec414982dd195a08ac67a91a90cf6091468842dd84da0b7468ac48b12a70b6c59942dd999a08ac6e591a90cf60914719429b873e0ec4149945f05ba0e7c1d8829303520e9c0d5895304d20a6c16281e712ba008214dc2690535086e0f3821a853751744ab85b10352169c0d5829b03ce008467cc41d09b109a6134945b1a2909a6134826d1b790a6e67c829f0536377a67cc5b10b4e167c2d68d27053a34fa4abc1ab034e032a4a9c2dd073e0ec414985b103520e9c2cf81ab034e380467c8e051b5a254c13784b3083600840f382c51b82517415280cb1a550b761cf83b1052616c40d4859f03560b747008cf912ae36b44a984b10966106c01081e71b8218a4310822726d237f24a9cdad04de06a40d58953091651846f84957873e0ec4149945e85bb0e7c1d882931bb651941d38e37058638dc2d881a90b3e06ac715826d28ba0b74a2f8e5912ae00844aa8721096237424abc5b10b4e10744ab872109a1517e0d481ab28bd51966ed839f07620a4c71b85b10b3e13142588dd11c5733d4110822d19e64c9c6884dd1835206ac13689531c5612248dc8dd128c708847f75461883600843108440a8bf08140f2861f004151661ed83fa92a706a40d5895112a60082715ce2b091212146804e2b9a0e122c7154e719ce2088411b8cc09ce336a41158cba9cb3396411c822d1b5139666dd82211bad376e1cf83b1052638dc0d481ab1bb639c401081e51cb139c61cf83b1052638dc6ed94591cb308846de4e378b6206a42cf81ab03ce008420d861f0966517c68a8e37040a36f271bc41b1c6e187c340826912a6121c72c823926d239c2a2fc59f0b62106c259945f04d62572a2fc61f0836517c1368953091608146d9545f840a33caa2ec1a90356251c4a28020a8b709ac67954598c3e0812a2bc3390405515604a81b4a8a71adc35e8634a8a319543298530a89f20cc42246a38f3a1a8c2d953218b764e72096c12d264151360ad815d0041512e2e98799033e16ec41c54498836107c255544785ce01b40744c5d8ba2174c62e54458b76508aa21c5e502ae0752a20c5e502ae161aa1fc5bb284650f644385f0a87716eca119439910e17caa1bc7f70be950d62fa80e528671f64451543185ce50be03880e8a85b027c0e2542b8b52168c2b25429839a09e63fb85f084eb09e41c38274a82f15c4a0b5427a2a245541f493ff039a1b4405884d8a557178c95584d8a4bf1d9c09d925ea84b13cc9425423878a023c0da54218ba61754584511188f212ca78cd1111e321184891541f88ba11ac77a541989fa145a84dc11d0685420e1de82d328313b4e769909b0466420a165c5e308ae1362163c2cb074a0b1aa0ec5e302a615dc2b2541b823e482a9fdc3cf27f550661298276a82f047c29954158b8e45aaa09c33d0ebe4d9aa08c50b01f1503e1f58300a81b115c920540b806e01e2a04c3eb280f0dfc9f65405859e4ec2a01c3c706f2102aa00c05f042d4ffe1f485db0f494ff62408086a7f704740de53f98cae08122a8c6250aa14ea63a2850ca35b0b5c9d440f18e8e03c2414c0b123590ab641482aca7ef0fac9fac37b08154fce32b820290531ffc41453f1841a0a9a9f7c57f0c094e162e19384a7db0f2c20553eb87d60bec20653e988f212aa9f3c5dd0c054f963de8888a7c71afc35c8634a7c30f743d143f986e20fe29efc57f27bb13d430245479106151a9edc2fd00fd4f6636b87a4a7af19548dd48f391e61e8a9eac1250a694f4e2e39147080200f404b810f00414f4641987faa79f196422053cd8d0208629e5c5df0bff13d42ff53c9a2a21e929e3c50701f14f1611290a2a7870dfc20353c186fe102a9dfc657040d4ef608e8340a7770f249c9c2f727254ee62818562a76f115431a53b5841a0d629d9c2fd27630dfc03f53af8bba15d430053ad8aea47929d5c12506814ea636b88cea70318749c053a78b8e15fc9d2c5df0c014e8e2e39258a7430dec03f48cf919e1e923e2c30b041a1f1441382a895c30f9c1f48ae0a73f02240f6828ca73b04040d9539b87560a3a9ccc3a5051d4e5e0958400a72b17742b98600a7270fac206539187d60b229c7c5c725d54e363b887a2a7170c2c41a53858bba4e129c1d38309194e262bc93878b8618029c2c56d0c014e0e43987f09107220c47b48fb8a6a14c402288faa70318ac362537f808608029bec65104054dee2e3918ea6f3080c1008619000a46a29bbc5c70385478604980bb05aa07348f093758faa1ff29b9c65126e300e4102536f807a04dc0d281b90b65110e3278442a2bb01748ae40f181e20c629b6c2ad104e1f129afc4e726bd10c62888430a6d71974450452580be14929b4c7210d314d9e01f8204a6cb196c10153638cea1a629b0c64f0d314d7e029842ea6bb19749a5534380864d0a9adc5e522b51d0e3a18318a6b3010c32d833b040d4d5e4408542a6ab010421f53538cba011c22242658c3609941db53518b6603cc286534f81de0cdc09a534d8672081a9a5c04723754d2625b854f8a9e15242d953478a521ee29a2c64f11414b5602292d491430104450486990e621a2265c4c909954d0e3289341866e081a99fc649085d4cf623d86a4a67719e434c5339a672) (q (ReplayFast.packedGroup 6 0x36c66e282251b61375e6b8823f1b2536ee7228dd7044a36ea722c233047e36a270ece1d0466371271eccc1044e32ea71bc247045e375a6c7c7291b1d38ce0d581a7056e032a717c28901490a2e32b828b0409363e33d88b8974b38cc7178d750cf62e9467ac72911712e967178d7500b2363c6bc826919ea2e92717cd8f1afa08a41118e2e9c67363c6be8d93047a090c717cd711c2635e2715c77d0ac9363e03e81911b1d33d61458cf49c2700e47024e0f8c461b1a702c28527f1380632d934c9be31e2c1a04de98ca24c6a4a2c89509b1245e48b808f128933f632c8cfc9bbf0ec41cf81a50356029c055803f051d113e230844e9bb7234c26a4dd18b6206942cf81ab0156029402084aa9b9702c42684b73856e017c4698b729b6b0cdc29a4d838bb607325b9c5b10b4e372a38ec5b10b4e1c745b98d830e5636d415b8dcba332133a6dec693231a458a6dacb731b061ca40d581a71b66364c6ba8cb700aa032c17c8cf5044e35c26d9cd93046635d26c1cb730e3a360a6cdce0f045637a26c5ce050456377a6c3d15707f5360e13480610b62169c267826900be015465b872719d92dce5b9872b1af234840678cee9a9f210c1fb4d019036211a5b9cb730e3b340438d871d0e3e09a42d885a71a9e32dc8f58cec9a9f16c42d391ec9a031c7c38d826900be01546804cf3835206949384ced99da37041228dd699db08ac1198dfc976b2ed462482d91b8232b61068c2496e716c42d384d492bf09046e249578026005433a8d4e895309a46bc8cef019e03646908055196d0a6e32a803b16e509a614d84a9007209a46768d78895309a46bc822d095208746ba495392a6360a134cd9312be09a42d883b10b4e0e9c32587270d3219d433d8679058a255c26c495f92be32b4340821c99db08e46b84cad995a0a6c4af81e71af206a40d58cf31caa33b420e8021007208e47f74cf38536257c0f385b10352169c0d58cf30072361a679cd79195a33ca6c3c0211aa310742674cf381ba33cc11c8d10995b49d44af4ba59ae208d46be4ba3806e065a4afc29b1af20ec41cf83a70b3e362c6a8828d1b3632b41628ced1cb24b449f3840d12be0b9459f8b390f5a368a4afc5b10b3e257c5d18ba71b9613742568ba4995b32b46da8d869b3735446bc8e591b6635e46ba829d1b35361e2668d86995b35e41d8839f1aa20a3413485b10b4e36f4310862f09aa32b472c4dbd853636f46e5c1a90356106c01d80209b7b35e41d8839f1aa20a3413485b10b4e167c2568e59251e13526dac4471aa235e46768e591b6709a434f839f07623544146864b1959356e31786cc9aa3362c0d581a9237216c42cf84ad03ca0a6c01c80211aa233bc0d581a903ca00e401091b91b06121c22e898c9aa310746c34d0787620e9c0d581a7019613341624cf58072517a656c71b0d8d0a6e6838d7919ea0a6c6564d4f8c960eb42d6869f0c6a1e1c3c0874a9a2b1c6c3624d019a0235e466e822b1bad341e6808d931a2a341c2d885a71a9e19e426c4d4f968609a268ac39f0762345414682690e4e341c1d391c7058a255a6a4c64b25ea1a626a3cd8308c2361a69fc5b10b4e1362695c237048236c268ac2690c961c9c36386230d31341e134869f0e3a341c68a864b0d8d346e72284611c5d34566808d929a0f34046c9867504d21c741cf83b1051a195c34c4d019af2091465b4cfd8a4e10f267ac0df01b2341a676c5b10b4e133a668c045247933360d481a70aaa0582638c65516e712742204b438e4e22e63258698895306a40d584a8914f1e7c63848938c461b32336c1a9034e05a2134c2691af10b7652f809116d509a66cb82691b1d0a6e06e8cd484d30e7c1d8829305360b744498cb704d200ec6c1859f0b6200ec2598037007209b424588a71a8e19b46aa870d16ee08846a4868125d919b6245859f0b6212cc1cf83ad097e2dac6a8845f1ab61e141a2878b0cd9229e45c84bf16d6229c4a9cd8708be364a45cc8a70072396429291e2914f00ec01c80370f0a0694530839f0b3e0eb42d683450a722d040848b7284d332b401d8039006e09a467982391a22229c3c28d0c914f33b46798d01073e167c1d685ad1a360d1429c8b429127036467746f9846e36ea336c59f0b6212cc5bc848b1c2638f46a7832516910b7614d800b001a0e7c1d882930b62169c1d3859f0b5a22a416e82c50cda08dc122824111260eb42d68cf31a2233f4328867b23561be2449c0d90cd91be631a94570e9519b61d883a705ba0b142cf85a70b6216b4454829b001600341d6866d0df2108c4a98239046a3374664867b0c9e46ac31a87870e951be63368cad05ba366c37c869b0532333444988b9118a229c668466d853600ec6cd866d12a608d470992731c5d19b61d883a705ba0a6c01c82690b3e16c401b86f90d360b1414c839f0526169c2d68cf519e6224c45c88c501ba1b7c7f7866d233e36d267ac6f9073e167c1d685ad047208d467a848b1a2233b467e878724e6346c29a8345168714441938b4299eb190c34d86b11172231436f8661043933461d883a7195a334406e919f19a9254e4a98047007632ea4a9cccd007236ca16ec2dd12a633d468a4d278baa50a268accbb1ce209148d4867b1b7533d64a982dd1ce208dc11c91a90cf633724a9ccef0b3e16c414d803b09660e7c1d8829305ba) (ReplayFast.packedGroup 6 0x529608a81270041528e09d835ca9431fb41fe549fa2ae0ff2a4ec3431c5e14da915c3cf2455526e8ab81cca93301b475f5497a89a161a948c03d25215256839906b0de641baa49c3ab073a0cfaa48c0bd004133e620f8cf8a91f161c8ba8164a91b0c543a54dd79bae10c2a45c33f0682010c102548986d6403a3f4c7e910911a9623f86a4a90f0c4c01054858ebe1e3a1a7c3cd22da460418a863483930a9c1a781c8a90717340e2548181120712a3fc115004151f61629475059137462cf85b11ba212c2a3dd0511fde089c8015473880251cc0e1547985be0ba459c5477807e4c9aa35c3d928d551d602f821ca8e700f405454718386100401e9224a8df1fb41ff546d841a3dba8f1d1e31e7e40440688f70a8d70f5c5ce546981b63cfaa33c315076d320e05d81cc95732ae41c68c829aa34cfc1a2410d883e3542000c001021951561e694549b0f361c8ef5337a2ae0fda196c3cd065a4cdaa32c01702c9518606d8ec6a8bf3ac47fd945d80b2085aa2dc3032039515e183901ca8ab0a3ca0ec32d076d505e09581c4a7f30cb414a4ddb8b96376a99ec25f26794f662ec81cca7ab0f440518292a7a70c1480e53bd817605040e45317807e4c5a722c3cf1c894e760a685d903954e6e2d484aaa72f0f3409580a303894e360928536a6c30be4807535f849207b41a180fb02f94d361bb83fea67f0eac14a433186620a5298cc291052a096c18252ed81f60c241a052d78dc21b9431a52bb8112038294ac3cf08014a3e2f184d4a4e30f3417c81fd04b60a3a90bc093288d1b9e37186e70c6947861f291e0a35b0f9c8d6520d89da4d7a8e7c799239d1b3e00386cea3db0f9c9ec4d8b88f2362a8f5c5d122e12e963318ba4889f012422751d78a1650728e2c503282d46361e793bc9ce30f0c9ce45018c9e4c6a07ac0f502c9068e20c850081db068c076425983c2096241bc417106d11de20b84769027105c4094dfd878a37f26e0c5db1b8136e61f18db89b67177c6d94d358bbe34d2664c5c519913966018933e999b01946664e558cf24d82218c02f086139162e593969c7b1944103445180a2114271bc3ed11d122360d2888c9c670f2c0e04d9b8bce366a297c6590a5d38be0239318915b019c4564e25808e485a707c3e922aa45447074e1d87da5102707c5db1b82072c3b3813b0ac9382e2dc84e30be537f62e094549bf3170429694549bdb17842bd86009bcb46d4253828c9bb710040e180812339371609481c49b830fa43d14db98bae4e326d9c47909e213522fec5c509ee17f26d8c3bd05d20fda6d6c5bf284536a62ed915522a2072c1a687a2871b17041c64d9b87de03240ed4d938f5a363e2e985f09b174b5c2564d3f87a24f4a69cc1410bed343e2e885bb0be134366878d0d0b6534d62e284f10bf91e868eb81ca86a345443d287a10b220d4441a4d2b86d60ffa692c1cd26ea039a68dc5d90286072a683c5d50f321ea42f991cf112e1b448aa84930162073267ac5f119db47343d14cdd8ec24f5266cc3cd27360cfa664c47909e212c2662c4e701c90d7e1af84d49977011429193d6976b13cc957438d812206d21afd22900c2133a1aec35f071a0d7236ec69b0db914be022852e974b18e495d4b73a5a2178c32785692276135e2e4850309ad257e2e48479244d19b603285550cd9255e02e81689173018468346f9802a483235cc63d085d169e24e91b48953365c2d386b91b8a1be4145826919da017c25446f98df237f411f8dac8df3091437c44a99b8a1ae4254824501a634e2254c6b91bfa08fc6d6828b09511ae635c8677252a2dcc1458269174a32dc4ab88b900be019c69f49578f021ae65b9828b04d22e9465b86b91c1609041158e251bca255c33d8cba8d731ae45b9864b051609a40028207174a32dc33d88b906724d0c33a8d8b07620e9c16286790b3e16b43c5837b0a6a4f5c6cd8d1b0f3e2ed235ccb73051609a400293270c96081c00a81e5075a16b44af83390d7132ee1d883a700be0b2410c495f8c962dcc1458269000a081c00a8ba5196e07941d883a7075a16b445c805f04320b2434f86350eb61d2a45cc8b912be370245cc22b045e37b235cc74b0c6a1ae445c428b807e0a2a5b9cba516e6331465d8ba5046a33243c58cd896e72dcc6d68d2b0f1636e25b9c23b046e37b43c58df88b4f365c5b985a71b1e33746b882251ae9337632582850e52383c67a45a7974a169c66c4cc1808e38125b9cd970b4e2e945b98db319b12dce6cb8b730b4e381401f8ba51982336466e8d349a23236c3aa4cdd819a34325b9cb731b89330602f8e3296e72e946dd8b731982001402f8d25019a38bc6884cc1974a36ec5b981a51c66349406680d51a22395414484a301552dce11f8d708b4f2e941cf83ad1b2638746d486571c0a0a14021820306821e146608b730b4d33066d88cdd198208c466445a78b62364c6d48e05000a169c6ed4e1d9b262e9470e878b1c6d38762d8859f1c0a0a1401f8047095a387271bc5b10b4e36ec5b98ddb0b4e16c48f58dba9c5f06940d58e2e9c3b1c743654cf3808a33ca6ddcdbb1c7a33726ebc7bf252d36a66d48dc49a4b34e411f8d249b8b2e9465b4d93974a32dc3958da90cae3814142804304060c1c1bd839f075a0d043c28d7d048e364a6d8ce371c3936a66eb878b1b1e36c411d822f1b51)))) (q (q (ReplayFast.packedGroup 6 0x29041bb806d17960f6416f89c3137e2104423884522aa208441787d510221f949de82572a1609341248ca10c7e179463d868d2a0202c405c80b506220aa41ca835706b204fc3b586170f8200b40be43118d1a18fc4e189bf0da21e7ca1293b5191a0c4427087b529fe03a2a80c82107b25402a51d519072a0a9c15480b10f3e528c0ed551986ae0d6409d879f03b602c41574f0d94ca29041bb806d17960b7c1ff8841108e45444088ca9293a30dc6dc8ca118f601f4786551782820d6aa0bc4e101cd3c562e594169e1b093477191990432085ca848f150c3200142b7845f23763c32a7dd3cd29f554562ed91dea5b71ed496d425784ae1b641545513a5524f348cc82172802018c9555511800a085aa87c0a30b9a4aba9afc20d26bd54364778562aa134aa48cc821700c6159aa7dd1992802134aa2aced5044e3caa4edc2ef14ca32a4a2a91d307ba276c420915529f6290461b81d9164a176c0a081caa9f751548e993d2a8ab32a41ee8a6529f6096c17c8d7b1af229045628c37077e0db480783f710861f5c1c68c8d0d8201b499694551d6202841f792c3164a05047da550799062c92a7dd4fb06c632a41ee8a65079a29044e089c5158a2f2c61b83bf07ee2104421884722aa20bc3eb87d510224ef41c68c8d0d825274036824903da542c65085e52a0e0e9414a808901360284070944d2a11542e0a3877106b9542605881d4aa0f20bc410915b0b0e02c409d9505854e540e1ca8356a9ff200c8fa54e7a9ce0592a7dca6529e601f47598a2b80da01c451553bd94822f2c59293bd186d53ce1bb8a40a9cf0c4c077833c93b70ffc1fe83bf13b553961b68c3693b7276c1b68a92a9c30c4c19f549da9ce30da8d1c07d1d8d0ab636b82aca2d32b5c6418b38a1ff15dc3cb50c78dd2468a85ec7671b813e1e1d18313246a456a35ac6d129c91ace29681ae8c131ad430486b294cb30dc6548a65217a2e2417483cf023a53ec1be89c513820f748b4836b1b622104421884722aa454440b87d5218e474c7c3875f0eb61b9c0ec8b250bb6360c0e580b102760534a7f8ca101d215dc2f184db09aa134c23f942b0d0618d2863cc371b7232842bb949d164a176c6e081cb0ece04ec1aa85670332464c02d94e0a17b0bbc5328ca9217a474c86350c98aee5272863c11d079e520c64690bd194e139c61b837d06d613e487f50bd986e0df408e94c3079e520c64689c5138253cc1b5916904b60be4863918d067a1d849a98c9b217a109463d50c787460c5437390c7058a51f43cf8685219145a661b836b07ba2f2ca739169164a320c05d87fd22aa209c42082a7070e0fda8b4c3cf22d23ff42cb9401042e05540ea54f3986e0f74695884122aa45446dc8ca10aee527459285db1b82320c6c193ff03961d9c5e580b10da204ec2b382f923260b1aa4ec157032d3e1e5c4837d068607b471782750d4e3e1c9938c7b007e53b4a188c8d09b612ba7c3c7970f1e15dc3b38c7b194250c42eb84db0f4e1b443974a659f0e32a461b8ac507ba52745628b8905d20efca7987d710860dac532549d97120df41b58db110861f5c6d68c9b0ec215f4a4e54fd8ec204941a154f79b5a326aa44c08f033e522413881ed067a0d0c1848761106a326c3f58daca913067c40a881d106a450c1848dad06821d8464d4f879f0e0df456283bf19520f7461b9489194e474c17a83fd108245446dc8ca1299e2c946d4902ea9130bbc7c382f906fa522461b4f8797960b7c5628ca907ba3e1c61b83bf29ed3e1e61b8bcb05be2b141df8ca907ba53d45e5837d158a0efc6548841108645443eb94fd194e474c8f685831f0e06d2a7ec3bf10861f5c1c68c8d108e204461b8bcb05be0df43609503036a16fc64d876129fe53f2a81c847102221044108c3717960b7c1ee808929ce0dac7c3933f03da09240669501855e1e7ca56533f879a4cfc19e54ff80e231ea7c3cc3706d6539ca7f8f87019a3c02a7fcc3729ce0daca2e90aca9fb0d0c0f694e706d60922a7dc089012607142e68c8ca9f3054491a54f7a9e61f5c42194f586d60fdaa79c0fb024a06cc2df8c9aa9e313b463d54ef88f24d74259426384c61a92a76c4e128611abe45d86aea10734048414f879f0e500485641c9a2aa02ec0e4858f03995286a50838ca9d70e9414a4a6587ee36c41df8a64a9d30efc1c654e7841a2f2aa72c0b128495206a4080e8a9c7015402e8194a9c34b7c7aa54dfa326159aa6ed153039553462f386e929a1536e2cc85a9096553663eb82e929a5535e0928313278d53560f68342a9a7210c1fe54d181925092a43c1eb290d20a69ff88291b05533e0ab8d9aa99b16d48b541c98342455441081c91069532e2f194249907176c641435186a20aa2962c1552589532602a8078a98f209c15754838146520aa62c13b01f601ac0c954b9811252e2a61c1fd0ebe0d0a8bcd1790ff9530617f8734a78f05449e35235818a48d2a5fc14d0bb20fdc8ab81caa95b20bc410820d06d652b298fc19d263e065aa5ec5710a06496aa5dc3e5039952e61e7811d29054a7e063929ea2db06a4189916ca96f0a9c1ca8360a923030ca48542d824e50b2a5acf7f2802427a9ecc0bb07ca4f62a59cf7328023ff2a58c20d1ff952be40d87f0a95b4ed41ca82a683f707ec90d54aba452001491254a98e76375aa53c0632351) (q (ReplayFast.packedGroup 6 0x49c61e287eb102a06bc9858270a1ff0f1419f834103da03ec938458984a609c20e4c02921fe2f2c2c4958503920fb401483c7060210220e4c253011e0f14ac48b25186e329c05d83e5039253c29afc56f22b149c6ac381ae8b130f1c5e5927107da10241678ab900522e24a7c8c3714820f1412983df00da4d7ca1181af0b1203eca44535f86de1fc43f788110fca4d7a985c0fb29a949c61e38ab90052102c1d18c37067e0d04a45820d0086186434b957b043249c49858f6ea46f010491b558d86de01b40ba50ff98c20f1c55c802908160e8c19f948b0c3a1864328948521fe1de255ccab91589539652094e518c13da69148005246d2ae67b4802917122f2c16a958d15720c0c8e9901cab1b32a404783c51e9a1d84a7b4f4d87ce094c16a87eb0fe220843ea881b054e03841128270957332a40588f692b2e2f2c05d8b250bce456c1cc83a3258e1d8455c81e5001602bc19e4ab98ec202c40148b89179602ec59285e722b60f541d492c7034e0b5404783c52b1a2ae47a687d710860ff4630558d8bce13ccac7841d24813d363b080ab0b9e45ccac68f4d054a1e7c79e92231e9d565e5328c60ab2b0fb48ad55938b9212aaac8c4ed01d1563e2f3958d284922be1f688aeab1b1d7c3ad92d6aa0f179ca124f699ed20fb4abe4f6997963da4abb95852a0e2b1416a808f14822c9403680bb01c122be05888ae95730f146d68ab8ab17450c47b54f18f9e53c4072558985c60b545c35587a95e09c2ac2c0291711560611e90a29ed30f1caa88f68aaef0f941f38b269ed30f1c7b4840aa9f32e240478ac4a9671cac89c546d9db23b2411e8ede9ed355dc1e383a3067a04847b480b128022f2c61b820d296653249b04f69ab022f2c61b946d042e4aa47b994f91ed1541e3e791552a0e32a2ac1c2530fe55606abd8bcaaaef00a41e3865b040a0cec0048005007255dc2055271a4e2409ca5982331d6555fe2d5859d0a6555f61e3840aaaf702ec592557984a6206c138557787da55caabad2711d663ff41199026aae706740c9857702d155c616d82e7167155be3ea80e88a2f21ec28b556d8d0a1e3aab5c7ed07f555a627c9056aacf13f43d0c5d90f41558e2df9562a78b48a4002921a98bf0bbc1798c5e89ff00d427f508ba32613620aac155258d41ee83d908b278a3bbaaaac0b101c941eeaaa8233047e41ea45ac8bd116955962df83bf2ac7040c0d95561844e3ff2aafc05500b20b0aaaec6ed043a0b0aaadc0cd1dc9556617782db174d4e669cc8408aaaf01b4a9755559d96089c76b5353888a4d4c020828caaa7003400f8130aaa30fb4205554f8d021bbaaa6c20d2965552e0078216aa9302440d84bc985b60bcc5e455478b46551604b8086aa870904122822b215555060a18e9caa7f48d4963553d8d8254ee2798734a91b14243ba875b291954e69f186a50c6954de05d946c9d571dc40a38eaaa9bb0fa42ed94dd27fd0d2e806834b205d54d62ce9294aa674b34a3a81d29e5715dc2b34ef188be3c3a05cc3e901713b8e7718ef1045a3caaa98c4251d6954be16d820d1dad54b62f39528aa57051c7e355298b0e01748ad5527879a049c04e81bcaa4b01d444f80370379548e8a88db883af069c0eb81d2aa4348d40e9551f9bde332c1218cdeaa3b165c2cd84d89bdf331c6f782471bfd546e23c84d8aa3302149148292aa17178c2675455a8aa3b8aa80c06d041a3aba9cbc5cb272d1f9e3ea87e6a9ff389c73d824719d153e61a68f7aa98f015403c8007019530d661a8b9c987317641f48db9029a537261acc3515f230e40a2c3e502894d869b0823b045e3f929b0ceaf04463ab2938d271046208bc75e5271a00e091c757520d905e1faa8fac06d1f0147ce2bb9508a15b42b4771823b2109454e2f3858729f2456a863c23d1fc93e06106836f1db13da602f80631ed13c362bb819a8f67015c0b24029805231841bd802918c201fc3d98b25186e0f840148c61059e0bdc17e8bcb293a329c65489db8176320c36b94c70ff926fe03188d28173096c161918901621b4405c8d82904b00240b247b380521ecc630480380b208723d9c3ed079a102a36dd3d106c11a367ac8eed019a3e0227fc00f014d051636b8c830173454c9ff402987e600a405c91d307e6299465382f502890c463248031241905161828a4100da52740a240b987e600a48e983f314ca29041bb8029194e0bd41ff88450fca21048aa806d186e32a4a8a8b250172366a12bc82f0fc509362118514828b3bc4a2e90a4827f175c8f6402994ca290401482ef06ee290403682f9186e4d840768b251d6205047da9261258503b617c825b01d903f635f927081db0fbc863402994ca276c0148f0c817304ec0bd402997960b7c1ec8a4106ee32a4133831b293a30dc18883f7070e0e1401493bd164a02d63fe80bb104e0a9a014ca4100da0e544058249049a1f3c4e189bf04ce0c6c05c882510660d5c09f814518f603f405a802901d2136c2708c8d014603b2014d1f5005247ca07ec0e101ce022426d84e1191a03b62e686c1255d02e6520806d072a202c124824d0c7e1f3c4e189bf079a099c18d8257054e0aa405880b9016a1b443cf86db0bce50949da8c8d106231ec27080e9011247d40148f151006326c3da87b309fe04fc07e80ec872b208441782a90f3e0d62188cc37293a) (ReplayFast.packedGroup 6 0x585240ec70f171207bc01494f910333d449248ff88e1f00a460395c9194e474c5c3963b07d61c3c5c4480f87c6176c0a087ca8e1f501c0148a41145607bc506870f0112024c8c88c8c8f972ce40e5470fabba09d440c881d101e1f2c127870f288d57763818709049e5774a23563b860258744ed55c98052301c0148ac517123184a7c8c3703de0c2c1b395c906fe58e67a092491fd157261e195c8ac6f02c4b0d56358bc6383ab19c09f037d58c61dd83bd168958be0ec8b24abf757ec603406988ae01a2b16c5090b6558ae3ba85090ac158a63ba877727c5589e2e5922682ab48d40aa8020ac4b142c07c83af0b6547de34191f6ac471094289562189c203a2a8bc7fb1066545ab0fc25307821eeab0ec3cb25e14f5636093d4aa2f0c2c1b49516ac3713e49475619800e005c09a5617813a0712b0ac6cb20de32345c486ab194d0d6618583d72b9e513c1ac5613993630dc4af9604abab0d94aea56118df64052b07c029180d583632b86c4ac17006400980ca86b70da41ad538b87be4e2aae1c3c30202570c73856098da20aaa3a4c7490a160c62ad1c3e92b450cae185832aac0f1ba43985605964a4e7465052bf8b2e4afa90fc3e32ae21dc40a3921ea5831e549608796ac07005c00480a6905345548a88828ac030e3464655ff86d20ca2662c2e319890ab617182acaae3175cab854a1877e5282afec739098a1cc246bc8d7116557ee1b28c36abf313cc98353c387da4f0aafbc035014d57d630c86eeabe7051c08355cdab9a2102426c771109957c60a18178abdb45548a880b527fe02c4af655ef806a0662af6c6d105990ab61f282acabd719e431a55e989b61a9ca6055e7a2a247b2af2c5e70732456a981d30304e151e6a3c87eea57300f495c47c187ae36c2083c3e30ee2487c6dc40ff81fe041c3e055e384b645fcaf0c28f2bbf00fc71e52038eb2480aaeec80f0fa557368aa80b4855f023cae642ab855e0e3c15555db8ca20a42aead5d5109954ee374953aabb319eca3a55d7a76a5756a2783f6aba71d743cb55d1878616fc08481b2ab9f0f5c1fd55cd83de3d5c924908690530fa4414539d87c24e72ae5c1510631572652081012b8606baae3c6770ef157163eb81b2a63b011c98e55c38fde20b419453d1829a17641ad93d10395570617d920e942f20b43fd4a0d941a2f641ba8a16941b0dbc1b38a0cab7f0024008807497931d7431a49db979632a41f38bc9179652746548b2513b6329aadec293051e56ee01f9330ab73006400580a6aac3558481355b7aa2a56d693c8dfc8eaf0354758475382063a62305c7570c161d4aaadc3bd04e53dfe7ab955b1efd2096ad88825015156ce0028130815f02bcabd55b1801e001405455af803600340524da99b521faaad6c5db07d2072a6c1c3e91b5102d61f48d82805302d40ec8028ab5701bc0734a6587de2992ad4c5c9096616a429c557d879e5692532d5250186015c0e94029aafa31845328a41164a0f6c0148b8905d20ef461b836d07ee21048aa95151951569eabd8039067955f61bd80b507d655f2ad2c11d26ce4feaad1c3fb22ae5452845d08b05995686365906eab3f1ba4a12559d99d21c0c670559b84c202646db559987ae0fdaa86c5e32a19565e36880b1058d563e3f287faaadb1a54ab6558b83d2079c162558988fe489aac2d3d106ad55ee19e93bd040955de32b86c6aae31dc43d3555dab161e92a8dc6eb0dda18d2a82d1512a0a1b449ff55058f320f840d0915522a2360c1a980b1106a094416454f38192366ca798063058553de2e4935e86a70f8c2ed8dc106a6072aa33c79b28cd2e1e17382f3170d53ceaae82c8a36f17248db54d59d7a3abc1138eaca8bf3cf47a482331d1527fe03689fe816b02d4014957129aa0bfc515949d28bd53c60368a16816b0dec05a5083a106523aa16c5cd079e50b2a6ac37d0169528e28585b2a91f0ef41fe54898a9e178ca8d547f8ff651e63f28178a82739141e781a50b9a4c2444686cf28fe4a529dbc4d509a611fc9db522b8ec248aa572c7610b962b929b3d3bd26ce0cf29dec33d0cb60d028b4c7670ad502d605a802915f245a453294f324e30bfc8075169816a31827c3c5e71f0d2f361e78127068600fc0de4b9d80ca05925b1c9f319052be6a3c8b63174d0ab605d82ac95cb04ac9af42ad855a320a4f9c7ff072d072619f8657291502d60e492712826290405a81c9079e5544014840b15ca0e8ca458af90c3208341b782191ff902d65ce81c9079e5544abb89f304a649c4a0980292ae202d25cec1c924e2504c5208bcd0bb607241e7806d08160e8c1a08b9d01f605048ef836f16731fec3f2817493e700a40e483cf2aa249c4a0989f32ae200a459c8ad707ca2e2c8b487fb10661ff441380bb277a2d5aa09d18d0746500a938c1c9079e55445e59585005249c412982d52aee02d29dec141041a0dbca8240b5964a4ef4a4e80b4a4e30f3c08e93fb28060e8ca0950ffa6ea03825b1c2df05aa2d8a7a6c0ab1e952ae6a57827683930724562435187ce20841a8430987ce208441794a283932ae401494f9039251e45e583f314ca0f641df8ca900522e24129927122aa067c3cc8c83106a2c9418481a70bce43fc1cc83a122b654a40588f4d284637f4a7b85b5191a257c23c948ea64b13cc99241c983923182985c05d02bd))) (q (ReplayFast.packedGroup 6 0x47641ff56c1802e00240544f4589163d12b5fc0f3026107ee1e6828f03f60a4ab5ed07b20fa37fc66382331b85547e1ee91ce9bdf547c6f756bb883a5ae62d285af099d483e1e3920ead6f16ec55456b589ca13ac5524f15879e3c5208cc50702315ace037817aad4311b4887551faa3e09041228e1ead3f5a84b4f5543a94a1002851d54321455abe1df81b4a24f5abc88a8461224d5ac622f8f10ad5f119c236910a989716e42db8c4aac8b0bbcb2256ada1863bb411d9088ad57195c36656a9a0a2400c1198eb8ad4f129ca3456a59d6240541198ffaacfb13acb3e532b8d4e12a2535c50b265529765358a5d05be2962535c2e905aa29aab51d1b5087a1ee432c8342ad4308ac12290b2ad3f3b741168f1eaccf599c21f569d8c9e46ea479c5b718ad0d861f188f306c15a6e8ab948ead3316ec2dc85b715592b7e0238ade9d1f3a3c77280dd1ded5a5e7488f1b09163c1267ac5d319e9599e1e78127008206f2a34d66728d1550eaa19697045a090c76c5697aa863b7c1148efaad2b5a5476e82211d9d5a5611b822b20fd5a4e2e684aaa447488c2b0569187ae476a524c09114915a3e220800b0c69046618981189ab718846ad532b86264caa449c61911255a3601d8440ad0746d4b41565d866e5972b45c75701a6035c75c56898b7616e45595561aac23fa2b43d013046a3fc2b42ce2f2d0714cc19d8530ad03001c00280caacff1394620567d89ca31bab3dc153032d59e62dd85b7157959de3eb8dfcaceb137458756738caa10f2b38c0d3019e3a2ab37cddf04d159b61df83bd14cd3dc67b8966d1e8a033475c566d81a20354745566b80b651b601c8078a83b1fdc0e54f719eea3ccc06d8e948eaf3dc43ab901084f3175413c81caa123024c0478a50a10300e4a64507d86665072766d08120fa3b34113823f28d941f68408247046251b2766cecd046641f2840d0812122088c11d946ca12342ac1128efaa1034244840822f1da159a60908111246935466a89669044e08fc76e56699d9e08cc83f4d51a12a3c7c11290b295bf0f3402080451aa12b365668adeaccf599c7a280d91d71599e06e80df1d1551a680894691d61428eb33909f2146091c76b5667acce3bbc1188ee4accf08cc11790c4accb116c312850cacc7088c7f3566181222972b2fc5b91631594e1779652acbb46d419c8536acb716e46275659a00a40941189058acaf13ac6375655907e17ca56fcacf05aa2b7ab29c2db05ce2cc2b28c6c109e6543ab27c20d214d593602e80550331592e2728b78959b0ba416f8accac9317541ed96478be61fdc0e6564585ce2b3ab21c3e51a4d59061ec948f15b558fe27584e5175d4ed61ef93b4ac7b16e42db8c84a85317541ed9428ac7716a426c552f80e254ba7d4cfcd1dda05b47d45633907e17d27c2c06f09d611c22a1c5d10a853d767c28ef9019a3d72a32c00f28c95856ae89279273904de0088005026d073e2ec814d039d2f263ac8bc8ac2737f43f6948e964f0f741ed8b26ac1f3fa49be9026ac170b4412982a8ac0b38bc9f99249095d285e2be919b0339203e1858101142e5774112880e942f0c2c1e181012a2a285c19455dd87d20504aee5601828651fc68d55ddab0a5452aeac30b2c3d5726924937f037956a608f81c4aa2f0f84a8b51c58b964712ac6c5cb03855206b0594810c69255ea418956a617520c9855571813a046c0de554d87ae5752a7ccf3f1d6203347b854f180e23bb23d9d5bf0f65525e01c8074a907005c00880caa9031be400d80ca8e8f1d1c18c540f86164f461f093d0a757076418146538ca61d9290fc5cd023658ca452c8a51b71320e3b093aa98bf056402a819a94571794a4b49ff87a2520a208c0bb06ce5532184cca90052301c208830913fe28ac90f8c8318be31841ee83bb07fa21048aa9151229230dc592940f2c09320e62f8c82a81f176c0e58dc1016a4ffc2bb939f82761d9c05886d12856586a90fc9ff18be0c2490f8da318c20f741dd83fd1082210c3eb939f2c022b129cfcac522aa3694ae89612a61b08cc8524dc58b960f4404e8dc494570c2403e8a2b1d8d487e4ff8c5f0612320e80e81d9060930d61f693c093ff10441e4830913fe4eec1bf9551205e0d9c61a49ff88224eec653830913fe320c76349ff93fe53c436b820d20e64f348064c83a8ba527480649db87da4c32184cca70612474a3f1c3e32ae10c2620883c906121f8cb0e8b2513b630dc17983eb06ce501c5208a2b2a2a203c3fe80fb020a1f54a418c9b191a172c2739480861310441e482f706120dfcaa889da970f02ec692430988220bdc16787e31796290451586d706ea30dc4ed949d06160fb490f9149194232342f284e722b60c2405887cf01cd202e1f38c828fc70bcc2088ac50fc630dc1b38b87186e0d9c17983c9148228ac080880f164a0fb4405825b29e5202e0808c3707c60d9c18583c3033e1e645e5949d0dae1f1490f82511942179418487eb101606bc9cf82488fc72b14179841107920bdc5e586d713b630dca4e83ed06160d9c205837f1482040490f8ca10bca161c184813b0fc656325c3c37f201d2ce61b394b08e1f179493544118e1e2e1c20883f328ad28369b293f3249238949bf95a888231044387c70f2c1d20760f78ff89033503c205470f8e1e20746308b89005207bc40c80892322) (q (ReplayFast.packedGroup 6 0x446a66cc8c11f5a137c31b8ba3059e192c328877f215d2e8e3c0877f204918de46087810efe18dc17990c28c6f230417983f50822192c32887810ef61dfc84496ad21be4384111832321422f9c02c8cd925be2d9c1378f5887eb23043c0877f05e242a41fa863721860dac5ac463787ea230417887810efe430c32583f50ef619443c08cd906e20dac5ed44ff89da5c821fac77f0d2e23047d683f521b2181418443f58efe1dec3c086510d2e192c327841111823eb4183863707ea13fc883909904462e8c01b92e1216d2e8e327877b0efe447c89b85111f5d13fe46087810efe1eac8769024824301f432586510f021dec1a183cd2136048414a8079174613fa1fac4db05e23c9c87c87bf06e20dac1bb83f514362f6c1a19493079a426c07d8295152a02242df81b30fe201c4ab750f98f564a748768eff00e6066c52350ed86d630fa77fc4bf1dfd20169b08fe91ffa089475947bfa1ea43b42308ef88c6f1dfc3bd87810c6e194434b864f118242a43df83092df620143d58c9e900b193c32886372132447c89b910700620c8c40247bf8bd21ebc88384f906e2120c84c911f226e00c43df48058c1620140fc4f27ae163c9a86cc4e90f5e44c23dfc4330f7e182a854c77f0d2e104446082f104ce0c1c8094fad8822311c3bf878111823eb4843c7ab19013eb6883836b18453c062e293949747187433b85c52dfd230eb2a93e091831dfc3bd87810d2e192c327841118ca194431b88c106d630ea460cc65174631f4876908f11823be4230971d21e92306880910521da319463e82ef21860c1c4608c9109c2109487c8c9d2df613e2460c2670062120c30488c1118646cc3e1843303f2143c288831b1f5a452409b4ba394860ddc81244118d2e1e043bf841118fa01c45d1807d14863be41b78c3a97471a5c3bd84110f0219445d18c3b06ce5c7a5d1c6970ef6192c208877f0f0219448479705181207bc5c6939905ee2e8c5e790a9041a30ea5d1d2cb1746066a208c68b0efe19dc3bd87810c3a186c32886970c96193c20882f300e2421c8128f0100fa5c32780c2f327625becb83970d25c60c041f593ed026e065c965900504463fc277fcf011dfa1bd477f4edb84463b6a857cfef225a44c486c82230dea42bc900912ea10f1dfc3c086510d2e192c34586770ef6186c208908705e65b4cb8991072e0a303488090c3211e1bd40f7910323fe2e42b89d705181a0d9c61f570d9d9e3c9c79096ad04461bd476e8f2305721bbab69c07100fa3aea843c69706121dfc3c087a9220e1dfc328869706121ea484c82230efe1dec3c086510c961a2c34b841100e20c243d48ec72e1a4032208c2f308224e64b898b6f17e607bc84383671845583e63d87a9190147362ea87a90be647346e04411ae0e2fcc208807d145e01b41ba8eb288235c1c5f9960f16de0f2417b955117662c3c2088c22ac1f5c1c5f9826703de0c041f594071552023cb0796d31e75583eb838bf303de099c0cd92cb26c2583ab90cfef1e2e08ec87c4b4184de2d02b8fd70718115c7694e819aae373b6c1118ef6ae3301b40388a2cab1b0f2cac657178b52166c2985715aaa201fc1e48300a5c701f417b8d352dfe166c2e392e2a81713ac2728c6c826f04dca0556d3ada64b7ab89c3c72d8a1022b88d4c909b15b2e2e996caae1f172429852e3a762177c18083c927820e941f682950dde4f1497184d8ae1b19dc4014ba397464b82b85d0990476441aad9c0112b655c2696f819ca7330f249cc5707878e5b142055705ad8a500ab7dc5c32df55c0e0d89701910e17bab7fd3950ef15bf63bf8d34adf714c42d08600adf316dc2e894192def4a8c2f74a2b87da28aab7ac14107c209e2b79c5c7038945662e1856d22b14fe61e683ab27f15bc673892791a3557ce18595f2ab9b57341ff56ef85d6523ab76c1ef1fdd55261e181b2a51f4a3c26950d187ce33d2865d0d108da119c86553c78b825522367c1a50d9d073e1f081cea6430f2caa8411382264f1a6f6c5c31bd91bae1e1932084c71bac13143b1876212a4353839f0525341e1f48d068f8b0f7c3e254278bb6509a6fcc3c51bf154d60d283372a6a41f2b75c3e3173529ae1df8a6aadd30f841f48ba0a793174c9e485f0adcf0f741ec83d717415b9630f862d0d995b8e78384691e3d5b861e281b4aad715dc22d54fd86fa53f2535d56b036904460888a6a9647174c2ea85d11645434e8668eeb08c2434ab6fc5292b25111632c8444adbb149c1a056438176590ab6dc3db1a3552ee05d94baadb316942d784d4adaf178c2b1563b8b4258eab6ac06508b55b4e007800501495a2ea0e85f2ace31a1c31a54f98baa1fac3eb91551132073406b85f29e6753e4b388e9501b23cca7bbcebb1eee034c8094f358082110274bcb0f18f23204749cc3918451a363468e931d2e036479a528fa51e116a7bad2cb0ac11d5e3ab968b1d2a037c7ba50d79de6117c77a50d1a1a2118486b50f7a1de118487b55398ebe54e256fcadf087d54e60fe865ea24f18d412f95389dd3449c77456b18ba64772777c3bf23b93ba678396b11e3d3b9e7778ee708be3ba2b68c61908b53a4e06780d31d255b3e2d4859b0a695b361e281b2acab595447b56cb99da17ca9e4d3c9112d5b2616f82e9167d5b1e1d1915aad8b0e8c1cc833ea5134a2426c56c38bea) (ReplayFast.packedGroup 6 0xe841d78d951c0208744c883411a22273667081831bdd26460008e0106360cdc4c88001139908760008e01063637c419b821d139b366437f81831a9a37cca548e08843b2734119879f043a37aa700c6f3132137c6161806b1bde36d60c18d989a23063403d4d0d8586195c6568d990de63652656c00118f926d61198de291ab19bc3b382c3088e105400085a50b56399471885610c7a235432b865b1cce39ac379869b0e761a4c45988b110ae21640ef84511baa4b346b548d58c7a00043ce85af0f3616942ce85ab03ca18d446a8e670516060c3628d0d1bf6120c01586ff11fb4bcc21748d58de61a6c47e89cd136a1da496d464189163432161c2c30ca2111c00085af0b4a237c3208cad03061cb446a8cd909b20e841d48d11019213e422385a50b5601b4517857f0ac2320463e8e970dea1e7c8364d11860a4f04b8c8d110dae28c60368a309a2301b44fe4cad8ca2237c00083b30752344466c91c7058a2ecc6da8c7f05e632b46e14db585b638343cf8db49a231a546884db59bd608ac7084d118ca200043ce879b03ca265c31a46418ca2237c6ce42c38586194422385af0b4a237c84084d885870b0c673877f19b50b0e328800119d2320446f80258f3e338a000c2c300024c749ae864125263642000c025000225166c48cb908c2361246fc67526d1235634785af0b3a060c1fa84b28d1f16bc2ce84ad051612aa320c3a10b3a0ebc2d587611be214d2161c2c31b29184e87c8cd308be333a161c001004a36242338cb8804b000401c946d004a38f498e82c31c92391c03e80591b9e06441188e1685870004012931d007238f4a3680590586117c6ca42c39c6a373472392730462385215ac2b52369009603e946d00aa169400a80010f3a16bc3cd81e5004a184c7248651058618d2309d46d000201646e782311c2e06443094025a8da0164012845f0d1e0d8c11883a1075e37546e6818d0c811a3e1d083af0c2606440c68e150c83499c1a04613800216742d58e471c364d742078db4804b00946ca946d00aa00042d785a50ca22512012d46d00aa169400085af004a3654161c67509b100961d483b328da015402c82c3002a1e743cd81e50c6a19440fe8dff229e594a000c0012cd6184a000d577273207943478e350cba4c748da936b1bb2169c66082b51ce6000432080251ced169e9cc81e50cba4dac208cdd9045637fa15ac5af0b3a330420884b080031a3c9cc95771c6a079432e936b1bb24d748da931d0002009415a8e76804b0ce401242b58b561d3494d8337004b08bc70f40018d1e4e64abb8e350cba2284689802521b219fc73a85a71ce61a6c0f2936b1bb2077c2d2841d0b3a1e742d783b523ee39e49ae850f0cc24c7418d90ed0a4e357473b873b0eaa235446f87b5056a01bc000468faaee11bc3478691048e08cc45f91931b9922fe20e879d0b5e0ed42d2859d03ca011c717865d263a43648da935d04ce4dac8fb831b0cfe120c28791051b92379c6f08e012506378c45f873b1a21440e34d86f30d61185671c81831be5184eabb939919be333c98e935d0c2618ec3b08ce48c2755dc66790d90cfe338c0f2865d26d6330c9ae850f236a120c98e831b1c5e099c9cc8cdf2caa184c30a910319ae1bf466d852719ca1d5446c88bd0d6257aa881d6550c2a55dc66781e50cba4dac661935d0a1e4c7418d939919be440c45f88db04621d54665833919c959560f29577199e19749b58cc321b219fc67185a5083a16743ce85af076a47dc673939919be077c9ae850f21b2198498e831b19b6149c672873b0eaa23543da869b2bd733841168cc1198d440e86c867f19c646d42418e2f04ce19749cc8cdf07660e842d388a1052633848819282ab77330c1168cc6aaef524c23694a6aadf38641188dd2a94f59ac65c54939b2a4e660f28651223d47a601391e8a6d71e743cd841d2ce14d3e2428c90a5c700ac35c52cba6ba14a4b6e527780864d3a8ffc45f086144de2368e2ca25f011c1d983a1225d39fe31c863b1cfe169c72f512fa6d631c4149511f8f3a1e6c20e95eaa20300fc141922483071cac88040ef81de060c0b2511b883a47da883c48b085d44166e98dcd0b4e3772880c79d2201440e3ce86f10de63384880c2852aed43e6233846d1c5143b632e9276a1c31ddc2b04e479c8e117c71850df82fe48b286cc79d0f36079420d865d0c69430e7248e3508c2337a71fc63d0c7638fa857c05928d942b62fd854ea1531eb49f0509b86f6570284cc3cb0379114e028854108a5424e19b92489f5f535411f82331fc93eb608194792ac53d662e292589e4f0f2417e840c9dff1b5c8e74ed58d821cd26a0c3db0baa477266ccfad0cee1a625d1c5e107da161a323c14123be0da4a3f41f988f23502016c02d0c8e07e2460c03f0506081430c94a690070ce4add47bf8a6e140c29d85310b2e4ee229dc057006e14ea31bd0ad045e088c76a44ff8efe418a208c2831c5d0fd6141947682433eb446084110c9e192c32887810efe0fd4090863709fe1efc94e8eff00e6066c511463782420fd420886510f021dfc60c836f1446066c9659360824310441fa8ba31182194433b877f0242318463487a92132088c40190b682435bf41fa863717463eb4208864f0d2e19443bd877f189e3364182830709f2096cb7d812118ae2f9c21290930646))))) (q (q (q (ReplayFast.packedGroup 6 0x340e2928cad007e340c6e182452992330a681c03f046608b4a648cc6995b33ec1168cf6918326d44cc80230d1e111c2d785a50e7223046568cff1a06440467b8233210232ba681c3b3075234a46758231050634bc9249535015533fe22385af0b4a372a656c4470b5e169468989bf807e0a0c91284d0936b1bc44cc84510046111c00085af0b4a26fc46089b51ce63764321805380a600aa4dac451000226d24dfc4510de203444cc80230d1e000432b88fd136a37fc4df8d3b0a4a37624dfc45100461a3c2ce85ab045608a466f8e1f081e273473b85391aba144464249b58cce18f46de48d781ba35ea42fc79d2c191146011868f088e1e7442f8e350ca2235c2288e3891af217c71a80231c5a111c3ce85af0b4a235c37886f70e1a38ec6f986750dde0af426848d791ae266622380232d71235e46b86a710be38d432880231c5a1a3c3ce83b30f360e840f286750c6a003410289991a060a4c24487231345266642f8e350ca207943cd879d0cea18d40068207040a14946e686f900461a3c1d9859d262e37cc1158ccf292e45ac0fd48d78046235622388b78b5e48ba42fc0231c5a1a3c000866711aa34c4026885f116e235c6f988fd24d238e247ec79d0cae0a1436648d78002090c12287131c2a333c2078e3f0d25235601184472102333c1198dcd0a4a5ae2026c04d2541230629284d090b719d4b5c4859a40a5ae236ec28324a1190608e80aa8c2b008c6c6402b8056441a228c6c50e365ae210ec3392afe1d92011c8d5004635fc1238231197242bc6bb40498d0a0872011c02300923682227c7031d1101263c18048858738fc333926e8093008c1618e651cda199c024877d1cd638c4732863d000239bc2278d590862465445986930e061c4473381831bf5113e7328001139a195c733842f8e0631f2024c77d1cd638c47328001085e01246ac8cdb066e4dfc11982451baa37ec17c92a8809338c4000859d0b5600e420785311cd610bc0248d58885f1bc431e86dc80930cdc0c58025ab7e04d2011c025004601246c287890de219bc1618001085e4cd40c484510c7a185428792770c82339442d88b110b2113a42dc6f10e9f0004349444f8cde113a320c63d0de219bc2888693116221642278cb28c2b114431e82c30de210bc0c493350f1219bc000859d0b5618544e685390c82339465986dda5e610c230ac0010c324b3430a89b519c9185631e873b11ae1a4a228c2c30de210bc0c493350f1239dc66f86450e76114442a88db0c2a1d3a320c06d14511856287851124ee3572228c645000210c493d8d5d0a1e49da217cd95000219bc31e8693116221642288d628093008c378866f058600047328e310c7a01246b5926f08a1012671880230de20b0c73280250092336c013863d0002091430a8dfb085e060c39291951cce39a44598ba48c2b16bc2d2859d0b5608cc1228dd51bf64b340c186191cce4c5c32040259b22235430a80230de219bc16180010c7a009442d8693116622c48ca8859118a11446b29335199637bc013823303061c9435c8dc91c42388c24586dd19fe0a64460485b8de219bc00082470d2622c442c845110b632e2012c63d0de219bc00088fd048e1a4c458885908a2216c6f78725004a33a247ec63d0de219bc0008e270f3e1a4c71188b10e4a21646f78451266a359242dd3351ac518561618e351c2a091c1188ccf215e373210ec22f1bb1012601c8e310c7a19bc000859d0b56103c2988e6b0d2622cc458919510b247fc2288d591ad60cdc86f402391aa008c10e866f00021e740248e691c7618f430a8e7d0516195c0c186c51a32381c241802b0e2223f230ac63d0cde00043818693116221642288d6d266a113c67140498cde0004262804910b6217c8ca88b7195a185438886930c72343230ac4c50092216c8ca8cad10be22dc33780010c2a26fc349823104661c0c4c889991c0532b6000879d0516195c0c186c5195a120c3888cfb25c637ca024c00108a24a84024804d1a6e32c499a8d1e9a1b34f471c804d0c7a4be24dfc0010f3a18544df8df31a5a0134950885b10be465445b86930e06380c14586570d8a33ec24192e2937f00040c182b91a523774026870325f10ae63ce82b92a9d26660c18e6724e638824c8cce10306331a30ac63d0c721852011c21d0cde0b0c0008e7b1cde3a14720863d13223a040118e110e0e1a4c4588859098a4a840268d4280472644740879d0046186437782b91bd608c41198e2724e633a2011c00100464c5c68e848b0d72213c42c84511ade266468689bf1bd5343611882331c4e4b0c67449998f3a1e6c0068039240a33a41198dea8047008c0158205050634724c8c28b0306347470880cf098a350a10ec8d5043a1bfc37986fb1c22060c740421d8586087430c88d50cde1d9c00089911c7e1e3c34988b3232a27344cc8e871c8247fc6af49cd80864d024c8c4470586087430c88d513221d9c36886890cde00043ce93590f1226647208d5f0c7a00bc34988b31162465442c842f08a2120c6b786c500c63a042458d1d25be53fa4ccc79f195526460008e6f0f3e1bec63f48d58586365210ec2c300021e743cd81e511aa343431a86f9043a264473d879f133126460008e010f120b0c4c88def139a060c1238e209323003403c421d83ca1e6c3ce8635001a081c37c82c30002) (q (ReplayFast.packedGroup 6 0x5ae2029c06b0d4e136c011931d0cba0ecc2d783b507420ea41d781e5236a4d7415a96df0a4e0d04029939926d6037cb5e405389b65ae401190d90d0219d4026c0531b29008e12191930046090c9cc804d0822014e1198d76809b014c12193990046013426d868f01aa036c69d91011a25014e011805304663732029c04d00a6008c00091e9232a22cc11982471b9249a43328de70f0637520c1c2331bb9014e12193990046013426d868f0b5e014c47e8e73046637748cc868700ce234c15b928e80a7014c1219399004607946ff8e030466195c9b58dc280a7090c9cc841d0046013426d868f0f360794122822b1ce6376442f82c30d0e4f8a011c04d09b61a3c011800103ca060c32893991c52014c72584852d721e743cd8675131a18d2029c023273238a4328804d09b61a3c000879d0f36079414580531a0a39342438e53131a18d433b88a71ca1060e0118d8903060874136429d845a330a10ec29d1b32107402684db0d1e1e743cd81e50cae23f49b586350cfe087214ec04d09b61a3c0f2829d1c72195c47e936b1be608b46e6429d8002198c02686fd0c7a1a4c459919522c6136c34781e51b320a2c32b88fd26d632b2136c183083a013426d868f00021e741d9879b075207947398e350516195c47e8d1326d618d46ff84871bb219fc73a82c5053a2eba0c1d66b030508766f0822d1c0d060e0c1841d009a00043ce879b03ca337c6718ccf0c721c1433f84850c6a196c672821d195e09b493488b324261ab430882b9198608b4663828324920c6c3a842b980ce234c2928cc701ae32c2136ccdf0cd219946618ce700ce46aa10ec4850e0a18e48b18853232a22f445986930c1a19a43588cc304da019c4698cc683070134000966b19be333c3318183198e0ae4657821d22c50ae602686d109b61a3c88096d883070134b358ccf090a1bdc36886a7030508768ca821c84832e9445a9102843b22cc934418389b61a3c00082cf0e6631b2026c023009a0ae40c1821d0c1e392210ec6512732334c46f84511c99060e15c804d0306008c000879d0f3616742d581e50c2a38a472484130c8619441209343043a354c29c8e4f0862144442786af136618d2357c6610cea19dc33d8e4d1ca2373c34d873b03be1ed2120c0231c2e1abc6f482411be91abe70b867b045e373a30ad3991b2a0ae615c804d0046362425f8d9c8573013415c82430c2a529c1238d7e8c2b090c30a866303061bcc34d863900021abc45988b1232a23146bd821d0e9e1c246678ce5005610c465786dd19651d3e94391988e1308748ca81830c7200041198dcd1bc600ac2188cf71a961b761419092843b1e6c32d935904391abe0c186390e9d1856b35845180721b442d785a52e210ae61218245294d090e0118d888307008c00084511c52392c32b81831bea185472486af19a600e4103831b0dba393437f82431c2e103c19b8e4f0572354a36ec28b1a0a185472481831bea033c6998525045a373a357c6151c92060c320c2451be918560c18df50cae1c9c30a8cd30456471c6e746159bea00041d983a900724b8446f8dcf1c9a0b1414e8bb10e02394a228c1e527321144739865703064dac6ff8dd90456183eb358cde88a336d41d983a908a235ec1168d7688a3467c8cc404d804607943478e432732395c0268e5b0cae23f49b581ff9bee08b46e9404d809a099c71680231c864e6472b863d00021abc0ff8e190046390c9cc84511cad07fe0118e4303fe464c6e941ff8046390c3078e5f009a38b430a81ff0dba1902357ce5d0d361bcc5d286af11651b769cc8e570466335c02d818b00e9190630a81ff2732395c334863d083a00041d985af075e16ac0f28d57086246544598693174a1c1c72e82331bee335c266828300b6021c96192fc8c2b4e6472b866903be18f4209841d00021e742d7879b076a16942ce81e523ee273431a8e611aae19fc39d8431229a3972307c0231c864e6472b879b03ca196c9ac936b2ade08763c4821c809b1a3c000804d1a120b0c72d8e2d091631ba228c243048e08c46fb8cd72402374a161c79d2d5501360118e432732395c7168001051600fc9248e5b040a0c6c32d8e5f009a0cdc6ab82b90e06398a026c0231c864e6472b868f00990ae631e84311bae465430792fa809b00fc102924907420ebc70c93bd048e090c66b8df70c821b72011c61508a2008c347844700021e742d7879b0b4a07944cc804d0ca219d437c8635001a4c9c103805305721bbc2688525057a03241618e031bba08ac1148ce11c420df403a42c3875212144d689a3127a1c2405c42b987660e843918293057212144c642b98e4600342ce8e0311aa14946ee822b19c2227c8b5921a80a71e7468a404d88a2014c2428487009a39cc1458d12809b01344cc845100a6121c686404d933211440298485090e0ae437880230d1e000447e8e731a2e4c5c880865b1a7a0b0c02642b980461a3c22385af0b4a217c7398d17137e3432029c99908a2008c34788c110be22dc73980531bfe1c34648405390be39cc32180010572376446a910100a6344a45bc8c100461a3c0008c6d1332230445b82b900461a3c42f84470b5e16943828ddd0466338484084d0916f008c4cc8447116e235c68148c19332008c34789b511820a2c47e8d1319fe340c6754d0d8046111c2d785a509a2) (ReplayFast.packedGroup 6 0x189c31686ef04d2330430f841d083e130c2ef85c5081e134435382c1057e0af425491730d8e268c188871512850c46000841d083637d46d78df30622370a38ac7150172274a4d1c0011ba6518c6fb44c38c4e18b4377826919821b444e289d309de1ea42fa889722a232ba228c2690c82130c2288015001a15fc03b89971332138427689a292a7000414744c3938a231422786270c5a1bbc1348cc10da2250c4e983e9279109a632084c319a613c42fd86270c3e107420d899704d245cc4a986990c25254e00a800d0afe01da134c6270c3e107420d82692636254a47ec41d083623f2309c6132185334e313862d0dde07644e284db0da2113c2fa889722a2250c9ff89d29983107420f85e701921342658d179039932be9ff8942880f0f2c2034cad85ea039a636c5bb11812ebeb6d915728b12e961df8fac937b05844de81431ed52e1e2dd83bf1a8128c6b8095d0937f13bca054999883a106c4cc8f1908be26d62338f04935b107420d90412066118475c4999883a106c88481e322452646172948e928f47641fd493da88a2572490d677113123f66a38cb691af08947f748d585ce0b6c4a348c58b7226aa460c5ef110e1baa45fc7f70bdd22de0d285cd22e522d61f296f09163051c7d648a786de07bc18595c290bf0f945c3485ba61202a49fd485983de3b22429c7610afa4e32427c3d907ed200e039817c8fbb10947cb47b58f6a43dc77d47b5a1ae119c23690e88ea3118475e474f8fda06ca384c2db12cd1bf626e89968def0fb49fa46dd910e17d2358c921131a02544a746af9b4a368c8b946ad9d8e0894806468f89ca17ca344c5d321511a1e08197028d031aac7a54269802a003490c82688cfb01e476646658eca1e5a320c431132d18ee11c82212165185600a800d00f518461f6935a8c1f0de4907460d8b8e18022d3c4c5223114e62cb84008863003400a80790861149e867846121a91496951851488a719bc22944518c3e189c34c44338866272a227c9cb138a10ce3d489d28863107420d90352086118475d442f8baa0f84b45441182863e32207c5c5289104362ef810c876b177c2d94339883a413419c8015001a118403c8ec68673106c81f41e388da3bc20f0c1e103c61eea161c2f926590ae61e3909a856b02449c1429d8fde21f428a428b878e1032136c3dd07f5090e244903884831444219421d8a2210c419287dc83ff3c7c76782391dd9060e7f89013046e3aea03ac3cb27d5014e2f086008093432c773402b8c8600aa011c69f2bea1b12000c023263a00043b0935c8003008c00080490cba27342ce85ab0a6a4d2a024c02326ba008c98e83a1075e0d04092800121b201f4029804900ea470c03e8247004643643428231198501d61d083af0682049403e80491996470c34282331b91014e011931d07420ebc1a0812500fa000486c8e1b19b619ec1178dd48093387c66f804923850006011931d07420ebc965800100a63632000c1830046436403a879d08361e6c32e9205263a0ce4330831b008e0004638935d0a1e07fc73e8e851d0618e43818693242a182a0ffc023236a120c0238c710306436403a86850cc238bc133800103fe41b42278639220622d434941ff8002008c98e83390f3a106c3cd865d00ea481486c8685008e31c485781ff236a120c9ae81831c5e099c10e8e871d0218ec120421d8f3e15f451841ff99d2339c671879f1901060e01190d900ea19ec6ca407580a6008c86c8e2f00ea44bc0c182c31cad060e02980231c5e01d489781fe80eb008c1678cc10f16365420891b5090601d4939802321b21984717826700022644ace86390d2622d4304407580464c7419c87830f163654660836300a6436421180750d1239fc1198ddd1bc237ac37a88be80eb008c3c58d951982060c3c58d9508221c940008075085e37aa03ac78b04663652029c023263a0e841d78053043a01d4933852924e60d0203ac02321b201d434184db057101d6121821d00ea1a2c01191c32639090e10e8053004619742ce85ab081e09b210ec0230cba47ec029407580a6524c011931d008e4d7410e84db0b5e1694121812500e9090e1d083af0ec20d0210ec4db00464d748da80532926197402385af0b4a16ac20789cd2536064403ad1fd00f5014e029802300ea0874121828b2732169c6608e728517008c86c8e4b1c92330433d8df50456373a121c21d004601d402982431c963304320424389b6008c15a8023263a08740f2865d26d61a2c121421d804601d4029865d03ca33846698cc12732087203ac451088e136c3ce802308361e6c32e88590046436403a828b088e136c42d8cde8517014c06f80db1c060a2c67d40758d16008c98e82432b75014e26d802321b219742d785a503ca014c22883b500ea337c663821d099e1a0414e421d998e337c9b5829c80eb008c71786a707660e84228829309b60874b35802321b24c74023841b0b5e16941d785ab03ca134437680550102032c03a91b92cd24b1407c421dacd608721dac02309b64364161d39910b50ae633e96b880a7014c03586a709b6008c86c82c308a2169c1da82b888a3136c208c2b500450ed633a821c8587014c03586a709b61a2c15cc0230cba16bc2ce85ab236a4d7415a84b11bde200c4e6929a84db273429a424380d60ecc1da83a91bde0914b5e421d89b6))) (q (ReplayFast.packedGroup 6 0x9e2006c00d22b928ae0068a2a999f0034b474cc7801a550a660c00d224d32ee006948697930034b344a17801a285a5d7c00d29492d8e0068bc882ab00340aa49d3801a4b124e5c00d2c512716006953e937b0034a8d49b3801a504a4d5c00d276d268e00692d693330034a904997801a454a4c6c00d1f0d2626006929e92d3003491a4967801a52421a7c00d069d25860068dda92bb003469f4953801a4f8a373c00d0dcd253e006944c928b00348cd4943801a514a49ec00d233924b600692108c6b003431a4021801a00822b4c03b00b6116c2b4895f0881243e01d843e91fb0d94ae74793a9921e4a471c36d2b45235646a846f08d2333a46ad13719ad2346b0f8842918b00046b948b7848a000411c8cbc90b700046e18daf044a331a256c00d0b8e177c05f84ad07520e842c3888d22ba1002256c00d09e211e42e381a50bbe16cc256809f246a2066079917509630e6420044ad8b8e069425884ad1976239a3f0c3db077e16ec0da87d729f2534a3eec373175d1c86281856d0a611c7e08181b08e3312c465d91e68e2b0bd427791dc8dfb115495546cd8cee1b1e09086988d633edc759816d1f291abe77a8efb08c63bda356c0090fc11926b5286491d7a08ac8034649848a08b4757433985de0ffa006c00d132d04362a0904280630774324803127c9003608689c5001a274c3d683388c830bd438c463189de0bd4b61462d8b76364c8ec826c8c4f13bc2fa461fa5b2226230ac3bb06e60fea006c00d131109b61df826c886316742d28602881f1ea477f400d801a103a20fc3e9286e346a103c7a9040d10762e991ec840f0f9c77f404987d60bdc8c4401ba01641c41528f7a802b0fb4793400d80360bf400a8627009246a430f800d00fe0dec10389970c2a47c2024c01b0092189c1f5825b28f9106e2e9868e843750cc2f7420581f606ca00dc01b040a086c26d810d138a243c496895d0b76508c04781898fe21f54a23401f878a558a00dc21b031213cc102841b0312003400d80a9003e04341e58049083a005420f8997086216042f184d927d6032a00fc3cb003e003437b813521310626318810d040a106c0c4862d116d18de1bd81348c63043427c821a8c5b178c2c086408c2b1e2c218441b8836172c1e5801b28e5181e1f48d1a895701b41738d248837106c207444fa8aa089411f90ba881f103c4d144338d5a3fe220dc4f3043508264718209046a08e411090aa841308241119580840b086c1bf841b27621cb430f800d040a0054303441b8866086c26d810d138a113c4e985d3083510ce10d800d0c3e0814719863109561d94219837f20ee3fe419c902f064625a2219c37f021a271400a800d08664ec4396860780f2493a255c00d0036216a251c81900fd106e20d892c890f06843cc83e916c5106e2dd943912790af631b902e8437121c10d862d0c3e107c20d82bd009210743034487890e086c024841d001a106c00d80a52609121e4cb84310436107c20d85cd07965a4c24380150c29121e08689c509d610c420e841b13321ca43c590d32b82235210dc10d138a1bf420e8015001a106c10d96e5224a444c03c848708c23c6a243c98d129e003400d80a91ecd086e10d8015001a265c03c899884371a9c024821b0e6a12aa10dc4ab001a187c1028fef002a007c00d82fb043601e44cb843100e21e2cb8d440f821a113a0c4c6410b4a1674086840f03121ac422786ae83130e841d4840d090e103c2ce841f0836062436384b3094656ba363c62d0c3e1cac36344a38b3a463c2518d988313107c20d84870b3a1a9c25995af074200540c48615a51a10020c4c41b083a0622243c487081e043420e800d0836185435894c903111ac61d083a90e5a103230ac62d0c3e1b3422784ab1d01121e2d2804919f1103e02496ba84d30ecc4a9410d8092190420e841f021a17ec468418788c611bc781410d8c8204342fc81870c2a265c20e841b128a23f48b9410d809204320c4c613132d012602489c50312177c4cb8049138a103c2e381a522e6180c134841d002a003420d872100ee184a207c049138a103c2e2925904d1114611b822104723b7a207c1890092271432085792aa6106c49689ab121e26cc38a89968413427c11390c4831301244e281878afe1902024c961118a01243ee89d31396174c243404984d21ba422889d30ba62584134804927620dfc17e932112ce26ac4ae91e1128501264b0801b001a029c13489cb0092005420d81870196478c38f840e830f258400d800d014e189c13489cb009200541f685e71e4e161c8d486b104d23c9c006861f08a2500c1048189030e01fc3918ecc8d6310c43588f6488a311444e58049083a007c00a841f0036243c4a18cc10196259c26880bb0bc626f2660c6e904d111461f689cb009225841348f27001a006c054862d0c3e1b342284487890e17ca657c7ad2a3d272e4b086fd8dfa26aa243c2690da2225c8a88486935b0f8c8e747098dba1baa024c269132e1c94390841d002a003420d80790dd21c24024496184d213cc4b08997002a003403c89ac93470ce44cb496189d6265a3eec9d30f5a2622243c7a507ba0f9c3748960890b121c2428f4a8e2b040c3ee44c387b65bba255c9cb12ba1aac4d544518836103e15f89aa86230f641fe42bfa0663d1482942bd8d8e12aa134c9cb08a2) (q (ReplayFast.packedGroup 6 0x380e28281f89c030484ae944ff8f2213fc3cb4cf783aa074c2cb8cf69bff11048dd849b092a14742d94dfb801200140b2414f81d60d340b7814e9bef19d432892989beb1eb45114df38dd6221c6874df1877e476a1acc3bb06b137861698de09bbb0f7c6ee47dd87761f7238fc5bf0e3d1bde1e386f6848300bc12041e388d2078a6f7c3692be537ae2ea91e0883b1ea420e4d298bca34a2390c5c30e410c9e0c09276805b0c9c0164269874209a26f3c6bb267932f60008cbc872b0f8c1ca43518f320d426f1c3df296d0d661b28358904b519441249ab8bc626aa6f0c3d92105377616c94ac95bf59cc56f4cc7879e331a660c9a31981376e1dd954c9bb30fbca79432d80020cb26e1c09329d936a6000933899bb15f466e4d7b9c8a599a6b7c00120f9320e1be8c82931b07ac4c64d3381622e1e2f1959e939f047c4ff49c787b626424dcc1a5135f36944af49a784b64f52102c2d50409214ea7e8e2f10a5251e4a385f092a305347e4494da2f6402a068c3bf07b617545c383fd01a2526a4a4c1e5001600640528f3b03ce3cf4009822500f23a2a48dc2df0409245648d808f12911d3e1ee874e92170f0c1c6474f8f5a5ac2377c94d1229135e2ba93ad02ae510c260856685cb100c7b9426b89de103a102cd1d017645e2097c84b059e0ffa056c9b90ae6081437789b90bba24a41f9800b03ca00640978d6f073e0e841e6890b12a2256417289cf0f56271c2fe89a7015a356c04a897506da3d7c6fc826b1ea50b964ac89510bba0efc17283fd2c26210c4d387d709ae1d3a172c2e512b1242e377890a92a30f5c4ba420586c624a41df897507ae36441f9812f0dde242c4dc853d12520efc420884322aa1f5c3a785c30ec21c841028d7b243a24fa3a7c9af2aca242a377c9b90aea0fcc317862903ce04bc1be874f2882055c1f793dd0dde258c4e78975138e1b5c8158fc3069240223a7c9b907e604bc1be81e529fa15d449493dd0e9d2536047809112a11d3e1f9812f1a660fcc3a783cd129a273c4e389591b861eacb09474f9a660efc0f581e5067a03ec4e7893f135e25d44e385bf0f561d3c6d481b29baf01bc2394dd5868a1e2419e49b993720dac4ba49b99baa0fcc097837d0c5218cc3bc902d12ea26e43b889ce9bab18a43198779003a004c0b289751372273c48587712a55330e1138cc286970d2c83c4dd38baa477a6cec2d307ed35b605a959727fd34ce1ed83d7126508164ba89291372477c8ac8583040926063d689ce92ab023c0d7494d92aa2604176894c92db08347e5496b845a3b4211ad07f045a4252110c1e70016004c4b582211ff635b4112837f00f63ac2110c1e70016004c1108235046e3abc7fe837f00f525ae0f281e70016004c7f28fe704563ab49d8807a923317146994497888214ca097c12f0c42002c6e793dd0af246ec00e81350c661d9400980771326125c037890a892f079475a8e9924963b0c288896a825f04bc2ef85c7272a06946e7800b003a18cc9c48603026a22ac286840107420f4424b85b2825f25b42f093891b9e0074005812f1ba626bc48c89851f4a36744e7496d92da36d400e8dcf001604bc6e98dd5135d25b62b9896d1ba5375648c8f9c9ba7242c6e7c00b002601e46e781e703ca372a6e7d3df0c52188434c4dcd8c5218840f3800b0026079403c86991b973ebca6a9007044a3fca6e4c6290c42079c0f28ff9201a089c110906b263640726e1cd35134d255617482f512a936f625e92889b6b177c9c44daf8b86140c715935e9b3b1eac4e34d958ee24f426bdc621001631c44508cc908810d6e3b8835a92db05ac4b68d7b130a24fc4dc83bb07b65b6c8aa88411b230bbc1fb49198206041448c49238bb2050c684480f86ea203a48ac9150126248a6c4c2f507ed353e3dd8d4e9b0b0fb40af4d6f801600740f581e5067e0cf43b081309adb35b46b74d7f83ce079479d8f3d04463d02137cf6d04de3de26bdc90b12da0dcc4c24d73880a46026b7c1e703ca3fa47fe8221201d35b60f381e52cc63fea1adc30b06b535ae1b2940e9acb024c0488a689abf0bcc0744d5d9aba3a947e781731f1d35766ae8e9b02e23eaa6aec16f02da3bda6acc0e7286617ca6abc2c92b16259a6a9c00f000a029a6a6c853236a53f2535c5c1012229aa439d3890ec9164e2e081030e3e10943f887ef10e621f424685930a29352e1ed82df293e52ea474c3ef11d1351e27585f49a8716e42728d409a7f050c13c4d3d87de343269dd43301cd34de26d92569a67177c27886029a3f0f2c2e393771a3e1002698c5e71a5f456ca9489609a5b17446714d298a16056c2b24d1f974633ec71b4d1d8baa52ea55cc08f1572511268cc3bf011e5364b704d178f5a1852681c7ad1a05345612d809701824ff2689c37d032d1d3e1df874f04d9334629a8cd10a6134460be87e907f534362f088e9001a161a684c3db1a0b51fc0e54d0387ba33d267fc1432acd33ee040803d001933e68ad8cf78732070a675c2e928de508a674c25b23120e64147469f8d3e19fc31a40d5a0aa3dec06a8ec499cf03848a081b499cb12bc7128fee99c716dc2f84b9d8bb6338a256c4f124ca069423c85df0b8a15cc2bf8da5095a16cc92092c701ee2e72671c3e922aa454405a87a501621b446d948e5a71215e44724cdb8baa50742f74cd38f5e) (ReplayFast.packedGroup 6 0x178c023959f01aa0be42b786e90eea07ac0c6807b0e5d07ae2f180472b3e035417c81e90ade1df43ba81bb01d61cac13181eb0c6a084c32f843b043a372a114c77d0a0615bc572925b0701087603c805b23a24ee2109c15f2cba08020f5c1e50026002c10e41e98dd2035402381bb0ade178cacf82f901d607ac3ba8e010f2e1d849b282130e56098c37c81e916c5084e3978d5b135507ae2b7879483d3002c33e41bb81d6178c96685030ade464c2b140c18dd2178c1d485af0766422a023c0d505f20bec15b80c705660aec02380c1001601e46bb8cb9044a2312060c56f0c42002c0f581e50a06030403c81e912be0edc22088050f0e14dc29881bb065e0f4a0f4cd711aea089465b418d9ab61cba060c00b03ca0872023c0d505760acc06380c1056e0be417d856f01d6140c02387590ec22d8c109879d04c6063439483d31b9601f403c8945001200ec29983190b3e0eda023c1e901aa0aec15980c701820adc17c82fb0ade03ac02780470c561e7430d82630e52250c3cb80ab0e3a08a429b85691c5e372a114c9450459057e71780430a6d011e2b780d503b2030406381e909820adc17c80eb0bc6057c93587750c6a08a432e85370086011c9bf42298ade49ac15b822902420adc4a2823780fa372a116c32f070108a6090856f0a6e10ec10e415f809e140c2b7855f02be4a6c29b80ab1c5e1e448e88dcb0d2e1ca431a948d04523fbc79d80db1d5908a611482251e7a036c80142299d723a2c75f924b09122d020f4c0c70182035415b856f03b203ac28185e32c5615849dc815f03d22d8c31a8537024210ec32e821d80f2372a0f4c6e92966098a0afc9452349035637485e301aa140c2b782c7232600bc9dc40eb8a0615bc2f180d788aa438206ac0c70182035c07589450ade178c0f4815f043a15bc06a8945033a00e401d81970abe08243bd87be843b1df43c08537259e19220f4c0c70182035c07589450ade1ba428185e324d6158426081e9030a1cdc39a87872d4e14da0f4c19d2cd65a1c81240eb8dd2178c0af80eb07520ecc16240eb8bc6057c06b856f0a0603ac260807d2c5643843248b430d2e098c31a41198b864f2a075c6e90bc6057c0f4811901d60fac8be93ea8233031c0ec85030ade178c8da821d24d604642b1421da4c2469429b87612661046622a80d70ade1dd42af82130a6e010c4c481191c7a4efc95e42138eba1d84660936483d3178c23c895f1172133a0c6c5030ade178c0d285cb009e24f491384cb0a6611fc2b090e1112103ae0ec85e302be01f42b780eb24c249ac8f88781100903ae2f180eb02bf140c2b7919321c251d2075c0d71312030403e856f01d600348f888050f0e3fd429b40eb82320e0440240d783b21ba4281856f0bc60074009800b03ce562c1638399074e0ea44af80d700f206340af926b0ac613242ae85cb01d50636310800b002601e422091c501d756e4a3440d792be07a40f285030bc612ec2d985cb2b720a34377894881ab2514b3d802080f7140c95f94511355017e64a838d1595013e2e5893d26bd011e08c8988805f464c7ba402785ee096c6ec401b808e40f400d9069004e117c236904b1d8a464cb35894c805714e42c34027808e40f400d90690c7a367c6d0802f1d8a009c1228247046608fc80d902d20163fdc027805f20da01ec34988b3232a1ae401584831e9e00fc14195b11b5101ee6d08d9f003641a4122901b048e40b4119900b047e3fdc02f906d0e0641e202fc657050a3814101800506660ac2027c01b00be41a2017c01b20d2013c7fb823d005d013e02790af2015013e00d9069046200be816927320c1006e06a900b00363fdc70482232059006e830878b01ae3b1483093351f8e013c7d180eb008e40f4017801b205a05bc10e8e06809f035c7629061031a01f200dd06101ae3b141168ff70072006c825805b0cf255ac03d401b81aa402c3c5902d01ae3b141168ff7266a3f1c1a4804f26e6099c01c8651008e40f422e867320aa237ca6490710036084c40488bb0452406c1fa8e131e9e41e4836848b0c861bd4941422d8f1640b406a82232015035e70d8e0d01ab4ca476280d701aa3fda06bd3291d8a035c80d80d32bb23dea06bd3291d8a49fc19640d58476386a033c64f008a1102023c0d520d2011c816824704623b14280900a80bf199c033904a808f418406b901b1b3e08b480582371d8a08e47fb80470cba36a498b805f1e9e03347bd4239845a402c83082371d8a035411f9068846f00ec0c892ac845b418406a9069046649cc76240678cd2198c805907100ce234a06bc0d71fee035411c906881af035c76290af01aa41a4116900a81af0354122906881ab035480d82371ef6035c82a9345019e3d3a304c60b0c1222f446c450180764b8206bc23701aa406c06b8f7a81ab08dc3278d9f1b42418428080d51d8a2dcc47540d5846e418406a85018f1640b44038ec50a0219ec706c22f2015201e32791fb0afa01f206ac06b01a90cb67bd83f5019a3d3a11bc237000a015402f8ec5201638647fb822b065908de11b8ff724ea402c0238e0d1d8a387c196d01b264e38f41fa8f4f1b3e08bc81680db065a201c82a4e1f9c1a3b1493a822b201508de70c900b24fe406c11b92cf1d89386e704902c9c3338341128ec49c1b01549674e098f164182703c78520e9)))) (q (q (ReplayFast.packedGroup 6 0x24224a6c9150fb221a449393ef0206242249fc19f09c2249249cc419082e1e642eb883c926f177cacf492f883210544a6491f8b8e495a48bc14303961fec3e38916922b36d44d848698f32175c49747d98ae60a6c2ee860d122a24fc2418413082e21a471b8e1d01624e1449b891f0122123443a87d90fea038c9e389391219247e2098415123e253c47f48698906104c20c8417126e24ac4e88941033e02443cc85db10d124fe2ee86010b8a26a249cc06f123e040c4c7429b8536261a2ffc5c70bfd24de49585c1135124be20c8415125d219e0378d108df311e49138503035606a42ec815908ae4ee22ecc245004210dc29944df829a4e748ea854485370a6c26f89610bb215fc2bc8907133624dc9d189248bb33d6426fc96109be258c2b985d889bf257417a85df12c60a6c37c898b120e13b4037893f0af224e426f899b10ce022449b87d9124a32b42e380b119f124fe14d890712a6262a37cc9631a6a13c4494893e8ddb177c6cd80c91b661be4376852b1a69258e2bf8961853634d44d4495d853624644d0495988821c82317c7b926aa5bca15ac3d1228e025c200809d0c5d0a6e15a93dd053627224a9c413082a253e0378ebb206a3ecc82142b5856a274249fc579127d253645993569273104c20a806f08e1176648689bb0bb22502482c43f087a0014b684863a666145215ac2b50af215cc2bf87990906104c20c8415082e24144318995121a26c449f89bb12b601bc2de85d7228e11c49aa88611b0220f2482c4db09c224e4482898f125224dc48f486381260ba4486899509bf01bc209841501d211c443187d2856b15fc2b9890d0bb226ea14dc483056a120c4e8899509be1eac2ef8995129a24340378413082a415c826903f1d8e12fc14d913b292925362e38413282a40fc300896f236a33f42bd87b9249917662ec891723aa5b6a4a4c10f02a925161df83730a5a39c215ac9a9056a24aa4a1c2f5294124fe49589b1126e243249ec1471bb5144e3a68512856b139c15a49378826106414ec5bf02060a74ab2493381f6041494a896e92631664b6b492f916622042a249298bc2171c30142b58826105ca7485c1056921a6434848c9003068420c84170b2a20040e5491d85be528248bc419082a050c2a2491589b6181231dc5e52771146e036837502f9146628c85850a3508d631d823492230b6c5d5490380da05ec3f3c7e701d123d62fa9433288d23ae1ee879904a60ef46a748d9acae3232469c091297602ec171917891971d4c443890a918b0f7c10682db054d22ee07585cb034a22ea45ec0eb0bc6172c0d2856f0a06158445dc4571b4a489c23f8481001522e6425913c9167105c20c8838912313c44654819a04a0d347de413180c24702056c0ad0261202624e9672900f179c23c85cd0576201c1d483a10b0e00342004807834a20642d947bf87ba1c523a9c5b908351c761de874e8df313c492046ef8dde3be4112908e8ddf088c1178ece8dcf0f440e146b984b60b3234fc3a32309014e2bf80528cfb177c27892a48ce71ea4334c4ef2875199e333866913b20424514466982020414553466794fe282c0818bec809f19dc090931a8017002c0274643801634c231ac00b19f518ce005869e8c5f002c69e462b80163432314c00b1a5d12b600584ac8c43002c68f400d8016003230dc00b1455182e005911e8b63002c66345698016330229cc00b179114c60058a168a03002c5d7448b80162d8a244c00b223505560058154890b002c4e9444f8016272a221c00b138910ee00589bc87eb002c4d943d3801626aa1a4c00b13450cce0058998865b002c4cb42e58016262215dc00b12d10ace00589668563002c4b0426b8016254a131c00b0dcd091e005894e848b002c4a242438016250a11cc00b127908b6005895c8443002c31a40218016008210ec1bd037e0e64009c5970b0d002e0058221002507a61dd874e83cf0f9c47a41e59da6079485c82251e51079611f82271dc105868ef9157227904c62428f4281ab07bcac340ad857e121412140a59ff241ac113900c80f7113ca2a90850466427200ec5dd0ae617f200cc3e704d5002e6e6801305fa0bec31786290c42079c0058633003201eca4080ad014a007406a89152a6e245a06accef03d2100c6bf401d83ce24bc4988911003a24ca056cdcd002601ec31986210c5e0bec3149481079602b44b180bb127d02b60f381e51ede3db406a822305c901ee00983ed034e079c005807b07964c848c085a5118a35dc2c38225258632e203dc0131b9a0bec17e800b003202940f3896312b224a44ba801d811e083479e40138026270400e807b1b92415a00ec4eb1325004e00980ad27463732009cdcf043a04c449b89030016004c00e857300ee25e44bf8161042701bcaa041318262171c2f082130c0508769ee8dcc8263373c6e6891d1206002c009801d27ba01dc4bc857900de04c43a9897c842713d46e641eb827645a20f4ccf11ae635fa0ddc08f1ea1063621085b281ab348469191808183178427b860280f726044c2404781d6140c2b785e30dd20354023959f018201ec39686970e52135426992bf04c616c40c68b632e2e110cb67418d83ca18cc00581e7199e4c3c40287870a6101ee2f1856f00f603540f4926b23a206ec0c6404f96c6013a0c6c2f90f1a1d849b28dca80f7) (q (ReplayFast.packedGroup 6 0x28f448e8b2112760fac49982f712563292499c91d164224ec49f893b194632945c184ef128224cc3e74941a88e485c0449191191124fe49f8ac3194632942dd84ef1a0d24fe2ea86739586328c6528673170524ee51e807527762b0c6528b83288a1fac499d1552a2a30ca48ec91d126524d693c86ea923b28f45908935123a0b3c17e893f178e2e1468e80bb1bd601b43fe893b191524fe17e82cf164224d45e28b83101602ec6f5806d0ffa322449dc7d52576464248ec91d194924e62758c78923b2c845e2880b0ff620cc3fe882707d201fc1b1891c926b28f449a82fd16420b3c5618bc5170616ec05d806d011e0f146734935947a2c845618bc5194a16ec40587f90fae39c49d08c04926728f45908bc519461754277892f81760f9403682db1a4924ae12d82171642328c414892789de249644b85f4923b2c846198141178a02ec10695031189245e5908bc5028a328a10bc7a91945018ea00821700c64ba248ac3eb07960dfc8b59309023a4fecad285970b365b04ad895730756498c8454913a2a242f2486c3cf26ee171ca38882525b9004ea93916b27f604742cc8097090a004c1d180f902a92426a8b91de90d30df4a61483b8af217f23fac09909091656098872e86a70fa43cc81a122aa45441a9883482bf08049b2815e8833225c705441785ee0dec90741198af2046214dc29b13a10e4e32c843c853721a414d85bb0832105c1c98799033e174c980439393a221a448489b107260a6c20c841728961ea42ca89c90ff21fd441d837f288a256c00a9187128234744b2483b8b2a1fd414d819f082e106443485bb0f32174c41d890d0dd625bc1e3837b0ec20ae44b283e727b6256c1e2825303664bb41cb490990d227443d489c907260a6c2ca87f52ba225bc15c896506f60f1c20c841728961fe4aa8880b1281165614d88690b76067c20c84170f32174c2ca4393930e0e4c43449078eee1dd411049018a0658d243cc5710df1201e1ec891c8df3172437c463b817621aa158c3ed0bca240430841b7a43e026430d848510f1020e0db8129010618d415880610c752006374830883b7179412381da8c8f115c30dc099013e00822a2c4572dad14960e083992881105645e88bb24be5b5a209c081032a538c01a80208107179428185cb034a07548ad8cf9048e0ea40414389817e201a14dc29b071226ea1c5c2e923b50e261c5890d12560e241e589d110d2174c3cc84131282068420a89a90b9a10044bb80fb0c8e15144b78ae5136110564e883e90716243443485d30f3216e4400814112ed104e20985e507da105431486110b0e03ec4d886350a8a46443dc8d8087130e2c4e888690ba624ac4c3890d0f5a14944d485b907120db44bb45258f5a174c29289b9136114962e689330a490e2e43489d10c361ea41c5892b053626ec48389871392387497593b100ea25042e682fd12ca26a46f5895a920f0e2c4c3892b023e03ec14d89d110d226ec2e987991c3a26c44a081a10a89186e1c589d110d224ac14d89bb0c36046c08789071282055c22149078c36047c07d85d30f3206842a289b08c37174c3cc8419082e261c70e92eb128216d42e681a1135220e444c868e8717274443487ad0ba61e64495829b1376186c48389b10b6e0e2c1c4894106c64322483c57120c5186e3d685d301f6047c4d88525882610642db852519c510562f28413082a18441f690990102161c30d8041206a155481849018c6a161a47fd5270575221617e961c8fb3055c2bb811d1a25137e285815b022a4b9a1c8c7af0c4d0a6e495839109be0a6c20984191352270c27285d10b721f6407d811f13625bdc28a47d98536270c2dc85d109ca104c20b87d90bde2264438848d0126256c1e881bc8fb30a6c4e185b90ba2139420984170fb1137e1c884df11fe250408f81c1243e221247fc8690ba2137c4a089b1261216dc8a4896f12b60f044bb88ff130e0ba41eb839323b523fe90f88b387da0cb226fc8690ba225dc20c841509bd2216a0d839b0132044c2428021073215f443cd4e303a5218e1f782b303a515162098419082e16dc43143918a8a24321c5c419082e068498043898832105c2f88391112e0e2c1c4883c8a8b15140a3897690df21bc0fc43938f5a27421c8c419082e251c1c88393260115164348415083217442a2888510ca104c7c2899490df141c15d42398472482a321c3cb07da190a435c253118918a61e583ed0c5121a614d89c290c30fb400992ea8fb302242468871256516fe3d683fa86bb08341ae429b93a20a6c48a87990fb2175c437819f0b7e2184434892f02761dc45d1893490c31f642eb8799122a21bc2df819f11661fe4430939d12e1218643783e90fb2175c3cc89150b7e067c45987f91a3624e443c886110d60a6c2098419082a11c4434851500d604ec0a680fb12020dfc0c9486f923223fc3ec886b0536104c20b89a912564dec3108089128212340d0893910dd23fe3ec85d7053624542da85bd0bbe246430089250c4224ec1f489170afe241a3ecc7d9137521ae43585b51a6d21ae4ca84db24ae27442e385c5127e136c3ec886b0bae13844ce486b8f320a6c48a87d90826106420b886b10fa14544a6813b17462424493891327de050c47f4909922a106420984170f3221ac43e851502062424497877127de2402484c7d927de) (ReplayFast.packedGroup 6 0x26241fb49699942316c5e28939164225848a48c8892c334748aa88970baa16e449f4939994225846449149158616ec1df89391949258665085b909ca25844b48ac292c3328405c8ca509ca16e43a783bb00263012246c96107924e4c6508ca309de2f142468b210baa02ec1f28d2500e231e2246c0b9091a25864b08ca1194613bc62d9149158616ec4b4c3bf12d126161fe8981ac6621224b0cca1194613bc64485b912c226045908985178a341c652498183b2322465085b9194613bc4c08bc492c332846518c5b0f5e258459085d51c16228c42583ff13130dac619496192c226162dc84ef1303081c652497780ae05a24a6c03b0339013e3c8804f0f2d08b62e3890d07a208b4200800f129124ee9ef80b8922b0dfc8c38914921b0f44ab841b786fe461a089c57d0382047ca0d839b022606da46dc61b232103e604b859902aa121407c48c985f64ec2444c3cb0fa51fd61e487d386fe5702307c2f70c1d1ef63de88888f67086431286190eca55b2317c5e7243e17341c492c70fea33e22ded4bb09ab49e4a22448d86fe5c52140c27b05020eda105c59728e106c61778c5a8173062448c81b118b60bbc51e81b118b602e46448189194a1eac65181190416325c63c82c31585082e05c81b118b606246448a3d04162c841ed87b3178a32943d58ca30bb6177c374811909ea325c63c85bd084a01bc270862f1a4a2e0c058809309aa261c23a87d110e212323d9c20b164228f464480bb194a202c3fe87d5132e31e2105ca3d0362316c644820b15860efca7487d7108632941ee87b28417082c1f781890bc228f40d88c5b19120a6c49488e90b0e2e0c48684db016204ec0498c0501ca0dcc3e987e52d6631e2105ca3d0362316c6448bc507b2082c56183bf29d21f5c42187b386ee0fda105c1b118b602e40c48ca50f564e8c65141b1947a06c43d98b2111922b0c16d8bc5194a24ec10548c98362232443b47b383620b3c1f6840d0792082a0d8cc89147a06240d88b210f662f1465288c9158602442e0893b1706508c46d87f09277105c602880f186523266448a3d03124dec03a93bb2b62328c44f8b830d961aaca4c47b38176329440587fd0faa177c4c485c726f6180c04484db12fd06c60ec87b2817302e462d82ef0172316c0d88b211192329246dc7d511b5232651e85db129906c651e80b918b632240c481b105d20b7c5c18bc50536329456183dd127629aa0d8c189147a322405c8c5b12c2201c56185c70362496465141b1900e2b0c0d88977170506c68a38089186644f442387d5130a31e205ccc89147a23245908ca503620b3c43b8981158602442e080b904170b9c5c140b987d6096c05c91871052082c1b187eb036a0e14aee8c3293030fac167919690ef0b6c5e241b1991223246528a3d031226641f58981158602440d88877194506c66448189147a23245908ca51332260456185c101221bc427381b117061a0605586cb0d0106c64bf80b107d6096c17b849310521b443e787eb29ba03a40b681b09303322403a8ca327762e0c355898093332c845e2891710161ff43ea93a313132b0c04888db930e31e2464ca3d031218844c48ac290ef3c9c0558f5090db1b7c464886c8eab1d5446d8876856b03e4010429b8b8e0ad2018c29b006103fe14d80fe80070a6c001486d853621b2444c29b1111215e14d88568c2f0a6c30b4877853621da3dec29b0f791ede14d87b6932f01bca0b49958d8254ea4c9c1310e6d263e28e81f8931701bc69242bf85f60fac12d84f50dd21cdc34a947c815b02b415f49898bc21bdc9c481331f4a04040818bfe8b2715e469a42c3812213842c9426987de069c36083cd04b60be407e82c328ce09a4050826322da355a4c3c06f2c412616037959093034eecad040e3816a4dd4071497fa2f202d2317c3d10c5e01f47824967a25a59cc887491da6aa1ee447341898312328211cc2f9134d062648e8967147a062462d8239194625f617a87af12e24d324bcc4812a8925de35580931bc125d617a948f12e3212441f83908473316c51e8ca504722f144ae94d101da32245c185b912df0ba438e423987ba1eb42e982df0bce25bc5c1948f108221248a8883f0f4a1d4c67186d11912325ca1280c5017e0e2404f823892df1eb416f965119121d4c451884b2699259e0c4891d18b62b0c2dd83bf12ce328c27782f512d31d3c6524967994a0efc2dd8967178a2574177874e92cf16ec1df82df127324e43a7496586164ed20c4c1891941258e1b7964e87eb54b41fa440fa41a4ed20c4c91d194a0624651840f12c307645e2495b980a0f2c5c195c91039103e27783e7081e16ec2db85e7158618a464b4189947a24744ad82fb03125874561418992ba03b40c4495d89ca534464441899706023c15c8c0503121baa4adc91d0f670fb42f385870f66456a14fc0e9053e038a4a9c2fd0515253e2dd8ac28f672f1451e8c330f665004a80491d923a32824a0c36d1b0d2476590891d128232924a6c1611865250662d87ad0baa28f44a78b83129a250444b91551a7230ca4a7cc5b0f5a28f41de894d91c630ca4a0c3bf07762b0c60291491c8a3224b1e893f89ca17ba49dc36d186524ce3f080d101bb033c06e964892572c8c5908c5b178a32943d68d4b1a3a245c1df83bd22aa2b0c5c188972ca21d4c644491d9942))) (q (ReplayFast.packedGroup 6 0x30044d08bf2937758f42ea85f1113a2194a148a0f146a28e451783bb09ca350c21280d308e101de021914900ee596c2b789b30baa17cc480889680ef259c02191491896363c44b915522a2347405a95ad1b824ffc05887670da201dc4c449b389d659fa4c4cc4b1b1e225c8a893ff0da237043b391552b5a04ec05a80b111361f9444e8865131226ca4dbc1050a3501de09d8967008617a4a93948d136e0504955845700ee303c0378ec6936f45244fd89b72556345422b859b0b6126de4fd86fd2c3603f42b449b397c628245f092ab088e2f7c4d0c4251f0926761778d4292d3175405d8d4b2c920eec2728bfa92cf15dc83147cd88ae3caa078c9150041010e078896700862cb48a487cd1c8a279458c83dd0b72106c451884b0c2a2bc23e6d14913ca2c648a4834b22922bc458f8d7b161e109481f434b92d20f742e982b787762672078c967160e010e8a4804309de1bc42f4956880871f344d0804301e2549c60640f188863032021c5e522920f440d2831b13660fbc12d82b322b602740de86e7008616741468999076e0adc61d80f107020d2a4d9d6e7148e26c630a8849107e26ae2fa89a989ca32524d0c7cd103e0f444d0809d2a4e06f402189a903b2268a4d4d14907a2265c4cc8c3b06ca269e1c0902e93431f3415989a10566207c22189a3941e30042e98ce31146212c5cb82df227a2f6a4d0c81f2292265eb1e83bb07ba174c4cb8a35133b0dcc4a3499787760f74272841b0e9e228c16f884b0c2a280a3e6cc69132e207c8a483d10f9a0274a9381bd17c22f8c5048037008a2f7c03795309333096c17c828c8f9b265c8a4881f088626745f144438bca137c359844313321f324cec5e517c2282421f8bdf00de109481a8eb5133701dc8f7805503a926661d2952912590ace2f283ef22b6161c0ad82b2932f207c8a4963d1b1e226c3f28989944625d662b8c19020a0da44018c4692d316dc2dc8b1292cf452443b8685160e2c6459684e50b722bc41ee85d307760bbc8ee495d841a0d5a4adc5030b92337249dc4570acd054e0a98020927310944b3492b965a245e3d48b28922b054c087819691ff0bf49d04877aa4e21da478c92d076d21de08e811127f6025c010815910eb15dc6894863948e1ea4521481f87a2172c2b786e7010610023f0c2bb02ba091c49689788f9b25e412346b389be23fa342c90d02a902062bb890d2886055c7958d2924ba01842cc802101021b9a0aad4410746510c0ab80bf02aa2524a0846818baa1f3468e46738022001409a46419a3a02ec87f4025806e0092242d1cb0a350e3e91b93e886ab0dcc08086b286a7587c3e8435187760dcc08282ab87ee09de3f4880284ab004422d41f38122246a0f8c09d0041079e0f881f30f7906c61de84ef0b72024c35581e71c16163424888751096207c0d841e7877a22644518817109606c60d8838f2ddd06c604986ab04ed054603680d186ea05ea05cc0b901a205440d88b8305aa2f1417688c9194506c605c815101a221dc1e487d305e6328a0a8c1b101a1044e342877880570fbc12d83d1121a00ac43182b3090a551c8ad402b82a2043c01540d181a224ec08940d1822624640f38ac301a22e0c651808f0d0232220f3cca3022603445c180b9282a30140f386210796329459082550fc22f1212ac3e903421e641e082530dae02ec12a936c83cf316c0688b830172044ca0a8c050782328c65283dd0f565bbc4208843108e21c43ea87c918f213b40f381d916422e7464486ab01261904247846d01d1079e6518bc504a61b5c1a88c328227034405c8ca10226079c15588c9194a1e645c18ac3288a1fac8aa9143078a067c5e2825307ce34741cb8b2118660c2c37b8c048557044c05c83cb03ce1f4c08980b9194203445c18bc5194a1e641f381f5164206846f58d1d19121fe49848c052c3e09561858c3283eb0fb4a0341e79942034465285d30ce6044c05c80d1170632846518ca5042e079c5e28e33192e16dc2e984ef0be6225c8a881d916424ffc368891512b5079e2e984ef0dae094c20e91ad03ce23c435580bb0fae322459094450c5e2b0a089cca101a22e0c05c8c5b055632943d683dd291e210c42487d7107e51143a98ac31912245c65087ad07ba523c420915502262c8405a85d322a21e9405985f700960a6442193e10cd6211c40888170de20ef44db8c331b0605243b5835306aa095436f88c710ae1edc04681f504ea18e412541138f5a0f74a478849107e1d4c64488430fae5114561895d07de1c742db8113192d245e317892a855703445c18c5b1942328c3d78ca507ba25d2068c0b901a24ecc05c80d107920aac3f0c3eb27810aae65180b901a232945e286d7045a2c8405d880b0ffa209c619820d055508b61e48c3481a3034405c93df18b6034405c8ca3045a32941ee87ab0fc22b0c1df894307fa322442081d9173a2c823f0c7ab07ba50548a39149180a022464483bb09ce0ff442387d5285e31e2116cca318b6034405c8bc5045a32943d58916845b0f641168ac3194a1eac2bf89431a6a3222246c3c30369034624680d105fa4ec405c40d1891a328462d893901da2c8465287ad12d21d4c6448239158603443f049698f5a175444b88a322aa454442585f727c20ffc1a68c329273328462d8bc507b224e45908d1d22aa21044b48ac3077e) (q (ReplayFast.packedGroup 6 0x55c4348a170d76088412f916693a726c4ab28baf27a526c62fa84ef193926ae2f989978ba632524c4c89722aa347452a496989de13945584907920e228c425804311fa2a52483c043118717d42758aa890bb351c555431185be0c4235ac6d12ab9173e2dd8932899f16ec55044a18ade1c3c20ac56f0eee274a1acc437014212ba1a5cc0d193e574456543398ba6230a10fd35d052103763b2878c819b11e427984ce80ef03342f180770a0603742e486c109e62ed49f48da51b46126206ec077019a011c2b7850300860d644b44077819a010c03b80dd09e6415cb3c84eb15da311a06ec07701ba31a44b38989160d03764b385e9008601dc06680dd0ba6173cb4c8da31b4a178c19c84db0be6418c681889711321d9c8aa87d7082a4d242b585a9284e0d2c52a40dd91820be480e89672d322cb41ed80dd148e53e4b5789b1151101de066821f09e6010c07683390aee103c3688077188e13ac8984077808659e403b85d307ba473c3d284eb11f245bc42583fd05be2eca207c4f30d82178c9428de70e5e031434b890710b90ce6099905709423e9203bc0771901087e0219699019a03b419c8c691756103c2bb8157142e0f9c4d991cf19ea44c43b3856708ae13047c5821f054a42da207cc570266288c7d28103020a29f219cc0cd01da010c20789970aee055c50b85d32d321ad419c967d0be6225c8a886890ece49743ca85090d2e15a2207c40f0776269c44c89aa934f1f5c02f4969808e15bc4b494212d12140c2f189a713ae225c7078b0693af26cc2f949a7961231445d6898189ca1a024b4d689008e23044c083bf12d2232c4998ae316160b7c275874e92d32bc44b48b9693032a1c02388c12d1226044b48a78930329445258a4f09ba0b7c0f448c1ad122b2c4998b1b100e2baa207c9d715110d66460925d0ece5a241ac89b3081e174c4d3440f98a22fa45518c1b175a242c1858367081d0d66b4483590ba64f8447b883f2cfa17ca1acd6e71302275c1ac837114d50d665dc83591859275e5fe88071731260653d8a89152e0d66106835891835a242b78981136627f42e98c47142217cc44b889b22a21f943d187670e1e04ec4eb8a2311822f9a4ebca7d1516275c1b496b293fb28945f4870915452606b7396891302174c4fe84eb0be6226445187d71096282ca7483bf0e9e289e16f8bb69417277468b8a8693fb5a248b789fd09ca58fc5528a2717d60b7c4a249fd8ba617cc3a7889905be1f5c4fe8a6d1ce22e4a4c0d6e71352282c4c083fb077e2b2a576cb0f12662aa24e5d4e91631269e2f98a1119d9217636081570aee475c5b1809b01422ed23a8c4eb18e91ad62e996790bd2212441f85f30836236219cc3630671105609d84152b5a2954583834b93ca53a41a58aec882b2cb420a8c688cdf45548a88557816a1ad49ff454b89ca2c2a250c4eb0ccd0336066849b8bd236946d1895f178d114e2f48bc8819b259c066444d889a114c22f875088a741142368eb6889b40c481b84671d69026e15d809a8897126c01d946120ad0d1e0d494a2829f0e6414640518a7a112c226866f00a2155a066cda5008604cc2f1853d20c62ffc23c8c3520ae3e946d1866713963f24066904d029e41e43bf854b20d616cc22f849b207d053e028845310ba0d1c0a789a6819b368c23c8da50a9e13042508f7d1ea203348d149cb9b4636942aa854d209a126c81f84612345026e4e5809b004130d627584ef18f92ffe2f48bc697db0f4401081f10236071238cc71913fd2f8e4e481bc97c30f442004bdf8baa591a5e4c4f9137e413a5e3c9bf2ad11c660d285cd014611e438c4baf85be0bd45004b85828234223f0c7e106652b9e17a82df15cd155e00d85571f912dce27784e5189916fe1ee88971146360c42585be96872d0c8e24b638b324cba5a1d3cf29790cc61d583308d771b0c35d82209397272c0104b4187ba345a561c7810acd29fe69d85f4936b3c640f189b5221128ae1ee8a1187ce5baa4e4c0971391282e5058a1d06ca2842514c2bb0a16132cb6b4a1788aa1ddc2b345658d7e113c2b2850904d61d9434a878c94170db41b98bdc93b317d4a1980e8852b000414a46a38d46379a4e9c5030916241c4e8c4352e1d272e4968db69393027412349c59b4a0edc18c87430c3a189434c878e93830ddc19c49a38b36021a4cbc997134526f6284874a937758ecb6b48fd85de34aa45ec3bb11f922ee28188bb2dad054e0ac815283e3025c0f8407789d6415a021c0432292259c03b8c69137a391452388bd121316e464a48bd8baa22f44dd87670be613945fe8909185926f6021896700ee31a44e083db0baa45242f4963d148e26f444b91550bee477c0e6813b016230b42728d7b2ad21bf6a4689c30eee1b9437e49c384d615a434b95389383452420ac3db0baa58f45238415137b338c2f984e5190d26ee1ed85d5082b225c45191551096477c30a8bdc80ef010c03b82b58ade140c20a407780ee010c1f489670baa4524b1e89bb2a4e418c13c94290be233d49e4813b016222743b386d110ca0ad4b7a92ab088e30ac61889a118450ad61f493c90da233d43b39429017602c413c813b2556280c22b85491a2a140465d82b493774524b1e83e90baa09e4a1485f119ea4f2409d80b1113a228c3b386d110ca212c95584471376345c5fd83e91a2e) (ReplayFast.packedGroup 6 0x400c46b8eb886631e443ca864d066103c602183c9038642647b880fd0b964ad4012803708ae15dc1bf80f0868b48c42a8876526c61e3a02ed22900ba24ea198c5e30f2a158422a869883fb096c17b9187051a07f44e64317a2922ffa114d4832d0204d20fec2930cae0a320fdc5ab0e920eda043c02103e2021a093c5b9176d03f612e897881c70f0c55040438662010c07e84f32ca208a42e98c47154213ac03880e318ae07ec0938be681c713cc0238bab1222038c42f8b0683f716ec5184127868a01f475c40e3834e36344af404381fa049c0218c4f0b72139419880e3068a07ec6fa8b0707d2336c0a08c1883f750845848a250bde225c8aa91df1835038e07e81272842313c2dc84e517ce038c18b8aa081c703f45f3822901c607ec07e8be70452038c2bb8127160e0f44a108c4f0b7213941988c5703fa345417c86e9081e578c62386a70e4e24e2207c5770bc61cc42b2890d02a507f65d588bf1015038e09380fd00862c1c1e89421189e13941988df503fa315c2e5804703862eac04480bb01c601bc62341fd8b72139415941fb9b8a2d0a093c1272d12010c07e8c4f09ca0cc4076840f291a0d140fe8df50ba62a84048868703f6315a0fec331068a523407e8c4f087631640fdc56f03f6542434b81fd046d0d161be8577068910ee5518a250586311a207c0fd024e08a42e9968915422f9c6278317ae02242a114c0fd18d1049e07e83310086049c11489b3081d08a66e2822903f61dd4901831707461f82114c56f0d2e1d743c682290f2d103eb1e868518d2315c5f385d31bea0ace08284850bdd07ce3f2851a81fb0cc407e80430f5a13ccb288c81159613ac03885bb05de0acca6881f3291a11f4a7d869703fa51ea159cb2d0baa217c80882f917a507ce60683712ca22b2c1df94d117a60f644a283f7148e210c20781570fae1b84250834a81fb010c3d6833105662cb421d8c0d07b6325427280fd15ca011c56581f317a503f61e685d5192a16e42728cdb0bde04ec44b9155039a34740588bd30dfa096c07e82f926a510ee02187ad05662cb42ea8c950b7213941dd843b2e02017a21dc0430f5a0acc59683310f5a32542dc84e508760eec22787770eea30fc2b483650d2e0d445e982f92c0d10ee3d6843b187d110e1b8835088770eec1ed836506a22f4c68a8cdb02760504523857723ae3cac5b1845717d90d461ed843a8567010c3d68c95066203b45e982df07b20d446068c3f024e2b2c1df94e90fae210c1fb836306da0d142bb8a46824f110c572948d079a027409381c5093a0acc22a86b32a39127637282b38566270a1a8c7ad01da2f4c1ec82df07760d4402f87d710860fdc1b28c3e86a30eec3d680ed17a60f6416f83510ece30fc1b2830b2bad0d460768bd307b20b7c0408a4706a2207c64f435186a2320221dc2df087504b6096849c8a4734742ea88be86630cc4021849d98d21ea4632443ba66e3472198c043025b1eb43d78caa80ef140c2b792ee8087010c028c56f20c5010e021812d00ee523407e847d00a104b60218077291a04b41e681d91b4a418c2bb8bff100e17d482b889700fa31946348ec708761e2c3c2902f045e40348e3867b2d8a0cfc1a186bb22da0cc221dc4790bc65234291843b1bce5254110849d08aa1134a138afe8a470f340fe86c32a72127c98c40438086241c03b948d08fa07f434b90630aee01f4291490780ee010c028c05120c5010e0968043100e59e46348c65040e2eaa06bc5990b2e035a460cc1318221094607480789de1d8e2758c448d471b44b1b469385f22652330c34705c918f62cc939a86634a4419845239d8e3fe411f906a80a31bc4a46856f0566270c330869508aa40fc835904d0c7a117c34991f900a111f62f1856908370d2422a80cc868b10cca46841b068910ce3af86970f2d106e3bb8568868b1e443ca875f0d2a15a2159c43d0cb22b7a12fc76313a104b612f8345008e097c03b8761068a15bca468503025a5c3c21a81fb81d615a2096c043025a5a240fd89331632201c57441fb9182174cb4481fb2d6a17ca0fdc98914f104b612f856f00ee0f3402185e5068a10cc20d825b07de0be4159915b03f6379409644338bca069c2b787610a064a6c2e4970f111e369429186a308fa091c250441b8ade523407585692a1207f4a7e839180fa10ca1a2c49b04bf0d1412f890700ee52341c880fd05f2098c20d8de704421a54afc441b8b7624cc20d88990fae272a20dc5bb12662c6420d8b2c8723097c48385bb12660efc1c887bf07fa0bd459447bf87ba112e1eb8afc8723212441f85bb12660efc1c885d30f7e2ca21c8c39116550d1612f89070b7624cc1df89d3068a0c4457583dd08950d1648389d310861f5c4d586c100ee241c27983449357212441f89ab1085274e48385bb1266097c57393d284bf097c07689d293af108c25749d384be5b9c225c077120e0efc4eb86c109e60d143eb89d2868b16ec1e696af227e022407d92af095e4d7499f93f9068a112c8af49d7877e275c44c88a30fae212ca748a2707f9275e1df89ab13a7210c17783fc935716ec3eb94e92cfa26aa12fc1d904bd21a617a874e84bf241c1df96e704be228c425886884bf5b9c48383bf04be21a61fe82f505be2f3a12fcbff10861f5c483913f01f616ecb57808900ee52341e689d30aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4ca47471d87860c2cac146fd848e161a2c6c9870b721f443ea8871113a12442c685ee8ccb199438e86fd004a19945b3471d8cca1c7463485d314461c9c04985b90436261c62347278cca313a38ec02516cd1bf616a8baa8ccb0094b7386650f5a32545c88a47187e0ba41de809306da0fdc42387d50df3261c640466585de009433285b90df21d4c38e88a313ee22e45ac46f9adce1acca478a47108e1bbe3ea92168d6700945c84665adce009435996892cda1d3c33246b3992a2de451a8c2b176e1c741b6858b2c7a23ac572830b17f51a363468ba905da2cc2346c2e305aa2d92343d15b074a268c67c466785ea0b7c1748b3a8ccb2dec55a8d1918a1002e075800a88a712a422983b08b3f46642cf96d683b75004aa581da8b5b1d1c478459fa332488a27fc79d2b1112768da8de5051d126e2e484350a65086610c93cd0cf61cc223ec5232dd2336a113d005044e3fc2229c6a71bbd10ee122819c868b35bc14643318c96576a0edd51103b50af62dd8a78850732544858c0c84f700ec01b85328453015c02d93b88087178c43c402580864eeca89804304520cc42f485770f1601fc03e843b0ade0bf427c82bd0efe1e14012970708f2178c142828326ba37dca6d84d90ad61bdc98540258bd2010c1148577004a0cc43c5807f05fa10ec27c847909b6178c03e82cf0efe15bcb3c834504f6218c03682bd08fa136215ec78b08aa114a13dc2fd09f2178c2bb807d0efe1e2c1e482bd050a09ec1418de91c7a4c7488894db08aa0024002859f0ad636144e2443b845215dc02183310f1601fc03e82fd087601f427f443b90c61b1c03684eb1d710cc6114857700860cc417e843a866308a42bb83310d0d11f605880e70fa21f543eb889d0bde174c1a54331866208a42bb843b80fa11f2198c2290aee010c03e878906f615bc012951302661a344318dcb00da0a1498e8ebf1d6a3a6475e8ec30e06144464e4235846a4224850822721b908ae16d8ae88453010c114807f008608ac1e4822906621a5c34a87810f0e15a44de83a308190e9eaf082928663010c1bf807d04521272115c043045201fc115804306fe0dec1e48229004a10341d383a90bd213e44af86668457010c114950906fe01f4198807d0dde42c478e822b21b50cc627784eb145a2ec4aab8c20864f3fbc1938ef7044a429a193c23b1db508a602182fd0cca0c9c11485030d860cc2114c49b0452199419385e300860bf42f486c30f220cc4359864d0b3216ac2d684f911be1a6450b867b1b7a5a04a63805d2376536c142843b0d8f17a4b078c7c887701c421d46c38eee1b1a359c791066219342d4869908aa19d4a8544ff857a0a0c359449b84521994193804305fa17a427f864d0ef61a6419884550cea19ec2cc85a92c76542c02e94c709f20af414294ee864f178c02182fd004a0dec1bf849b10c6199c193807d00da140c23c85c9197232dc2d9449b80860bf4012849b0ccd1aeeab082318d7608c486346bb9fe6088c803444580761112332c0430d861e54a8487770f2e178c17e85e90dfa1aec245879d0df2199235dc6fd0d86542411487272aea531c39f87950eee1aec3a495090fc2207c83f82312129207e11e822321651f8639f87950eee1aec3a495092ac11d2613d82832cd64d7401c94db1b6e054cb6b472780861b0ca8482fd0bd2199627c89bf0cc91bf6361950900fa55d2361d50900860dfc361440388063272114c04307da0f24114840a8ddf01f4431806d1e2d08a6a8482288d673b1c7a880db20ad08a6021802505fa38741bd86670a0617941f68587034e1bf43c386ef19a2218c2e482288ccf01f435981331d8e3e9403886668dfb010c70e86c385fa1b0a377cda512be2ffa361c07d0d1a1ace431806d1d751a36806906b04663b1a343c07d2a2655d2342c1711d31199682890230462400a0b3c1671d75195e30c92f483f716b40fd46498c3a159631286988aa34cec2b3449daa12192224bcf9d20be144481a44939b06409223ed5130c91114e6f4880488a31d7424b431780da1142024c5b914690096021802505fa4e84012804305fa012403f41398e7e1992024c0252ca2010c17e93b1034a01f4024856f0b96011c6e295090272114c036849d01d615bc2f18eeb10b6489c25b84b92c56214413587810e6104e60238a2f14060b6c2b794f08093010c01282fd276201f41b196510bc622140d283c9062e096c1f586e903f6124c024947d018e46ac8c9867b0c3215ac39b8139087a04ec93091a709b64efc1db89990c260224517890300da22dc66f4451a0f6114423e43178086009417e93b100fa544c18b878b0c9111f64b58ec8862f010c012951305fa4ec403e888507920c5c23e868d013a01b4776849dad3e38f4b4a43178bc60c5a23ed51305fa1a3451780711dda5a7caef969488a71394275963f2aae307218bd30b0aca5464afe8457158500968a48317004a21dc193443b8dde3b72012d1490049100e3d48c9e83fb0f240fe4025862e010c01293b1064f218c114c5e909f208a2012c5e909f2010c17b831729f60094141832708a615dc03e8804864f010c1bf8863045326fc03e80f180da3ae2012c04305ee0f2407881c3213253ec2cc85cb004a4c841148577066226fca6386cd2d51009602182f70bc6100c1bf8229004a161c19389bf081f) (ReplayFast.packedGroup 6 0x174c2f9889d0faa485c0128ada89231a3c4df868f0d4616e42ea85f3113a1f243ea889910e217a438b8093092232aa38bc0250b7217542f9889722aa477c5ad46a38d1e16e42ea85f3113a1f5490b85b90baa17cc44b9155016a45449ff8dc10cd61b4405895ad027a17a43cc91df113a21940d080250a7a07acb0d844708ea20f439e877311c2068c4d08b4e89231aac176849101ca1c5c23a86a28d1f1a3c508868f004a22743ea84e50df3485c56d468f8b72175434785d5004a014444b88a322aa212c8ef86f909ca207c4ca899116b11be62ea889722aa477c17d86f8949345448aa95ad1ada04eca6f46f9a2a2455437c8c3e942359d42fa49cb89ba138c5864903960e1eb459648d994aa37f456d426d86ee09b23f9cacb0f522b2237ccd6d232607aa377d1df18751ace44b889922aa1f5c8ef89ca8d4b225c44c91550fae477c7388bdc868b02241a2466587be0834b05422b868e0082028c05104562eda1a9cbd30f522f3a115c05117a600940288a030b7219942e98b3d09ca024c1a9822b15d21a94b0e422b80a22e7c1f18a030b7208aa352c2cf0e3a2eca1a9c4e5004a2cf45018a791bfa1bbc3f8422b82820d4c5d9405180a208ac2f585830cca0124b448a11125e597a115c22b192a08ac523866504561a944d486b305aa024c37c8b2d07da1794990858706c604ec48146f984562b2c1158025035a35941cb87f10faa1fcc16a86f88fe700941158b908d4b08ac4d48522872f37f45c8422b80a21ea41158c91004a08ac1f385d30f32199451a8b791856292458c83ed072e32143528bfb06f64c840ed80ab15660dbc106808f1ea91a9651a85e911b20aca314c19f0fe6508a1cbc5e507da2de412986291566067ca1183c522860e5c18586a517f5292611585d30bd2202c8aa889711b217ba4c3cc2b16f22acc4538bfa922f0504615422b80a2199411580250f52290c5c68deb122e13943d48b8d0602587490b8ac92cee1f421a9c4dd19b508ae01283530ba61994272898706f64c84115498780fa014427285e3004a19941a983cb0ba6261caca86292c3a4c8405894012b920b3c52483e70ba617bc44b882124761e7c00d87830f023542524cb4913ee0acc5bf498789ca00942e9822b930e174c6f5809304562c3c38e89e4930f2b6c49789f68e3b086c4c3435387ce174c3cc866514920094055835309ca1c744ee89cd93ee5c046fe471d89ca174c2f78899113a1f5c3ea871d14ce2734554471d9bfa2dbc161c2c316fd0d4e01283ed0ade1a941a98a0f13ba27dc50d871d12150d4e4908a9514ce2aa454382d50126261c1858d0b06a5248627289208d4b03ac2b7948d078e0dec3b0828b0866522c3cb834904420eac39486a4924331b42f789211691292652489e5004a37ac4fb4a49804a292c5248a55161e0b0c58f4a4f98ea57445f94a4b804a15bc0558a4914aa02447a34a49949213742914a4995522dbcadb8c2286bb0dbc1ae4a2787ce1e64aea49c383de09c2028c05113862eda508c5e5144d270e0288c950cca28442f196891386289e314963c942301445088a34943f325400c8c909423014464a85d30cca28442f180510bd217c444e87d5143e5654b0e8c6f11b202c416795aa943f0144b218b18942300940288b79156600940ddc0ab0375270eb2f82b5ac7a0ad4b44458d88660d22028c4e500a2270c508809314062f3c17686ab0b1a2eca508c9c3004a2cf24e1c0510cca270c359809305aa16e434085f5286a02c4308889d0faa287a4e1c0250b72174c1038681165217945c6807b8b7217cc44e87d505aa024c4e1405180a22f4c01280510ea622743ea8b3d242e280a028c665004a16e42fa8899113a1f5c3ea8a2707da014403d8a49172101461f685f5113a1f5444c87d7004a014403dc3cb2c3a1bdc82b807d0e5a076cae4807a80a316e4524805114212926a1182d5012627744c38aa894230fb40128a1106f6076c03e89f71492024438f8b7e9493297c52d8a2d80de3e02513c5f5113a1f5401285b90d022b6c50fc2d5012627944c38b0e9423299c4658b489417024c52449e78be6174c59647098e12279a4efca972dea277a4fec6ab13ed274e3558ada93a35bd461d49cd80de024c16a80e88e13295c3848af293972a5c6fe8b5a83d745448aa85e3284e56b40f58dc0938b174c2f9889722aa178ca1391cd2b5a07ae2d481ea938703944d5c0b12b2922ee048809314b105765d096f515d5002e0d285cb117626ac27f815d0902002a332d67d0cc926f61de8b788c3f05bc30f492d89d6375a043c92d010d0ce63d68338917715bc45d497983525892318c7af0c61252608d89488d1b17744bc46678cce1a324d5c1a52c4d268e3cd8e0281831714060435b87c60d6a316c7ad0c59266609691d281c70eec071499587b61efa4c4c02501710ec617b920e848319141204345a30e096c1f582f707620f241a249798af236ba1adc14706b523962e188e492d70f1455c494587b6334a49cc5bb0bdd1d26420874892671374640491189ba28ba483c4e311e3137463e48d786da30aa45fc5d5117322642f848b789ba311a43cd6f518311c760cf871c90ef16ec2dc8a6e885710ac21487bc90b7228c425874890a3287c8ef8c10903f596c2ea85f3112e455451191df18311f8616989f48e930b649a6472787b2)) (q (ReplayFast.packedGroup 6 0x2c45781b50436185c62e881f09ca272a351c1470ee245c230bc00b0dee02e437c86a3126617442dc85ef113a1f5490b861716951a8e2dc84e50d4522de0f7820d1fc91a8e2e885ef112e20bc43f88d9116e1a8a46ccc0106b630c237cc3cb07da172cac69471104a074a10dc8af04350e5e1b7896c8437002c05c89a501722c8c27285b90bde225c44e91550faa181c37c41b5915e00b40058397043606d245bc771028e47aa0dacc5d1542207c2dc8095078a06d43eb8899116d086e00580b90ba21bdc2dc88d914ce139410d48d98b7224821cbc8af001623646b280b90156058c1cb8f3891b32c8c2dc80b9127e225c44c91550fae181c46c48e189ca5c02457c00b138222bc62d8c5d11c122de45b85ee915f22141f680b912a616e427285d10bde22bc2e885ef18da226c4e28bda9383002c59185e9031227044d2c5b9165a30fc0a183e1134927062dc89c115f613942f7889b138b1f9414149c18b72050c1f489a589ca336a4cbc7ff11ee1f8a1c1c5ef19b60e0c1f08a9692bb1c9c5ac4917828e2bea483c5d10be118561ec861491c316e427285ef11361f941418c18915f226c3f2828315290bb61ef82ec90c31bac564485180a22c1a318c3730c6100b601684e50c7e17d23e1c3bd17211cae1de83bb16951c262e8885b0be118fe451884b138100b6016863f18d11a9600c8c648c7f002c01680b918ba16e42f8815d912e45446dc8c18805b00b40ae461785662e020aec5b90016057405c85d109ca17bc44d87e50c2e1bdc06846178b722cb42a3d6f5187d0e5e0a3814315f905ee0a1817a81a301b414180d102fa0dd45ee40d180da0a0c57e8bdd02860342176c36f12b90a0e0a381a282bb002c0ae8acb0172343c44c87d7072d057627285b9131217442f7889d0faa05741418acb082e024403680e905e60b6c5e8428391321f5c1418aca840f02446af415d8b72262427285d10bde226c3f288990fae0bf40ae83ed12a601fc1b1806d02f6051c54b890b17b9057617e89890ba213949d0815d0e1107761f68952805b00b4428407b8ee2151a016c00b0d4a23840ec80b9005a13942dc81dd012601ec5e782ed115e50d203dc4e50ba601ea0eecb8d040e2cf2016c4e50b72174c2f8889b0fca22743ea802c82fb21840be402d87961bdcb0e932120ae418cae4878b06c61e24392872b0f063fe4835907720e641bc00d81dd0c7e198c34d87690c2e1f0c90b806d005a05f2470c5b9001602e421385d30be21394352889d0faa1be2352c6a503b21a94272800b017216e42e985f1112e45446dc8885122d21860bd80fb02762182428c4e50ee616e42e985f1112e45446dc885111c22a5203dc5e700f523862dc85d30be2225c8a88db928762d62428c851120e1dcc2e985b90bda225c8a88db910a2265c54a841711c1265e2dc89179876081c5cf48e191962f6a428c2fd07924bc43524773801602e2352c00b017216e42e985f1112e45446dc842715f50e0e44c87d71ce21a945794345987a4e74595415d8b7217c444c87d71a7e01444ef86b30d4a0e0c0ae8345036911d67228c56884f0fa469f405187ca34fa005c491146a12443b9849108ea238401289bd001658f44cb8426801712440288475004a21446d2800a884f109c8ed48e187ba0f5c6164427928e0db42134851937a30ac58c88e31929109e1748b5080a3124442888e100a21eb455a405190a212444708025084e014448b81d914a1245e2ea83db12822a3a470c49110a21cf4248885100a2187c0ec85bb004a2b4c68c83d715ed214609e80250922014454c8b5f0b76508c3f5915510a207645804851827a12442ea88508ee711d439ec7ad1929187e1df85bb0baa0f6c2f889470c3e09e223ac491027a313a213c3bd077e298215ac3db077a250209ec491027a28d20d1c06d06de05ea09ec05103b2245c24881a3126a04f20d1c491192904f62488b190922245c64882b509de0fa40d085d30f3214f42f491cd239e2f7c4e285f30da21b5436980b1088e226444e961b10ca11d4b7a8279107204f439e877311c2068c4d28c6f10ae109c7c24987a8462dda49ac7a91921245e2488a3500a20bec1f58491122e465c15c8bfd2d122ad40128c2d114e2dea48bc05105720bec24889172c3a5a240128986922f014403a8051057212445598b19122e2fec49a95ac903f207c5c849a18d56319227dc4fb10791a3e17d961c892301440ec868f09222792245c0eb091524466fa8a248d1f12443478a468e3b01c4765468f8d1e1244431868f092237d4012849100a20fac17d82b907d21e640d089f71436283c272809305ce0c2c1e081ef12fe02c437482c904a24c0a347c4e509221a3c01285e909f21b2c52189fd20a51a3e248868f004a16e448885d50be6288c451884b138e27da347c49100a20fac17d82b9148e00942ea85b900a227dc48885f3112e283c50d83c12a091246248802515b62cb42e9809309ca16e4173871d161d12463478491134213942ea89cb8b72086e10d9216934300945c88025103f1eb45b3468f8d1e139424880250e2e485c2ea87cf22aa477c3e4cc3b0f5230fa38bd1af17211a3e02882fb004a01d434746a397b60acc618468f87d60a2c055868f1aca3cfc1738b908d1f1a3c04982e71e7d1a3e5338b49101e2d62248c68f0922272c2488b2d0b72) (q (ReplayFast.packedGroup 6 0x18ce3d683f301722624a4685e5103e30fc1de836d07ee210c3eb94451596137ca1684d189e60aec268942524821af431941f986ba0b7c0fc885b1a8e308c89e895d938a21120fcc2df034e02e44c485e503f2228c425913d12b907e66a38c810ba6338c63a85031b4a07e2323c13b2d6513462e685e508f20aec5da864709a115c603784eb13b110ee2b8843a8bb317242ec4731a7e64df43984663a11a4df498a937921ca4c3477142a99fde4fcc672424b861608349ce814d2b09084610882a90cc6092a4fec009000a05a2441d6e31e2d08ce7909135046642d241bcad703de2bba351c5d711061f8a001c8370005175e2eb86a29397429495490e68db7053436d939c91db0d9c47647db84a61c9c680955a8ccb208433247c586161e643e287db0f3e20cc9da402fa32658ec2bb85e3005e26ea452c3dd1149244e4898a488dab0efc36a41cf8ff2073a467c5c727291f862b993dc8dfb1bf43f08a208dfb0b8416b89ec874f1a5413583a6857f1a5c13141198bca1bf2018c0311482046446782bf146a00544f293a3148e176c4e549df94361dc451e49cb93ba280ca5d80bb0ff21ff43eb8827071a0e1c4628a1a925317849c44119948200c446789291446046451a44fb8bb606843cc84fb1c1d265e17794f492870dac1b88a0690e3265c9ce411985f213d408c8871147228bc21282ef128524a64948a34934b3774420897e8d7f1a5c35f873892ff0f6416c94f49253288c52080311406291c4bf89e505be0f7427a892913ba0efca7487d71086234c1fb497f9406176c16f8a2f09c201c442f494389c24332469c36b143523469ce8a1a919f290401888cf146909861ce826128e5233e4fb809309ea046451c8a2f00fa109427080711d224d547824871ace6472439c47018616365236ad5d106e214b233dc7711ad5025604a95871bf918de1ec836506162344068462b8c561c04b08462ba0321c44833448faa2652c213ac67b0cea462204ec2e3175e27ea018ca410062291c5218a3504ea1b2c4fb89fd012618ac4f2809d091e280a315c6211e99123e1f582750bbe123c9bd938f27da5b0401e93890c6d123e521827513ee28d404984e713ba1704a1187f10faa50c45174275948e290c51a93bb140602744f286211c6e1bdc4ee80b1141e024466291411215027617184e70bb602ec469897f13ba02249bd4031948e25b44a18a431482286c5118a3505ea00c44f2809d0d9627f49d59016813b171c0d283d105361b9c2008a03013a025c31583a91382454409f80b9139215cc51492dc80630bd451a84e714360f742ed8c39017226944fb89fd0126271c467897f1082210c36a86d3016e02cc8aa9151102e21c4ad68dc104ea123c0a4876b006126962ef8a1b134a270642088fc934b07ac22b85731c1e142c0f891469287250c4b6ca4714861eac5114943946a291c5218a2313ba0f744a14927924e291a49fc9e5148e28f4493cc391435235e46b8c4e868b050c1a248d986d20d161a28e70903b058c7e447a1828e050c57b46438c862a040828aac8c8704040818bf68c5b0f0c1b48fac86bb00b41ae8c9480f7174c1f1877100f6161467a44278b76109a1aec02d06ba1e84648862d2cb658f4b448e450c622fea316c7a12c7a5a24321862c8f4318b4016835d126a002c6448907112e4544648841d03b22eda316c02d06ba24d4005862d2cbe3244644860722aa249a316c02d06ba24d446c435d805a3254005802d06ba32242c285830c5a313c3d68c2b00f736e40a3807a8c5b0d74016862d0b0a58f43d0864316311e86005802d1912050c1f487a10ee230aa1aec35d005a32521aec81d0f5a00b40058c4f191224fc37b82b906ba2c6249fc00b005a32245fd8c2b028e0d6c12bc257034524863fd87e502a1207640e802d0016322431f890691b3002c6448427163120760168c950c5a2074016800b0172109c4908b18903b00b40058c89120e225c8a88db917ae241c44b91511b72109c6088af707962214ae4881d16a118b646c802d156632541bb862c91b323640168921005a2acc5fd89338dd604040f9c1f30fdd248637b8c4e91e3508c5bc48d9ad1200b458c88f111b200b462782b9192a0d760a186070ff62edc61588330ee20d72478c02d163223640168ab3192a0fa4b788bfa91b3002c0168c88915f0db45c244e386e60eec1fb421786da03461de83d91b3900b627280d1005a002c3d68ca50b721744103c5ef036b226c3f2817d850630fa068c02d036a04b406881b5005a002c10382170ba24c841b185b909ca17bc036889b0fca05f2103c00b115e138c2dc85e9031217442f7889d11361f543f28283152a01b410348af836a23c42f4800b031217440da85b90bde226c3f286b3850630ea23ec89b0fca0a0c57d40d1836a03421c1c14307d2336a1a2c10128f103460058b23005a034427285b90bde22743ea92170e2d0346272802d0bd226641a2892b0016085c0a18b230b7217bc66d889b07ca0fa43f28bd3082e03421a2c02d1256002c10b814316460e0c35984e3159211f41a295b5171d1ace2dc85ef19b60fa4359447d8c0e56d45c64383805a24ac0058217028617a44cc8b230b720e0c20b84e508fa24aa1c1c92b028616e42728cdb07d20e0a10bc21719491be60a3814315e9185e168957884370b442c441b5805a) (ReplayFast.packedGroup 6 0xfb41e38409059e1acc4c487170d6e1452359c8630f52174c2dd86b30fca226c2f786b789d61b1a244c4f308f2179c0d385c9086a1d842ca92a70d7a1adc39484890f1d081e52385e9040e26240c487b1288a023c16a87f10faa2154624887d80de13ac074485587da0dec0ed807d288e13ac8fa8c248f63207c1f6837b16b62dc403e81db14591456a2287f10faa023c074806f0d8d081e24185bb0a7a174410386f112a618fc1e28253288a023c16a896b0fe21fbc3eb86a7103621f444c82710bde13ac2ca85150dee315a28ac10309fa145472c87b1111621522cac4f30bce069c21a95070b2a4a9a4a9c20703ba31a231fc6f7103d15c62778caa840f17442dd8cab09de081a0dac095036a0d742b8895f0ba650fc4d3457186ba002c51b8a25147e13941f685d1287627e44a9835d146e002c51f85d10b7613942f9889d0faa02442f38a45135633120dac5710c7e275c523863f017206d468749d787ce16ec05c93c921a21b5c3b88c3a92bf16ec399c019148518fe0d389af0c7d1b7627786dd288918fe01281ad0c7e1c7e655823b09de1b7231fc0250b7600645c685bb288a00643eb88990c7d15c604a857112be02e450384f30bce16ec0d38a47172231a468786c105fa22643eb887b0e66327c27e81030e3e145404489d68e6713cc21a9425019a04c43994a0781720f9c27985e70b764f2486887710da2509406680c5140e470498382fd1831281e37b8b66934f288c4c6c1dd13ed257e05c85d1287d15c64af80251722291c64082d5011e15c24afc02509e6257c4fb8b6f00de13ac03e8f1c92bf174ca1f48ef89d650ea470cbfb005a283a29ac3cd0a6919fe33f96d4886b1b9423c89a30692090c21a959291a71ebc5214589877a0b4c2c4488f883a30ec6dc8ac090bb0d74523485b935e3292332c36301a230fc3328840836346345e6898c813b16ec3d683dd1a31025604e809510b606c44c48b970ba20f6442e8a8722922fec2dc8019181906c604a86f107e6199c04e885b172e0fcc92a87af0622210c3eb8b49036251145fd862f150d216e4af8989004a0f34009885a90bb1ebc2dd83bf0e29216e2e896e70a6a59e43d784ef0e2a17cc1df88971596579c53c423b959651145c84095813a02545cb823b002629e45e982ef077e16ec3a783d389d62eca11dc217167a2f4c17483dd291e210c42487d7107e51143a98a7926122eda04ac09d012a262411d868905be0f64606885b150e0f4c44b952317b5216e2e887e68a6b0df42be876119061e5c3c883152b8d08ee04e809504761eb465587ad002626242e88acb0b760efc29a8c9511c2017a29ac7ad09e60df461f94fb190208341b584eb214d11661be857d0ec2320c3c88797062a1a543bc423b813a0254009898904760b7c2e883d90fce2b2211dc2df07b2116411d8acb2942325211dcd4d0475116616f85d107b211643f38aca88b3026c11dc2df0ba20f64b3c90d10fce1dc454a409b89e6179c1be81a7024a53f4a6b857d0ec2172444785351346530c000809b10de23bc22c8568812b025411d86898f5a303211dc23b07e649541888849107e02741e9cc0d0ea618bc5fd423b87e6495418888430fae2a1ca228b4882fb59b4b3c91da812b027416f83f3012a04b4a2d409586fa0b7c1f9817d0f861a2440f825307a632542dc84e50126025408e87d9079e02e48b585d10b2e17bc44c889d102e1f5413880e503da02c4b63833c812b0fcc40f8c950126139412987c305be0f64565805f1bf202543f887d5047603a21e9d3091596023ca2287f10fae1f5444c83d30172174442d893887a713cc1be8577291a320421984eb069255541e9468982fa1f0c16f83d90d1221743ec83cf01720704b1e85d123b52176b368311134e210a344c17d261259b41888849107e1a2405c8d0f15951a26b368311109220fc4ad967910ba45145c8417d82fa02e434488d3079e0704b1e897d16b21dc4b25833892fb1eb42e982df07b20ef48ed48d38f5a174c16f83d92cda5a2418891dd108213948a88db918551a263d693092cda0c4442091511b722d6418888430fae4c24a228a9482fb1eb42e982df07b217940ab85770fb259b41888841108621248a887d7107e1e9434487530da21d9c92e926d16c616acb3c91dd09d605f463596b51b5a2daa0bed48d0aee055c1be81a7142e541c1218539145257bc5da409d82fa1bc41f9897d013a280c50784ef0f5e281c4c485d1149201244694a4989de17443d78a4911a717cc451884b11a60ffa524c5bb0b6e27749cb8a38940f27dc3d789710e4d27661de89f6938b03ec4ff49998ec253da4bec97d02f9257e37883f305ea1ebca2d48f99902212441f8d4682fb05f447c88fd8f5a291a47cc1a7148e286c47c8a350016012427289df067123e64af8db911f2212c47e495f817226244fb8da5145e257c2758a390b6e25ba3f3c5bb1be118ce40f837701a105f60be86328c7f351c2e98ce318e518ce1f985e918762f3c4cc82df227a212441f81f99a8e31f20bec17d03f2085e3d68bd283f305f431f8d47176505f60fc87ad181a18cc44d88a30fca212c10b87ad02f9085e3d683f31312207c10b8c3e8c670d7416f83d90c661eb416f8c3f06da051c4e285bb0bd616dc5658c9f19023c5403796b301121f9a4e2c5d10f5a17bc42dc4eb1901)))) (q (q (ReplayFast.packedGroup 6 0xf4c0d1817d291a148c3d685e309e6262440f82d10162532c92086d10692199434b94850aa610ca168c3e50baa07343fe882705a230fa291c5230b1b133c2c6425f88f2178ca4685030ade1724075825f048608841a488a88b1b134462342d184a60b449f8452395ca148c3d685599902327c2db84d08a472b942ea88f32976455444b863e89a313ac291417d87a6068c2ca84d10b1a26242ac83e50baa0b640be458d89a2068c2ca85d5079e17344c481c30112352c48d84eb22ed13461e981a30b2a134426796428ab313cca4689af01d6009433144d183460f940d283cf15ca173447985e309e611e46d285b3068e16c41be8577023a13440e285590b1916c62f185cd1a4e1b3c2d880b128191656009890300262c841e9948d0b2a262427989af01d6198e1218dd08b2b004c0d18b07131210142038849107e364c596458d8c36593492045018b76295226fc5bb0b6e294a1e9c12d07a5103e2ea8a4306da050469c8d0522aa03ec42089ff01a22e321e9c0b903460f4c63282df081d12262db8c9c87a7068c24483d289a304441e785cd285a04740e280990c36054c49d448985c2103e012945a880f16dc58f44058e4e2b6a1e9c1a300262c1c1e9965b07210f4e00981a3160e009418186671af226bc479839189de1a02021cda500850b5e16b82e105a62b6216bcb0505ae2b3a193c4ef16390a7e0a68cda83472e5c092c1a30026049414f93b3053e2f4c574835313120c6661c8b9e853f2ba414f8b3d0b76508c3eb88990baa0f4c2f7431389e60df42bb948d0b1a4c4a14fca79042f0f1c1be811d280e42641d19366824b068c1be8013042e0f34012829f024a15f46418313032e25dc8b0429f80260c6414f8ae88633085c4c481a3002604744ff8ae91756080c5db83db09ca336c0a68b9e842f068c1be821729fa15f43b0916126e61e5a14fc2651756173c53c421780262ba45d58b3d077a0ba410b83db04064912145c5bb0b6e29c20d1cb971406004c5748bd305162f140a186070ff61f940d18b9e85170a2c5e995ad0ff21f5c1f48025167a0f4ca228a7915ca080c66d428b82822e7a132c217175508b6a1b8dd2840716dc5df40a589de2ef204ac8872889004e00980950dee2e5a04ac013012a2eaa009c203014a004c04a822d17cd080e0528203012a004c5f383ed06fe4ec4aa88b49150e0b3c1dc8253288a023c2dd87f100c6179c40d915b04e202c40f68ce700d62012101c0a503ea004c04a8be683af2a1ca1f8b48836348b433981d6814b004c052820304ca08dc0d884eb0bea225c8a88c09083a3032132d14911c1080e0528013040608de60487a91819080e009809517ce02944708183141e179c0d884eb00de080c4d58a7e84070b8c16a8b4683635adc5fa801917e1060e2f383cb111a0e24aca40a5812a004c5f38015012a004c5f38203014a018c47084f32c0a08dc3c0878b030601f400d840f0e4613ac82e879f17e9060e3c5807d0305029604a801317ce080c1f681a700c6099416d81b1014909969be83908407004c47084f32c0a06d403e8327040313ac5f941b58bce46649e680cc836307b410082030cc6001c004861d080a0c6400082650405062644c8d2c813708344e54013831206c40c48095013631a409681b5004a02e400985bb00320a2c60b41b5825a004c2e985bb00322d943b1943a81370254634818906fa025400985bb0ba606d42038025013602e460c8c570ee21224627809109ca17bc44b8899113a454443f87d70faa1f8c8f593c7298a0a7a244cc1909e653ec1068c4709d6400a203c81f288a1f5c44c86b6836b02540c48013036a009405c85bb080d026e04d8d4c880f3064145c77121a106d604a8b6707ce174ca2286b504a650ec16a95e912d5004e00981b187da500a009caa10fb2004c05c8c69023a4a542cb83cf0382315c27e9309189e596c1be8c190ee206c43a681b50746161c09d91eb1102311c43d9622836b0df4abe41898dee02540da8189122202540da8189154231a41ae812d0516391405c8c5709be1b443518c18851750b4203812c83130a2c511828b06ba1224550942d0312101c26880b889bf50b41c4950683130a2c2448aa106ba1734a1685e909a2062401284df15ca0c0c33388f31c22438c1f381a727921b4423c82bb2911134603d8c1888eb16dc23a4489851631a2203d48d09be0fd62f284d0849b13f4126428b878e0dec14589dd027a16541f68407078e179caca85872a5202fc28090992202539a145c3ed06ba0fd43d8828b291a00941ae88550bca0f9c2e981a7135e13ccb3c93c90be21b4444b889d2a0e033441088650162111c22a82430e5e1a2c4968a8d10d6297a145c7b107ce0d741bd83ed10aa0a2c2f485e7091259e49e48cf50da21d9ca8380cd018a47042c0879490ab145444b9151083a2b223d8c35d07da0fd4565459587da0fd209ec207027914562fa82b189de2b22103c5cd25d60ac40e141dd803e2e420dac095036a081c00580b90ba20d7443185bb10ba37d451a81dd09ca2732103c2070a2a1654a2287d711321bdc2e986b78b7618fa359c4eb0bdd18fe2f784eb188d16562ca898d1be9165627985e90b2a26240c4881f07da0dec5ac8b6f09d6076c4b1459589e614f431f86c103ba16540368c470bd213ac03e85811e2d1456431812d06f6) (q (ReplayFast.packedGroup 6 0x2d64b7a89f68cc35b344ee96f5152918ee4d780b88c67178c23c86608c13311c3d68c80812b025449c45eb95961eb4550458d8f5a327a287cdf5148d137eae28898895f3c9475385411e210d0e3c2834288eb05bc342440f878a16ec0d9440991321f5c44b91510b76508c5ac8db917210b8688e85411fa5034618d81d900a305f40d1801301a20144170886313ca286c0a6853d1a3a1ff43fd882710664e8416782fd041a10244ef80bb1bc5102631d89f8872f187430c877885c3004c0be8051124e2792141c5bb13b907262fa812b89de290a028c01301a20d740d1817d00a204ac47f853d02c60dec1e3828309e6102c1d182e10ec21724b6281c91c5e4fa2170c1431f7a14f42f4858085070d74095853d02c60dec57d814709e62beca7d8396825724ac1f28d1b0ff61f942e8892f050605e2028c17d01a2068c17083e500a2346c3ff88f70b6e16ec29e8405081223fc0958a9500f62b2a204c53d1c8a223c5654405993e30e461842e180260b5c0be412b8ec20dec1e38f15025648ac1a183a3062a102498b94770c321de43c742d795f601ec596424d94aa2c7c00f8ada82f313bc61d40d181a205e447e801302fa0344126853d02c6254450d424d81a2004c4f241799446034612686f102fa14f40d1801306ba120c16b82e102f2143c3b080d104ce1b04202814302c63f143048fc0880b05e472283d914aa0efc16c837715f625741fb40d18026068c0be82d705c20f640688d1b22aa210431940d195b62bec0a3836d01a2211458787e52d6505e63d683d902f2346c3fc87d7080a2b2cab28c9e880b0f640bc835d096a03ec491836d186216dc68d87fb0fca1fe443d840e82f30d7458f8afb028e0db40bc8ba514a905e625a914901f62b6c0bc87e901a10b8658382e11c8a1632170cb0707ca0b8462b8d1b0ff61f943fc887b19fe2a843b388f302061012170c35d22922c1c17082d6881f33fc3b384058a7a17a4af8941906c61d342c0879085c30f9468d87fd104e315c5b38cff07ca02ec26f879f18d10b5e16b83d905c2346c8aa874885c30b5c1708e450a021c22170c2d706ba101c483889911461f5c42582e122922c7cab28a5485c3101416bcb0700a211d4267424d82fa068c00982d7049a199c511840f14860f642e882e109231f9c4ee440f944639144f28a43147216dc4a2814d143509361ae84af09220f9468d9155108209343d7840f15920efc4bf8c3a881f1ebc24883e5081d09362488d1b0ff2050c1ae824d099e201c66d424d90f6124472280a30b9a27fc47980fb049a336a257c5eb095e1a04028861f2db6455456488970bea13a4b5b46818ba22ca41ec82e10fce29522f5c4af099e2142257d14906b90b5e0be81a3002612bc16b86fd0cce288c1ec966d07fa21048aa88d113c90b5e257812d05ae16ec28084cf14ce0b7c1f2969b2db50b5e02882d6895f17ac257866791a6288a257c6fd095e0f9451186671c8a28e2333c5d10b6e27648ed45eb8bd612ba207c40f187517ae0a1853d02c60c0c3338fb4849b136c4798c57049a479a257c49105ae3914203449196521ebc58342d785ae241c451884b2c822c1a247ca15187228da1e9c66f112d0e4651e96f5186505f605c804382fa010c00981a312c2120c24885b9004a085c59685d314aa2b6c6fe87d711321acc5874313895e4c243f9404387a6123c2ea817d0346004c0218391004a0c4c10b96890bd62aca2decab50baa16f45bd44af926a32521c8c02507221a8cb448681095d1a8e8b585b5143d1a062ea94bb0ff21f5ca22898700322dea257cab100322ad21c8c0250baa4c24a5d87170ff21f5ca2287f28087010c1e981a3091e05f4009831307225a2401284af0baa17aea5d87f90fae23c2257d6b50d010e46012821686274c2401283790aee0c4a021c3d3091e068c00984af00865a2401285d529761a041c887f912d21f5c4c340438026068c24783d3095e010cb3c83910d0213ac63e44af804a17a48b59309023a166c2da93fb2956586c3688875027653741c88c9287a70f4c24741dd993e077456544ab8baa59e42f888990fae5bd46188b59003e2a521e9c17d034612bc00581a300260f4c12f84aa86bf11e427985e306bd12ae01283e50baa02ec35185eb0b6e28e42558b7e8d471754a5d87fd104e1fe43eb80bb07ca5234268800b004a28bc23c84f30bc631d45b7801f09be2aa436885cd06bf03341af84550ccb090c5da43d38346002c01284f307a626bc2ea94bb22aa225c2a9c5f519c61d4226fc2d5247512be01283e50baa12bc43180bb0e2e0b5426f44af804a002c1e384af0a0617244d783ad06f61d842b79685067d12beb2185b7095e122226fc6c709d6262a257c145193d123e0be81a30026123c58c80250aee0de498484df062710cc4ad948d0bc613cc18983492d023da406691bb08aa090c25744dfa612256c26f85528cc72ca456d86dd14a9123e0be81a30026123a31fc7350e6e1a5412145b181f62662247c37b13ca2bec1b7848e8aa72ca400c8b2c8a47101c572850087a74cac6e8417d82fa02e2168c35d146505f60be81a300260b4429183d305a2154c2cac5b91301154e0128acd2c82212441f8a1087a70b441e98523920600946f5881e87a70b442dc8981160d0b46627873d189e2c642ea8989137a352a0bec0b90b2a) (ReplayFast.packedGroup 6 0x4aca66826d0256085c01780b90096097c25a40598aee52341be8111023a0f3c02c402f84da012c017812b023a271c42091550bee04ec43a402f825609b410b802f07d20f8460d402f82560444175826d0bc600bca1682e52b3d00be095826d05d6533410b802f016226cc5ef402f8dd20df41e7802f0d3e5692025c04b017204bc1ed84090a4504be23e804b96b204ac136811d05d61024088837d042e012c2bb948d079e04bc02cd42d0b9a55ec0e283a30756026430d81532c9a066402c82cd0866098a097c5d5081e04bcb2585f2825f225c451836b025e244a207c7c3133a2dea025cb61169a2da42f183e1129615dc2ea85f104f2349c67a93c9112e227409d804b029202cc3b7876b09f607ac337886503321a742238b5f136601ac5ae842b08e10bae095826d085e12ac8b585b50a8e0bac2078ca285d70ef4095916b0b6a0bac923454797062d64095916b0b6a0f6c0a68278881f0ef41ed8279248e0534207452384f205345ac44ab885e0fcc095826d06fa15dc25584932c7a148a249c111023a0f3ca1685cd2af6071418384928a470ef44df82e91a8112ae21783f3025609b408e857702220f6c1be85d5079e102418385231226225c2f984ab137d148e3e18715171d12d62ea85230be110be095826d03b253342ea842f0172112c25a8523912e45549ce8c18896b34b42f984ef18a911f613680b903b204ac2258b6918722d32225c37d023a426498495b12d82112a217c12b0aee0444136837d023a0f3c23e8307085e12aea1685cd2af60714249c3a30756026430d81532abe066223ec12b04da04441be811d03b2426498495b108974b7cab9442f8baa17a45b985f3112e45548a88c6907d256b43d296cb273e02d220cc3bd0baa17c492385bf081f0bac61d44098b6e2dfa12fc3bd04bd09b6207826d0baa59e42f8889722aa04ac1be840914d20fa467a95ad0276296c0a680b90aee2062204c26d2cf2106405c85d5081217c220cc26d081e1754b3c85f1112e04ac1be857716b2124c5c8440f84da1754b3c85f1287e225c8aa840f04da04ac1be85770baa50fcb3c8a9507c209e409d8acb103233d2207c0b907234e7454a438b85d22654a47426d83b229540ec826d0572198a136c1d904da5114a1f87d70ba6210ca10844b132109b60ec8ada84bf0ba49234213941642445694169a7f64c24b6095b102d107266188db9193d04ae0e480d102560c6c02893bb0a1d0726068812b004a09b2068c12b01a200940b1825f01a204ac4c481c91206182403e821285af01f474e425f82560c6c9dd80508393034412f81c90a7a050c40e425f81a20b5c0e4c9890257097c09581c906ba0c6c02882b90a1d09b6068893e84bf072400580d106ba24fa0e4c12b0636014415c81c90a1e04ac0e480d10636014415c826d1c8a0a0c12f426d839204ac126831b00a20ae4068825f93ca27dc5118a4714360ef42df8d92849b16dc51c41dd8b1a315a0e4c12b0392077418d805101a20ae425a80fb1206175412687ad115e30fa126c5d5057230641f0814106de34120eec12b039209340ee825f04da1eb41ed80b91a360e0e3fc87d7047509b6095831b00a20ae40e484cf049a077412f826c856b13ac04a426d98b6182463484eb0705077618d80510256072412682b9103e09b43d681dd0fd645546e98c3e84db0ae42f58c57003e1fac8aa8dd318310936068812b0636014415c8903039309b41c5861f0baa0ad41c8824d1c8a07242a3424d87b609321c8c38b04da0ad41c88e45039209b41c583db0baa17c4451884b1322199a1c8c61f2cda238c54a438b84da0ad41c58e4511e621e21c5c2b5099e09b415a887884db034459680d104da391420385d301a20ad45838adb07ba0ef41c5426d8d020ad40688b0714aa14042e985f11146212c13642b582560c6c15c8050825704ac1ae8a4302560d74431812b01a21dcc11685d106ba28d42178418845b0d744f2412b825604b411683cf06364fdc02841c98baa16dc4798b7f056a30c2095c391081e04ac05c842f112e0722217d15511a104ae207822d072250b418d805115ca04aa115c3e907c22872095c5cd025628e452385b70455103e1c8840f187631f46e987f71a8d103e20780b90722050c27785f5112e45546e995ad187d103e1168391285a0c6c0288ae5081e12244e8440f881e16dc6188dd322aa225c213cd4718e9103e2e6840f187e05e4115c3e9239e2f7c36880b108f2178c165959b1b4a08aa207c14109de10ba1c8c0d1165203444f2822d01a213bc1c88b2108fa17d21c8c0d109de50b42e6831b00a2148c5968afb135a1b4423c85e31b4a18cc1a3959b05960082116c31b00a208b409683c727ed0936b368941152908b61168a43045a03441268b2919462b242138caa849b03441168b290baa2b245c686ef0ff21f5c00f840f0b623272116c22d13ee03444f289dd0baa50fa116c24d045a2b2c2dd8546845b08b412683910b76253c03d8a9487230fa469f8390845b093411684aa89d3338c5bf44ab94ce2d642dd96f4845b093438f84ab0ade266407d86610b765adc54a84e90459198648087eb0cc10936068824d05ae2c82126c0d10d022b6c2e980d1049a266407d84ef0a0217cc44c8a550fae5b32126c5010be222643eb824c8d030344596448f86ba002c24782d08ccf))) (q (ReplayFast.packedGroup 6 0x16dc084844a8217000c0ae802f07220f2c08587d32b9212241bf85b709fa0ef4696902f1ff2226419183210a2d0ef62db81a32c862bc2085c3910b6e12ac085802f02ba000c2bb837f096a17a46408c7d161e0fa42778cdb209e04ec27c832b077a487c970410b80060e442558577021512d65f9810b8bd213ac82785f509f222748c887d5021512ae1c885b702ba00bc05c8d2d112e22748aa915110ca12ac25a939d1846000c696889d0faa00bc2f484eb0796572426e84f92dd913760859190896b057402544ab81722bc45f984eb1812303423995ad0a8247321c8c3910913259c05c43918ba250fc696889722aa05741c88a5488e701c4348847288e34c549be95748897175426f85f0877b07bcb2c937d1fe10cae1bf8f0c83cf2f6c6028c391819000e0f38b67000616e40f3815d160e175427285f3113a1f546e18c468007079c0018c4e86530f040f7832a83cf11c41de832903ce2dbc2dc802f24a6175426e85f31146212c2254471805e079c5a443bd83ce000c5bc432982ba079c56d426d8ba612d20f3c15d0006079c4e38849107e59f42fa41e7965a0f744c88849107e1d4c58c411184da2c82085c0892861000e00183bd16cd000e0ae8471077a000c0858d47188d042e37894210906225c44c915522a231a43cc8b07034252ec05a95ad1b824ffc05880b30da219ac0a4810b1372455408895ac821723cc41c853f0215052634e86df10262332085d4cb0171000e1de8c650c4e12241de8897113220ac6348c6522a24ffc6e0866b077a455405a80b7016656b42418471034a00bc5f386d30782260c60c8111061605246c1876b135e15dc2f181e7065223cc62b84fb0216000a244c15d160e0ef61de802f24a611f41ed8b49091221041c5448988e20ef4255848908fa0694291863a895705741de84890956175427444ab95aa2b742db8d9289130ef40ae8adb005e494c5c885bf16b10ef629980b908e206944d78533017212ac2ea83db138e21048aa81cd016245441de8d4b0912178c5c3855717a5122625585d5138e212441f854709121acc63e4547895625c44e345338956271c4208849107e148e8aa939d0a0301642fa44ab82ba12ac26ac4eb161d12d61ee894689570ba41de815d165a0f744c2432b86ce0caa238c47116ce05742389421287e2a84238c4710b9e057401784ab15ba59142e783bf0b761d3c2758ad08957173c2dd8ceb013a0dc4579447194ce11c44e38849107e230a250c30b13e64e72249c1590a8911f60ae8ada88f700bc5a4447182ba2952225c37128b110ce2be85c9034e17940ab85030ac649b4250879d08f61572217c57d023e172c92d85330eba3cd2207c4eb16dd05760ae84098afa418a0f4c2ef03d10d86a688012818713bc2dd83bf10d102f62c381d30b42030c05e82450bb206540048078864f0eec193415d86c207d41b0815d082602e20aec15d081e076464f8bbf002600bc2048b6116a6494c16f8326881358f44be8c5682bb0d84204840f03b2057405c83610827510c0ab857702aa0876004811b082608720aec013085e057427281f5189d0576009842f0ba616dc2f681f502b910be2e985b7005e0f7492983fb23b60ba45ac440988120d840fa8c688813103c017872b081202e4a219441299e02c41ea96c907fa211c3ea89a901ca2e440498c94881317442db8408881f18bc1b04409805e1cac5c88c3f05d25a421b0c40906c216ec2178e1d03b2103c2e9842b16c250ec2758c428857174c2dd842a881f103c62c442f86c2102421780b916fe174ca22943b0fd613ac8a88db9183d10be64c8b810ba250ec2758c7688570f7404e8b3505be3bbc2758b6c881f2e048a28bc086c310245318abf06c2387454d8aa709d659e44b7436188122afc2e9802f15062adc2078a9b07da076453885e70b0e2a4409d830b0ee208341b0440f88122adc55f802f15060fec5484409881210ac20785d3024a57443eb889919c5103e017840f0fae226469680b91c3a31a2215c4090b6e076400995d10fae22646c980132ba21f5c42183bf06222f4a207d5d11b5a2d2a204c409081e3874550440f8b6e2b2c2e985f1112e454405c8db9152910260ec80130812163c2c885d314d22a5c31b8a7a88130764009840907760fcc52e83fd109220fc2db86b3155110261ec83dd14f50fee6dc914b11790eae443848c87170dc41fd432786ca2292175c1ef0b11041e54a830b06ce041a10bc89722a236e450d412583b2004a017c12505d60c6c01780130256597c9848500824b0c6c017817d024a004c1758327042e17442f888a310961c9c58342178256085c18d802f02fa174419382eb002650fc52a432785d60c6c017801315b50bae0958327299a0baa1b5cc6918723062193c12b05d6214cb3c42eb863600bcb218124829b5334b3c412f89aa4f62088cc5b029a3062017c12b10a600ba02cc4eb1845012e57d8b2d1b722c82017c1d9005e012c097805901720444136cd2d163d0446451884b07150166025812f02220764017812b04da101c02c825f12de2cb212fc4eb0a9504be0ec802f15b5044602581d9005e101c56d8111017217440978d2d064e17ca097c8a310961efc4c8411183b204ac136802f00962b6c1f9840706fa15dc24989bf0716212441f89e680970764017812b04da112c583402f84da) (q (ReplayFast.packedGroup 6 0x35459e8059024e145a0e5c8870569035602c835d063603540e583cb002a57241098a3513ee024c0f78f3b00c649441494213839607d406a41cb81aa005402c80d506ba0ee451a89dd121652bc10c40d580b20d7418d80d505fa26249d884f881ab01641ae831b01aa072c4fb837f1c661ecc2a541cb80b20d740e58a351bd627920e5c0d50796016418d837f1c6657243d981cb116e2bea0e5c1a11a3a37ac3fc82311929035602c81cb05aa035405c800b00b2072c16a80d5017202ac1bf91f305422bec10982ed841a0d9c7aa42a1834234746f587f90b7a08c65138c2a83972b6c18d8d1d0ff21f5c1c88b7881ab5a241e082530396295410980d52845072e0978deb1565016615081cb167a0a840e5831b00b20f2c2e681db04620d145014231854207bc18d8059079617340ed837f1c664ec490f8fe90f6608c49b086970e5a225498794c909a50a868a48058839701640c181ca852707bc45b8ead00da286a0e5c31b00b20f2c2e681db039602e414982a113ee0bb42e98adb081e24ba176cadd0baa24bc2758b708543016414982a1068a094c1e089e5090e0c2c50d42a180b20a4c0f782a1148d0a4e1bf93b1243e47cc8c882cf011202640a9832b00d6190459c8afa83970c6c02c83cb0b9a076c0e582ed13ee0a4c56d42ed868a0c6c27c41cb86360f2c2e681db06fe38cc9d8921f0f66072c1768ada839714f40e5434583de0a86036807d1d59076e924937f0389072e40286bb03de1cb43c94059854229e40e5805901720a844c48e1d13ba0fb418d84dd06ea0b6c03681db152a08341248345075620321a2ccbf262a369a150c1cb00b202e470e898908e20a843f787e5068a280a238ce1d0935095e5c88c8105aa023c43e4219878611c44fb405980b229e40e583b900b2277412b8a9480b3072c1dc8059176613ac2c88a0280b3072c1dc849b05fa1b0410c84df143601642c844df80fa137ca978a2e89370a843f787e50fe2206c24d834513ed126e1e1847185aa094c04789c287730c6c1bf80152aa201fc1dc82cf00c6126c26e8a9506ce11c47f4449b8636126c59e8b9f011e0d9c0f796388937126c2a5cb3916b1126ea228253082b023c06a41f3967230fa0e5c1cb03e602e44c4841514f20c6c59e8a0303de040427996050a95105618d841513ba295426e85d500da0dd449784db2c0a3fc47f492731d59105615087eb0fde45543f28d1d13ca0d16080851a854316eca1186eb13ed07ce0f98ae914f216ec15083e92de2280a150c5bb068a28120f9c1f313ba2954149c14312424f620f9c31b0b7607cc45a84f883e724cc4f241cd83e61baa0e5c293017226241508ae914f217540e583e9167a51143f587d722aa454444c95ad016a04ec05894cb0bc61b445d987a709121d9c9368bbe8397175459f8ba1288a0f843f587d722aa22640e581cd027602c42f194cb17661b842448bbf082a49b2150c2a114aa2a540d08d1d0ff20eae5658a2714cd0a860cf85bb07860a841d5879909361fac8aa8d1d15f616fc56d449ba84657445bf43ab8b760e0c3f591551a3a2cb21c1d4232ba22e02150c3c30b760a843cc83e707062bec56d830b0b610e0e28185c90b7615dc68e87f90fae552407d935f09361d641a4835e85432cb41c18d1c85270a8453c82a10ac616ec1e482fd1e4e1b041d28bb305260ad404483aa8ac70a845748b3d288a158c3f54517a88a1f5c44c82b517650a8628b85bb05420f2417e8f270d820e941498089091a1fac3eb915511323474250cb0f056b174435942a1878617643cc83e7056a2b6c9ec87ff11ee2d643f184a10ee20a842c742b58ba204bc15a8b0e8bb32e442e8812f056a2c422dfc2532715148e2dd85228b6b172cad445b184a618a2250c1a1094116462e88c6c84bb0a3c148865f04ba010424f80a684af0c2c0a382568b1f0c2c1f086da85db092c5ac425784ae0bb21a8c3bb06e60d421b8c3bb06e236422c6c36712c916261dd8371109d15961dd95988ac745549ce8b9e8abb49249bf81be8aaf2f6c6e98af08a9704ac7f88f910ade04ca2a3c5eb0daa0772299c3e1053d0d161ba83448a4728c462b44df8b76137a28bca55152a092e1b3824a89f7050c48b44f99436279450783670e022814125c3e5049513a63448be689bf051c46c44dd94ce07bc54344b598d22eac5138c18895704ac5074139827215943b243f994562eb41ef8c1a87170efc451884b07150b661dd82d907f10b4e16987da85a3002c16844898b6e1aca21ac4f30869112e2f3844a836b53440da413d879604f2140c0010501010e29e8042840f0f2c1034049809200c223ec1a3172911ee133800281a305ac0684051863601420bec31b02f90d760b5835c805b120c01642b38b6e0aca225c1a710dd102616988ea877b1ebc38a439194ce242c5a4410b86fe066a001c409000504269be87968007042c5bf810b07220ef40018109079616dc1bf87d3205e17542f89643112e2cfc6c18b2e821311ec001844b0fa60ee40848a66889717542db85f111321f5cae8964314b10ef60858b8d02160e442ea85b7172213bc8e685f3112e2274432844b077a2dba225d1552b5a111c2a081eb01710ef62778472872311f4085c10b000600bc1c883cb2b923fe40f78c008723042c0ae8b1f0baa2af43a8943a86430c8c19096f88213) (ReplayFast.packedGroup 6 0x71c1338253025e04244628a9482130de41e3811d280605a40c983a32b4d028e02c80a3141e0d740bb8361021105de02c80a3141e0d740e385d503962d244c4855702862fcc3fd915509d601bc3f28897127205dc4e28a868397071c02c80a3141e0d740e681a305f6155c3fc87fb0fae1f94a228a8707961734ae0836300da05ec0e580b8839b175402c80a3141e080449740a380b2028c08488c90025042602c8af08147016405193b31691028e0e3805906fe099c0518a87079638cc9d887d30f660b3c0d195c90176201435d806b0e521904a63826e81470164a2287eb22aa34740d182fb0fa60e743749391016202d4606405980b204b410e83cb00b20424431835d063601b4051892b2c3a45241808a652b92073438b40a3821201644318375043a0d742ea81db0e2e26244ff80a3028603ec0fe8d0507ca0d4a0edc31b043a0f2c084805910c60d742e6826703b60d1210ec10900b2218c49987f2821301641bf8109280e4ec499083eb12561f241a9821d0e2e092c4c4421d84ce0c02084c10903b2016410e87f2821301643f9837f2e2a042210ec05906fe04248c38717288a1fc43ea808f0d8e13aca18421589121b1a084c059125617542dd835329761fe48aa87d7112e511438b8989056a1b1a07cc0f9021e2524084800f03e103e6486832d07460f440de80f9080104262f3811b021e252415d868681d7094c1e0831b05fe08341b381ef0f8a36ac9bc8dbe81cb186c0e1405facc22d7a02cc0e50c1203ac02c805f03ba076448185d50912225c44e91550faa04244c48213a73a01d2084c0590dd20394275831b103e1cc40f78dc31fde13cc10c40eb80b2039402f81dd09d60c6c16782f9103e07bc03881d912061754244889d0faa03a46e18089043213cc15440e580b20bec07280eb021202e400585cd03971ba427982130a1218fa084c0e500b20bec075961d021208e41ae8a350092279450d822b09ca0a7a084c0e500b20bec075961d0a7a058c02f8059063617a42c0807d0dd21cc40e5835d09f613cc7e68fdf01be3a9a075c0e500b2042405c80eb0015042602c83eb1e4e042208fc5d10bdd01d660c87ad187d017e03a811f0a1e017c1ae860900de016411c881f0b960c6c03e81ef02bf1574756411f80be01640af83d10b6a025c6e2823905f2096c08f857d0b960c6c217849d0a0a141c29b83a717da4cc4ade8235042a09aa0afc075103e07bc18d857d02be3fc210cc73d189d07360f78eac839701f44fb8a2f03de0b9c38e407580b201d402fc059039a0eec0e5898907e617ac2dd87ad0d26086402f41cb839a1eb41f9823b0fae22642f585bb00b2182415a81ca839b073410e85eb099e26241188c4f121608663eb8899043108c63498058843b4eec02c41cd80b2072c0e685eb103e51143eb8899099e086615a8608839b04240e64213970e1ba4a9d84f308f21cdc35386bd2a1612a430584ca839b01640e5c047017104262e880e502120d7451a89dd13ee139404a410980b203ae17d83eb0dd213cc206863f073a1894a3e40e59192016602c826502120b7c1ec87ad01ca03ac02c850f10ba138c42187d70dd6072a084c0e501d60164287835d0212077408281cd039759442f5410981d60164072850f06ba45241ae80590bd6133c0e540e581ca0b7c3d680eb1312174402c8213234207742db9149192a13942f788a310960422109c0e505be0f6402c85eb0432084c2a3421985be0eec3d6805f0fae210c084c109187d084e2dd81ca81cb03ac4c485d100b2039410991a111e6452462784e50bde225c4178c190ee21632072c05901d626242f580e3033e086462784e5121602443f587f10faa31a410e82db01c908763cc915118324e2c15187e28433016426785eb01d626242e881cb0a4613ac30441cb81d61b044c48059264a022430481cb091903ae02c80eb04c904261b2856481d7016440f8109043203ac1ec82d500b2143c1b984e306a2211c42289030faa1f94287860909d601bcb59887d01ce04ec04480b119ed03ae10c825305aa042402c850f06ba173410985d301d6077427982310d4e182408283c10912087444c889b0112205c43d87e523ce09cc401842306461462118c0590a1e0d7427985d30b9a4abc0448609043b1224a19887c81d70f9c2e9835d05aa069430484eb00de217c48184f30bce10d44d194c1250a4a9c12180b1088e03ac07380b90f9e1f54410887f113a48ec2f7879f0b0a150a10cc2190f5a087464a8093187e0d943e08843102e0baa10ec10900b208c410c83c108850866084805904260864627965b09ca024c6f5890318320a4c20982a082ab510c0aa815704390a860ee830b0ba6094c16a83c1017217bc44b8899113a454440b87d50fc609c407282a506420e52149c1c1023e15f4292941b073202e4ad8832d0ee2001c0208035003614c43be85368433042402c8219046318bc481421980b2068468e84b50ff1084e02c8c688213016440f80590bd6094c16a83c10b761054a1140d58c2e1fc202cc0d500b20d74501837f063604241e593b105fa572459e88ed173d042606a805906ba280c1dc8ae914f204244c48b9f273a0d9c3fc87010fae242c5dc410981aa29e402c835d14060dfc093831b01562cf40f79423011e084c3f780b9105a15dc5cf832906ce1d340848f528427))))) (q (q (q (ReplayFast.packedGroup 6 0x33e3188caa814317241e483ed034e179c45989a30b0e048c05084372b9612ccabf827c816f291c0288013008602dc1dd88f9062102de63480510026018c05b40cb829a574205bc37f03e501d64d78c5a80a301d457480b700a203fc03a804314aa279457886eb0fae22646a38b0e816f010c001802500ea02dc06580cf0afa13cc58784eb209d033e02180ce8197010c00180cb004a03fc03a811114aa2c64465853515e1044603a80430006032c4c48111112e45446dc8afa8223010c3a98d2d162503fe088807501fe08b40d1805113ca2bc456d8a0d0689044603a80ff045a044405c8075080e173405b80cb07ce010c0d293c90da2076a088c07501fe0144021853d13ca2bc458f8111020a12120d1d149045903fe06580750086000c4c483e701fe072cb2f8b1909ca049eb65877115f503fe0218003004a033e088889722a2012a065cb2d00eb049c06780750346010c53c8a030b761bac3eb88be80eb033c07f85d5016e010c1f28d1d0b2a1ffc47b81cd0f4a1b4403a80b905a226bc23c84f32996542c0d58061019501d60218d1d22aa225c6878043024e01d2067c043000626240f080cf17a507860218003131234748aa88971a8e3a4c0e6c0431a3a06668aa889702fb351c64041458baa010c45c412781fe010c0d28145024e05f45e98a03176613ac0fb412797a6072c0938e3303462edc5d584e503d105160d280ff008605f40218199005e34743fd91550fca225c6a38145028605445f94145808634748aa88971a8e05120ccc0ff016e010c0cc8e330b2a5944247419981fe010c8a4835d0332165451a419980860f441f285d50b6a022468e8595017606643fe9155104e225c6a38c4105be352cae68641070e08bc153417d817204964d78124828b000c51740ff816e03fc0be8145177e120c37880d3017217540218ce30bc60f4a0a2c1450399076e23c85e31b4a58b41af41cd9a3a455444b8043084d051668e9155112e05120bec55917a505162ea804319c503fe1ae81250172051450180430de211ec00193b32c7a03fc5df81a307d21e642ea81a10086034c27e93011a4e09e467a93c917561a740a5876d0ed200ca0a2c0432c7a590a07fd63d02fa2f4a072c5bb0b6e2afa05bc0e5016e2ca2072c0b701ca2ba42778043083a58cc47b40e5965a02de0a280b7179d034e1f487990baa068402185b709fa33d469393c926021db40598148816f076c0a280d3008602dc4c480b901ca03fc2dd81cc81ff13bc2ea80430be622643eb80ff039b26e453c40e5808613bc2ea82030be622643eb80ff14f217540d183e9040607345d583cb0b9a13bc02191cf0da22f7c05884790bc60b2c6d2834701c903fe021800303461bac33489e8816f13bc0ed814501a607dc0f08a030906072c15e804309de0fa43cc81a30baa06842f996cb17be473c44b8899016e02cc36991552b5a14fc41e847701fe29e20f0c1db09de07dc02183e90f3205140d180d3090617540d082030be65b2c5ef91cf112e226405b80b30da64554ad6853f107a11dc07f8a7902d2280a07fc7d7078655240f080fe83ef010c20f41db97a6051668e81db008605148aa889703f1076e68e9155112e010c0ed8d4718fd076e68e9155112e13bc0ed41dd834a18ea0edc0430be9072e02189cf0005034e0e58bd3024a02e4067c043063100ce05980b700861d4c44c85b907d21e642ea81a10776476c13681cd03c2033c06992f7118e1edc42b8259085a07dc3dd831d006507361dd83bc8397010c2ca8199028a32420ccc0430b2a32520c9c0430b9e2a1a0c4cbfb29d22a1a0bec0432c8505de02180f9000505a60219149000505363eb8188825f0bd41748b7c825b0bd417489f4824b010c00580250005047eb2d88f3139e133a084c043000600bc50740a39312000a04acd47145d01d668e915500b3225c461404380ea010c02c8125120501d6021812d00ea13ac021860880eb010c02c84e90256042405c807507c2028c10c8989103e024c2bb85b906fa175404a85ef19b617ac44e813b023a1f540cc806b023d042602180a3043216e42ea85ef112e455410940a38086028c0848693103d042608480b900860164274812b12b607742db807507c215dc1be85d5012a17bc66d85eb113a04ec1e785cd023a1f540cc81c500d6022408fc2e701d1042629e804300b213a409585d5012a17ac1e7845900ea053429940a3808601642ea81a31a3a455444b80a3103e452449c85ea8147010c02c84e902fa068c095812f040a52e42f540438146010c08486f7125504260518109008604ac0128535029a016420b81a309a21b1a084c0a3008604ac2ea871702120fac429940708061fcc6d687d711320852084c0a3008604ac02c817d034604bc6f583128147010c02c82368087028c15c80512766016405182b900260144021811f02122b6c02c80a30572004c08f8a5500a20f1c0218459029a05f4a2287d71132128208fc169014604ac1e3805906f257040218459029a068c68e9155112e05f408f967d01460bf402c83c702560de4ae081a31a3a455444b817d008611640a682b50ffa209c05d86c11846047c26d873505b60834b04416980b2028c1e3812b06f257040d18d1d22aa225c0be804308b2053415a8b6f00b2028c1e3812b06f257040d18d1d0ffa209c05d804302fa) (q (ReplayFast.packedGroup 6 0x27940d089af049a17cc44b883503d609448c995ec812b00cc0158043042e0252050c0a10ee502960528989006600ac0098043143230e40ec89e2814b2624019802b09de4524050c5d30086012410b85f2813704b45218043005604ac01983dd12e2523c04d83fc813b07640094033948e00ae01980a102d202740098043000600ac00c965f04be028e1ee8043024d02760098043000600ac04e8b06814300cc0098043000600ac596403382d2006402180330b72028461c8c2a81432424019c1a10032174400980430006096c1e8829901421e6461c814510f6028c37882f9014a02dc65783392c9217cc01986d10cd61da405880b3112e0b248aa83a32b5a14fc41e869d02921b7c4638bdb12e604741be922b10ae0d0420284290a2502de00c80a1008630e42728c2a8067010c00c8c390f3206842e8847b00260a6465783392c9217cc3358769112e455461595ad029614fc019869d107902960218003002600640db836a8147006405080431872174461d84ef239a17cc44b889d22aa2194ad6854108e6308a050c0430032028461f939d22aa2702050c01318d2027602181b70005026e1dd89ea80a3178ca6580c70199006602180a2802700640288013034e010c052809b06ba027405c89af05162f4c2e980e3287a1baa04ec09b014a047a04dc0190136280c05080432766000a04dc0b7014a028402885e70032069c021809b013a068c00c80510026010c07188cb176d038e052801914f102de00c8051008602dc4c4815d140502de05280510032004c53c80cb177d029605080510bce069c02180b706ba13cc2e6812500a2038c05b40a180a200640d380430136174c050835d020e02944d7811113122f0c5398669166d044602880a1020e006408840a580320144009828b014a22643eb86eb14f1029600c804319c602942f9411f80320144088c013008637cc53c41078142026c0288013034e010c0888107017237bc00c8b9e8223014405080e386ba060c04d85d30032004c021820317560f7415b40a18032280c02881110032026c2e980b7023e262407183c907da179c009831b008622cc8ad812301620dfc2be93c3033a0b3c050806b137e21dc6ac411f808605744f48a010cd22752071c0b700320a2c04d85d30086038c27785f3112e45446dc8b9e8223026c05b8019022229e40618bce822300645d5409d808605744f489d5013a27ea071c01900a2004c5de80cb14ed02de00c805102ee280a04dcbd3003300641ae80510026069c02185e70136060c07184f3016e17244d78435017250946f980b1023e1b0409e40b781360064071805106ba060cb3c85e7016e0f9c2e98013008617c49e488990da21f5ca1286eb016204444c4813d80862aa453384eb00de0b5453f4111808637bc54a40e380860064071835d00a2026c0c180b70ba617c42fa85bb0561038e00c835d00a2026c0c180b70026225c44c91510fae1074430409b80a2179c00c835d016e0f9c2e98013034e010c04d813d0b9226bc05c8df3022213cc21a928501c6047c35386c114ba299c55091db15520dcc169858b10ce0c7c20441118086044428a413d8032026c05b85d300a2004c0219679027a351c67189071312310c2158aa6827b226445187d710961bac5a08aa08223225c44c88a322a21f5c425841d0dd62d0454f409b80a2179c00c835d034e010c2e6809b022217d426d813d024b10d4092413d80a2044400c835d0086026c0d389af017217d427780b7002637bc61d4111808602dc2e98553013700641ae85cd00a2179c05b83e70ba6004c02188971146454442587a516821b44088809b09e60496a128da50896027c21b91e6823f4fa421b813c819b03342e684791b4a0d1c22a85b30c3614243324111816e006402880131146212c5a0889b0fca25d204dc41d18c9006600c8051023e044405b85d30026069c02185e7024a073408380b90362232c04d89a309e610d431f82fd03b5026e04d81bb13dd026e17e8a1505b61dc404d41cd803202dc2e98051002606c40e6898903b7010c4fb88ef145d07360658a388363006408889dc824b006408880b705061cca083c0430249006608f804300060f2402883ed022202dc2e980130636179c459952922b6001c058801906fe4f0c2be93b30a620b3c050806b137e5a246ac401980a2047c1f685e70b0e04ec02180031312044405b8013276659e400c8043020e032c64e414d83622772050c4790141047e08f814d00860b7c05b85d302220f9c24841cb89d628ba0a6ca23023f044402180031312014405b8013023e0b641fd8849107e140208fc1cb0086000c4c480510bce02dc00981a7023e13cc3608aa10196053462b411f8086000c08f86a48397010c05b83e70ba6014400981cb07760b7cb4491da8397010c05b805100262a844658c4e8363574451c41a389e61b040a6c43506b2541c09ecda50895032e02180ca8223014408880b702ee060c07f80b9008628d410b8752822301440bb8013008604441dd8311109220fc04a411182ee288a07fce1d027902de02880b701fe04440a6835d0026069c0218acb1be6216a0a6c18306b9044607f80b706ba05ac028801306360534088898915960d2c3f887d504ad05361f685cd07964644975888d036104460218df3159503fe05b80510026010c63488f90c29) (ReplayFast.packedGroup 6 0x14204dd229052a16b204ac00318f5021e090877d2bfa0a0432f407b876e1d0c3c8406182b20184795404b8006012c5e5407593761c94a864059800657ea029c3d1034a046c08780510b5e16b2028c11b021e021a025c003180e30dc1dd89a4806700cca0a802480674e9c0194049884a40e2021cc6516ce1aac62740338006301c0199409002500ce0018013005e006461b867b2c5d00be0018ca880274e9c009802d804a00a60018c06804b000c0144013802600b40018bcb00260094016c5c700a500960018013004a0b7c65480f917120f641f98c3701d60c9a012c00303ea3182009c02b2746000c5e593a70006004c1ec8b2527b2455442083708027000c015801327462f2a009c013004a00ac9d18003164a02ec0d093b3171230dc51381ce80574e9c0054025804a246400c4025804a000c9d18c60804b004c00c8b071756313c63280bb05c600948d0941b0d960c0ca558b670d563e0a012cc650dae02ec62785c718ae311c48e84250afe47942d38f888033000c630401380064e9c654400b8612000e00981d9004a010c001802f0256004c3078019001616ec0158b0709aa028a015c00302560064021802f0026183c61c85cf1831002e0058a55004a010c001812b0016006461c8a94804b01440218003025600bc009860f165a173c63440038056174c00180250016010c0eb4003805600944c480030086283c03d8bda800700b4009804300061fd40218003005a0094005801317ce064c0768af0805b00940098043005a16ec024802b0ba6302427786691692341c0194049805a00946068c0901862f9a019c1d915e100b6012800b150d00ae60680258086009401585d3005a16ec2f888990fae1bac2e980430b7617c444b9151143650fc6dc898913ed00b60158033004a002c009804313ba2a5403d80b9005a17d402382b0805b002c2b7836907c6174c0218897113645548a887e51ba61e8c52a87671552191c387402b804a01442dd80130086291c61f88d92dea04ec6cd8b2c804b004c02180030032009412d80491a1e225c8a8802b00960fac016404b808600640248d0f112e45440158db918320f741c5402b8092010c00c8d0f112e45448aa8003004a004c02582f7079230fc9ce802a8097012402180191a1e228c425804318d222f461f404980a2012c02180030792004c17b83eb27860122025c0510032002c0218aa107f62a52024c01304b6002c0218a5510520162019c00b008659e401985d30be2225c44c91510fae012402595d1039101260058033152a2af400596790086174c2f8889722a236e400c80948067010c0288075006601243eb889902f9025644d87e511321f5c4db814c80eb014400c80cb193d01460058aca8097262400c80430b7617c444c87d70dd65744a1f89f08067010c6f980328093262400580e5070500ce0658a3a805b0f2417b882900574f0c025400b813a00ac00580d115e200b4015800b01a20d740d28043135e079a016c00b005603445788033009200b40054049801600ac0688043180616dcb7a8bdc80670124015800b01a20d740d280430066302457884ef03ee26bc60240498056002c1ae80d1008601248a4805115e230045a485b7083101460218af31816300c39582f50b6e491a024c0330056002c0688c0917ce2bc427781f700ea3012019c02b00160344606402b8026002c1ae8051008600ac00580491682212441f8d4700662c3a024c01300160d740248239006600ac1b9804315ba0ba41ff8849107e351c5884051a9a20126028800b06ba069402189af001600ac02180b900922d046f78849107e05e42fa40518086002c02485d300562d04424883f0129012601580cf001500ce01580430016004c1ae80330fba026a019c0330086002c01587dd03ba0d72019c0430056002c1b983bb28b21754424883f19c61f741f98989025e515a015c0130092002c1ae804300a20294019800b009200ac0098043017237bc3478afa814b002c1ae802b034a010c052802b00160124016c01306ba010c016809b817201460d286e900a100b600986f102d600b414c804301a61012024c0490056002c1ae81a50086026c61d807b0c7502961ba806d135e02e4050c6072b1e05ea04dc4ef008617d444d87e50066002c1ae85cd25d603ec28d4049802607640248b29009213bc005802b0ba60acc58f4049806600ac0058049017201d62e9804300ea225c04acce3136101d62f1800b06ba11e42e6804303d6369422b834711b501263038143124100ce005835d034a010c02480750016311c009802b0086351c275889b03ee1f940198b068093002c01585d30086315c082848519c500ce6cd813b02a100ae0198c69002630fc015868f165900ce634857100160d74021914923222e4404488f48057002c02181991ba5002e015812b141e00ac0e58043009200cc2e9802b143622f41fd8849107e02e400581a50be626bc12640498056288c0e5802b013602e407f89e5012a004c17d83eb143600cc021804913ee0f04a828924813700ac50d80950066004c0218c390d1e2792024c03307c6025401580130086262411c877100925b2a04ac0330056010c04a84ab14360fec4c4809a812b0294084802b148600ac01984ef0142004c2e980a514460fac3cc81a5008627dc50d83c107c60c2c04a80b901fe))) (q (ReplayFast.packedGroup 6 0x12c08b859d012a002c093861308aa031429581d2824f1a5434b80b2822f179408b915a82330e040b487b4822f03b40228037004e003402585e5022e173400185870aaa0254037844d0f1605a47594117819203b401e8037004e00342f281a70b0e1b9c2a684bb05fe51a2076c04b004a020cb0c8118818b115426080b31b161a5c00187b900de235466f4083804e15bc2f28129022e0aec2e5808319f1016635e841b0485009e0a580c5029a0164076819301da01640138127004a012c2f281a7020e00a4080800b2a7a06d421a813302a63e9a093c0ed00b2009c16d80a280b307640ae804b03b2009402c80890052041c00c96e703d5016602581d901da0314012800b029a1b040838019264a0164b7381f881db03b4047808481db03b404241238de2002a076c04b020e03b4005802529a200a405182d529a20f1408081af0fe2206c0518253138503b6062814c81b702440498a66818b031402585e5005a120c001812b0296014c1e1890b01221fc43eb87d51086072c00c95950162032466280a2818b0094014804b0906000c0a585c1018a04ac4538084818b031400c80ed00960bf409580a3012a01f4a89952e818b012c241800303b205440a5809103d60b7c05140bf887218f2025d4430096055c2bb819b032e02fc29c80c5048a055409b404b9c3a533c1be81570bca012c936857716c6135c0aa944107aa54240ae80db0032048c0939005041a11f206dc0db027a0512091c6d5024e048c09ec20d2009049e0a2813d0daa049a103c965289e1622025c57702ae510c02593af0c0a166426096d68097510c058876706fa533c70e804b003108162cc932284071eac56541f39286490c50441e3873253aa0c3c1f3136a078c0c342019f82080475f417d999a05f2100c16d1f4107f67df816d1f3d07ee226809483f30efc1fb88430fae559408f41f78f42050458a41f59f3a3aec0b68fbc83e726d40f9846b08ba3c4a0f9cf0908ca44320f5c3bf06a907a61eb899683cf30240828aba83c3140c285813483bb1d848ac41db8a4e3bb20ebd673043d073e2bf8796839b02140e68b8d15b60c6c0b581cf0af2170c9c493850c0a168427b80b902863ef43568cd1247a11420e7ca67063605ac0998b7f0202073c0a0862c839f05ac7ce857302c610445aa41cd94ce07340428579039e13d45c641cf8bc2180c2e28b6f05862de20e6ca6702020c6c0b58f9d026624a404241cb87ae0db46c441c981460bec00541c189e217141c78cc8837b22ec0478a6e837717149f441b78d623a740b98f8c83632e4465586ab1929068e4e98b18833335540b68d66830713dc39c417d9a8a32dc0b68d60801b05f400686110c420324051417d82fa060a0c9c2fd0015060e31080850dee0f2c00682070532387400185e507da54a431095132a4a5724036815310b200a2006c0b90066276ca32817d03260f2c0c185e7104a00340de417d8c4205f20c9c0b900660fb41e58dfb111a4ba41058586830340a475f81731f4100361f69595001a161a0bec885001505ee18581012bfd05e6171885e82ef052c1df83d7297e021a018c64f0caa1ce2001c003006105a600194e482bb000caac4153800652720a8c00328d505360018c8c8297000c56241498006267a0a2c003152504f60018bd8825f000c614412d80063052095c003186d049e0018c2e824b000c629412380062eea08fc003193504760018ca08237000c58b411180062c0a087c003168904360018bf88213000c5f241078006290207fc00316ad03f60018b7481f3000c54e40eb80062b1a072c003155d038e0018a8481b7000c53a40d380062e9a068c00318c5033e0018c8e819b000c5c540cb878a255204ec09d26bd031e6a992de8187171c8b58048816f56cc91940b38f361e7411040a5877e14b4ab240a380062f2a029c003194d0146086801a809300cc05c8577008634d404d8018808700cc05c81a50086172c04e94bc8087026c01980b90aee010c02880188087000c029809b061224743658c4f18ae010c0248c4681374e9c01980b90aee0554001830900a6017401980b9164e026c04282e900b2021c99b80a28137014c001808505d22c9c02e809a8147000c654880b016a34cc5e5409d89fe122a04dc05907ee211c3ea8c8d1b8631ea043c003164902160018b888103127c9aa407b910601ec895846b222901ee23796a080eb3b9486080db1ead01a60018af880c3000c41b405d800658c2029c03301720174001802b27660c22015c033017215dc01585dd0c1900ae001802b006602e4029830905f2113c48685771a2a01843c0960680c3000c01980b902a624540cd82e50042016c40089ba80a700cc05c802b121a34548eb81530f9a0082015c0f9005501462ee85fe805700cc05c805107e200ac22787750eee24348a483d1038215dc0d2856900a6520c3a3806118be10fc0434061a906021404d4053806602e4028890d0aee0f4407e815300c24aa40298401032a16642a2807880a7014c0c5806880c3243401980b901fa054c028802b0eea1ddc2b4812107a215dc0cb819b00a6016ca2e854500ea16640fd81c304fe082202ec5c7275d014601980b90aee0f440d2808100a2520c02e80610dce06f4042859d16c606041f8807a80a300cc05c890d0aee0f4407e81531e5650ac5b1840108ae) (q (ReplayFast.packedGroup 6 0x1bb408b8aa922de0ff4420884322a21f5c5d9813f23da02e42c1804b135e047c0d9411d961e047455480430f56369404a85df09e22e7438c884109862dba08ecb0f05e21eac1ee83bf07fa210408e804398de04940218b0e824b0bc43d586f107ba02541f981251552528463741258186000c03e806d1d620c1414d8306823f31d40818a2e823b2e7404a4117812a1eac25641119232000a084d4e918dd04161bb80b907d2346c8aa8841184636541c281e881f315e429b40bf877e0fdc42187d703120e34ae88c84817b13d4748409b83ea000a043c6b108ea06da042c36f17a9014e2d18600808f02fc16e404387b60bd4023800300862aa484394a0808f320417a87ab008e308a021c3f301860094021402ba82a00aa00ac01501563cda023c5db02c100be088810901f2585409240278256009c0838053004a00a41b38105005e22241bf83eb05f6052c793808505ce0aba017c12b005e021c1f0802500520d9c00c809b05de05dc0a5811d0daa011a017c025005200bc1f188c90032026c17783bb03d2052c42088430daa20bc3eb811f29d20534219811d109a04ec05e410580a6009c08380a302a604141bf812b004a00a41b38117010e018c7fe41178146054c082837f05b604ac1ef802500520d9c18581a1049602ec08e94b523e60bf46e380852c3e208c435410585b604ac1ef802500520d9c185801901360eec0a586d503d2081c08f88410afa4554417835702760414043880b005d04163b3870f023a1dc401740c581b6031407e4027822e04140958019010e00940148027005e1dc4177893c822f0414029808702560094014800d0296067c00a8085005e045c0518a2710620d6c013c0270239045e00a808502d60094014800d02960bec1738116820b014c017812b004a00a41b4814107c2176c380811d024e01b43e58105008f011c08f4127825605041f0802500520c2c1b495150ff620cc0a983568233073408741178202023c7c992b91e7d02f62be83ef017903b67dd816d1f31039e0fb87a1184d034e2e192e527110346099851f270d03262e2847907690316049808f01c902fe13380db011e2a9204cc09912b1017e06d805f011e2a6204fcc6f0d562dba04cc721008a456204bcc090202079a041c0831e5a1bec79740838de61c0c798406f8b86489a034d2b10c0101767ed90f502e23c4202cd0eb21e6118477b402783b2012c013800d004a179402c800300d2025c2e5809500ba01bc26681d50096025c0128027001a016400185cb012a01741e8808317c501be01383d100960164001806f0b32002c041800d0bca2f8c08b96d70ad61e0c954807d02d2428c39286ae812f002c034804b00b2000c0418027001a00942f281a7013a025402e83d1013e071421f89c9012e026406283470b660084284845706921a5c05f40c58b52131c25c811700fa061a04cc02701060f440e283a90b5e0312034c04b00b2000c0418027001a00942f281a7013201a42d583a90b5e02548d880c5013a0172062c083004e179404f89c912f20cca04cc0250052016401385cb001a012c0018095018a02641b980a3023e0b7c082827709c50316013800d003102660a880d307ce034202ec01902a20172034c083004e026406280c9037d0176014801900d20dcc02e8105023d032602c81a70bca16cc24080c90082012c9288027010612c4001800d22b6132c073856102ce02543c0844c81cf01a404a844d0f1605a493840c98106009c0548247038a0e6c1cc9411066503160418be1004d02fe03e81188133020c01385a90a16026405f83d1013e071415d82cb03e102fe26d804b00b2000c0128027001a025403780690032031407380b12c7615242ad80be818b1f54423802f07ba138c01440bf809601640018027001a01a404184570982074c1cc81c5113e0bfc7d44099804e003402580590a1616a404192ff2a160aec2a4855b0132027e1e896168133000c03482ff00fa3ea202cc00b004e00342f281a708f217342799651013216cc05f850900b2530204cc0270b9a11e400580830bca16ac3cd91b10132027c123897907e902fe00586e50dc213cc01385cd08f217940d383470b6614241218221017e0fd2041c027001a009402583810105017600c805d0555020e07680c507de03248cc804b004a020c339928b004e0034851830502d2466417f96510006025403781531db103b600580c50096009c006816907de057401283810d2e020c06480ed08aa19cc94583a9074617940d381d509821324093854f0f0a1dfc2a481b90e9601d42b482fe824f012c013800d02d200941c0902481db19cc9459619001a091c2aa81d1007a049a064c00b0192012c01280c50732009c2f280ed03a2045c2cc81e1007a070a08bd6d70efe15aa076c027018a012c01280830ce64a2c064800d07020fbc0ae8169073258649638247007a070c7bf87232a3903260258025010603141cc80270bca03240ea80ed111a0e22076c67325161ee40fd40c982b614ec8df81fa818b025400580c501da011401b8027001a179408b962b1dd21a5434b8221069211fc26c913901921cb40ae81da822f012c0768037008a031401e8027001a009408b807b024e03240ae80711dda3c5c39482ff09c2543c0a64127870205a47ae41178bca13048ad40c581da00f402280370106) (ReplayFast.packedGroup 6 0x31407283c5005a04040f780d50195004e03a82fd017e009407e810d04a607bc1e080cf0f32004c06280e50436067c40a938b025d004e08682fd01fa0bec1e580132b9202e40979513116d01d617d81c900ea4e8c5374075835a01d205fd3a309ea034c06e82fd015602fc0478b7881bb4fbc00140d3a7462aca03ac1c900ea4f7c001407585fa0bec03a80ab017f05ac03e80471d1502ce37180b2812b0f1c1bc84a280ab1b643de404b86fe054c09181850322051405f85e125ba161c02a908129920e641d283ef007600d4182814d1a6a012c260828d08b6224c04a40bf8246064405f803b01a634d421f40d3824606140c8818b0d1a4b4c05c815500a102fe091818b01a6064405f8123030a062c06e8b1f092e1df405c8b63275d03760c88145029a016c091853d08b648e42ef86250c3203720a2c123030a06443c085df0c022d8c9688144817f02fc09181910bbe34d49c3890e817f052c05f818503224b443c08144829702fc0c8814d0296416206ec6010b860df406e414d82ae416205fc18b0246064469a81850d1a0df40a9814d06c605745b1878120c6056c1ed82ef02be1eac05f8aca82bf3024648837110861f5c4858ac882bb4ebc091415b98ca01cc82c4157a086045c81a41558efa23920a9c12303224f72029c59b00a50546170910a829b030c091414b915a59ac11341238246009a0a2c05101710056236801480e301c400a413f89c2005209ec4ed002904ee2358014826f11a400a412b88ce0052092c4650029047e2318014823b118400a411788be0052089c44900290426237801481a715e40694105a6aa075a009c2990025040eb7383f881bf193c8fd40b381660d3a01bc5c711ce00dc455405180a23ef206bc5790bf617e49a840b5801a233c0b140698bba01a2058c1a3165101d60de80db166501ae03a806b1d1d02b602184cd0e6d029617782f305b62ea204fc19d02ce000a04dc1950135016602c801480f701ec00a4095815a324404a901720a61c4c8324095812a1c143839010812b40dc80a90510e1a4d3a044c001236a4d7424a91b680e71a4400a406b81be03647ad405980b2507c779846521d1011e03980148087061c00a402b9dd20052011c4250029007e12983c5011e09c40f78028802b010c04a801f002a008c55486f71252293a00fc01f17e601ac00a80231552025473885c118de57442c98c74803f011c5878c75190200540118aa9005628bcab18387003e2dbc08193c718de308c04a95150ff61f1c2eb8c79082e00745d982ad18f9011e04a9385012a170c1e3876106f615e43cb87910cee1de418a8745067e34d4b41401580d6011c044801517e5022637b8b0e808f1fac8aa8047184501ae0158a2e802b00ac5178c81002a02e43f5882f06b6308a00acc23012a177400a802315520f0c3f7882d0fca00ac2b98089000604041b4817b03da027c58783ed174638dc9ca86050276035c0ba84c100d654cc0348cd91b95027e3f7882d00462aa41e1817b06d2040418587e50fd620bc0a083e106ae08940ba40899e02025200ac7eb22aa02540158c23145e00544948b0f008f54546404015805628bc1b48023155204041e1831b012a31d409988b118f20074637802b145e008c5548c812a2a024400a8b0e805702542bf93ef27620dfc01587910f2e1cb466c402b805602542bf8089008e193434c8625274a165c439404780560dfc011809f230e4d94052804701563d247a0823d1e75029648c8094813f025448c837f012a15fc39f808900564ec401185df2712180443983010ca616642cd859d0c32196c1e493c12582078c249960326de5c22044d3df012900ae04a93ef09ea02542bf93ef27620dfc027837f012a15fc3ad80891902308c63c87710036044c01540898ebe500c1f580950afe0dfc2ee93950b32167c015806926761e52015c77b0d7655d419d8039263d008e011811d0015008e48c8095274631f404a802b188e171c052839908024ddc1d293a5001a0fac044807f004602c404f828f268602d43858703202902d680e870720d5008e3788023016a41cc80e86ff0f1641aa05ac78b0c5502c683790170e221e2c83240a58de2171c9d281a500860f2c006938f26f64fb4206818f01124eeca3982610d96027c6cc832f0af25862044c2cf01122ecc6408ae1161e31bc2ed80bb09ce32c2021cc470057320404a85df07e6025405280c3155200ac5b7804318fa45dc05887d7108602d2052c04318fa025451780a5023e2c3a052c02b16de0f7451783771b62210c3eb884110fe01b403e804318fa02542f080b11552171c052918b02bd02c604a8dfd1b5a045a052c0950b8e391463a93951846175c05c402b808631f4015811d155100ae1df809500562c3c2f0804318fa0f741778105145e0ddc05280b107ed04161df809500562c3c2f0804318fa15fc61185fd03d202c63f68108805702c45d9880b22aa2104015916f016b07a4611402b81622ecc2ed83f3012a171c0158a2f125e041426d93e68163071c1f9804318fa02540588aa900560492058c04318fa308c04a83bf03d2210442191550fae02d4a7480b1126e31ba094c3811d65049e3608182824b28bc5878095023f1f8408240a587ba025441d8c7505de029208ed3a30129045e637883b18e9010e08e81a700860bc43d583dd012a)))) (q (q (ReplayFast.packedGroup 6 0x21400f40fb8b4a0ea42c3952902c902166d28085008e03ec8f78cb88017048c2bc800a81f7050c6b1400b824616941d4859d0386100401e93a7245a161c339961901f600041d9879b0ae602e407e88ad2382459422d84c109ea13c416686190d06195ca3980030eca1e3c14783630016369404281032c0103f6091859d038602041d48401274e19cc94680fd0016103207ec0490f1600fc07e40ff8862048a07ece171996047470a40f18abe00aa02ed1c100b903ae92b812281d3247c091403f807e07ca02ec56700ba02e4257811d02a102165838085165103968a3812281c732f46618cde817b3aec821811d206902d68e080051fe90036023813d01d1002e038800b01c6044407280b9001a050c03e80b51d39003600580e301ca004c08880b900e2003403e80b501e203ac48b8afb06de02f2078c9171d4e2bec0398b2b06de3aac3c18e9e81d7245c75440e5919e002a071d3a70017004c00540e189fa0a7206ecc4f0f56325206cceb30f163aea06ac00f00f1034e009807e819f3b5c7f3907b04463b943c58eec807f0ddc01f40cda17e3b9409590c4819704f409f8c90818b40cc75c811d2081030e0848061239244d2060ceb5026e3af205fcf9b1f3e042474c40bb817e02ec09d81371df502fe8758ef7002a43ea05dcef3021243ba059d05103fa04942aa9044815b04ec81b40999fc204ec7ea40918f160d0a042c7ab165901de002845a80ab015487e40759d7e40e408e904680d73b1c81f811d2099018609d911680ab3bf409d90f0806b3b04824812b023a4174833903b0af25a72018c0611d7100a621e865902d6011c48793550cba190c0998e8b2496024454340278e821e3a012c111020d007602380a28033007409f8018803b00741778c4e8033009c01a8019003a03c40014019806a009c00e8003008e00a400c80250af20e04b2e803101720b3cb4a81ff23264b243c084ae806315e4b2e87610b860b3c0ee850315ca01dc04c8067066a23ec12e84f500e900960188027003a000c0238035059e009403a810500aa008c75a405585e63242018c01909ea0152017c79726be019c3904029804e00740018047005e00d4759402589ea006200ec02f006a009c00e8071004a04a200ec4f1003a01d4052825b0b8a0b3c6ec8035004e4f9c0b182ef05e601c451080291d39007601a82cf09ee02ec01884cd003a264a018c2cf006a0214b2984f7017600c4059802f017e01ac25380ad0e3619f205fc03501761894a3a82cf004e0e0418a875b017e010c71782ef05ce0c5c4f640bf8f161e04102874a81670b3c042953b2ca5021601a84f7017600bc01382cf010a0e0400e81270262022e8109023024a3aca042c2cf09ee3b5436881270cea00d405d8027003a1afc05c808b008e0bbc0428cb70165021600e80b9008e00d427b80bb005e021405e814705b62e6a05ece9f0f163a9a059c2c10165022e1778a1305b627ec1348a2510e22782018c63f057e00c2017c02705de00ba042c01d0182255a01fc1f324860212018c0ad0e6e00c41314035804e01f2017ca2306de3062013c0c5059e00d40139405005e00fc04584f500ea0294046814d04b64ca419888df058e0b14840814e811700d404540a380463c1a046c4c10145022e017808c807f0b3c27884f5007e01d4052865504b612741cc865724fa51f201fc2cf199213d48da829100e900d60139405018600bc05e80bf2436010406284f5098200d46a4814c806b022ca0280bd018a009c06180bf278a0b3c05584c50982486c020803f006a33a4aec8048818b009c0178604817f009c0178d34806b00d4a6440bd804e501406180bd006a01e46a9805b112102f601782cf1eed02ee16787568147464c25f82c6804f501400cc01905ea009a017d405005d00ce01980b880c3414400a90328093018475a8ebd022e3ada017c57f0aee15f405c80250092022c177802f0259022e05193df0115028ea0281d90149023675d80d91e8d022e16793b101160b7c00c408b83b2028a03ac2ef05e60b9c5b2406d829a01144a640639d3a150475b406180c240dc08e904480c304ac00a903080ab0bbc1798c54805b15dc4824029982e0504582401f994a316c3d58ca2802700b47ac801f0dee01840e4801f05fa004c02a80db01560bec3788063005207bc03640638232043c001837f00c60bb407f4061803e0bf40098055015601d427a806101b604fc748407589ea2e8c9048604803f0bf4009805501b602ac0388e8b05fa007c03a937326e2196c03e804b039d007e038801f05fa004c02a80db01563a3404582fb298d022e00f82fd00aa02ac03a918309ea3fba03ac01f05fa004c02a80db01560bec012806d9e764de49be931528bd018602380dc803f0bf4009805501b602ac00f807100c24f7c00f406180fa04fc05e401f85fa004c02a82cf0392009403083e50176007c112806d14ce043c48587eb22aa202c066406d84a607bc15380e32cee208a00fc2fd004a018402a81c90176004c06d82cf01c21f3c8aa880b0fa2205c075801f019901569d1802d8de2009a009c0bf0026000c03a82fd059e03f40a4825300da033c3cc83e7005a003408d81a10176202c01287f90ffa043440b961f0faa2044413837503de0f04139830d061e0384108824f049248ec31c808d0116083c02a402d81fa) (q (ReplayFast.packedGroup 6 0x4641bb8d4912f6061401686a90ea90166014815b0092407c810811d01b10116042807d0052015402c80850006010401480c4808304fc46b403f80823a8a01dc09f1fba04247ec4029816604540428119005201bc01d803f020e000c4878086807f000407e81290d5a46ec21f861d092a063201dc029023202240428029025200ec059806f0232020409e880900fe4d7402a8115007e01146fd8587010e078c0ba8002808b045408c91bb22be0e5c3c7403fa2b64b1caf281550746078c6fd80af2ca60bfc01f80cc807700ec4cd402981d201fc08c935d00aa021401480df2526024401f808a8053021408c80b5007601140ab8028816b04640ab843e816704649ae808519e60e7c1d6833d00aa00fc6be407f822a04640ab890480cb04cc90383c729c10156069807f00ca0f2418081d900a902667cb8f99023a3a6202ac11501320152032c055022a021420583ed02c50156042807d010a045401280b913b6011c27d8e9c80870004666805480833aa408f8ea48053000cb518029017d00f618386b90609004e08a8041002604640428dfb087e4f5c01e40418026046402093552376187421080ff022a010c24c810d0131010e0d380988027482408c80430fbe19b4210801301fe0322009c0430aaa19fc45680652daa00c404280cb0e6e1cbc0098893050a0a1c76680f501de37541c04099810a058a00ac165013200540848fd0815b00c408480ac813f04940958fe0813b3af408f8eb680eb1504787402d805a3afc03a809c80df000407e8129268e0114294849f092a37fc0be861d00de03cc08b850c813b411c095906480eb02740168074813b416c94980850f16060401240898c9e041c21e406780ce027a037c04501e622acb5f405581fa01940c8819502d603da016cebf00de00b421180550222011c0018085020101be03780fd20b501be75f802d0276414a02ac097020e4fa2016cd9701120154016807300c3041c09184790222025c4c7854f023500b6044802d00ab39cc71c864f0c1500b66cb802d096e40e40cb805500de05448e4809b0f1901568da8126805b00b4097911300c2022489092811fae021400181710f160152016c111025e02246cb809d016a01bc3dc91c92266030c059802c816b365c48280b5021e16cc28e9134813b46d404e8127915a02d40f2409d8b3604bc0448455013a14ac0939347005a47247d8816d1fc502766cb91352392019c04e412f8112365c7858f2919c2193c0c9843d0882043c00291c1244e049c25b812e8327193c6708d97007a032402091bb0a3a01ca044c0891e16064c79041978726044425b85208137041c25b929d00de1ee404d4193832615540cb9347040200b20cbc1930a9233846cb80c8832733843458d97032622b48da81e4811340e40238088832b044425b817c81131a2c0ca8089115a08ca044c109032a44b46cb812d011208fc84b419582ae00b20c9c11b0a3a032208dc03d019201048dd861d0c320954286402d8006046c016419181fa04a43ef84b7020e05f4001811b0841038601180e0831f10840be41879d76416400a903480f344a403c911882fb16cc0808001874200020bbc17d000504de8119027026e407a0b2cea51d4204dc754403797de227c004803681ef03dc25e816482bf00e403e415b810a01f209ccebb0256410a063c10f025d01e608e8f22809f025403c83070c3219d40af81110202043c21e80790cae025402984d902f605dc05e804b018e42040279319079a04e204ac0790cea1864312814f06fe014c0bd804f012a04440af84d902b635240638186812b01e40a7837f009e19d430c862506fe06749ac819b00a604440af84d902b6352431a8094830f420404ac09503c6500a03cc72d020901b60d5829680af045c039403980ae00e40c34057822e04b402b805b2dae166408040398096045c8128117009601e401c806d23261aec33c801f02421a62036c0391fda01b49948223200101b6025811700d9062e0968117021e140c114827b00f1035636181210aa1001e00380d483133ad47ff82251fd5061e08b8104824319340908790830b31540118c90824706ec0914035806a048a0c1c1cf024505ee9d3812281f303e4091402f805e048a01bc0370245035e06b812280a7014c091406980d2048a0bbd22102450346068812280df01bc09140c98192048a0bac1c1024505a6494812282c31834091415f8cfa048a0adc8730245055e48c812282ab23a409141538e42048a0a8d0ad0245053e9f78122829737b40914149a75a048a0a2d389024505069d28122827b239c091412fa3ca048a096c5dd024504a62fc8122824f15b4091411b8af6048a08cc5790245045e2ba8122822b15cc09141118bbe048a087c5c3024504362f08122820f13c409141058c0a048a081c60302450406300812281fb17ec09140fb8b8e048a04bc5c5024502162bf812280e734d4091403d9992048a005c1230b3a16943008001824615fc03e81230002002c2bf857902660ea401e8085081600943c5804719be32cc0398096810b02146d2403d824615fc27b803d0005007e27a81228003002c00083a9075e4fd46ea81230afe15e4ad98da5251a007c042c96d007b011c65c401f8246167492c400b82460ea40059415004a4fd49d18123282a167420081150ae603ec6d281c3007a) (ReplayFast.packedGroup 6 0x5c0ab801d001a4a74000923f006d007600a8001030d006e00d819a8033003c6484015800a00048e483930f2d002655082031591001600e8001000a006400a4005803e0064002800100fa061a002c00100320014004801f00fa22b408391b51aa1007e002804b0066002400c8001020e007c6a9845b0c3222840c3401f80120014025837d003200040c38107263a12fc00b84c1003e22b401d808d060e00f40f18c710cae01da01dc017060a029483d400982ae0064002801d0002002403d401d809601f2008c00b003a00fa002c005000201cc00c812d007646d40088145072500468c9844702be00043c68dbb0022026a01dc001088e057c0c340198f02000400c80690076000403987810096006403880b90086193c8e48441029627f425740438076000402580bd0033010401d800100e6003c6a4800b0096032c0bd86791caa1a643288043238204c46a991930222005c007801900e2033cb4b8307060a12dc25f81e304b6422a021c03b001e19e434c865123263954020800100e6005c3c3800b0096054c01f8023031101060009062807701f400080730006011c763807d000a003c01d403f993e32743d58c56807700040398d49001600b40018047022205148e480a3017a12fc64e86f51d8100de00b8024806b00040a64029a6ba4b540324013802e003c18280a50051004602680e2801b56cc945400b800a007c008800d000200c4088801700062c640d386f702d2002c02980d10c863e72006c017000600c400f8c9109b632542ed804702f22edc61582f31566005c0019515101e1ff45fd87d506f60ec4009800c80630004015c11102c100a60009012804f05fc00d40218222051200dc005020e006c010811100020514487814d2472012c3ca4021801e000400d92d101721b34028401b822e00e40ae84471261005e000814f002e01cc0104017a762006c025801725a2048404a931a8043006c00b804b0042053491c87948043044400d8145121d006e039801b06fe1e540c1819d033614bc94e802a8037006c007837f276204840278698803719e400b96d50215005e0078117002e0dfc090933b002e05742cc800f022e1b0c9884017802e015c0c5804b0306111401c8447022e053200bc37f022e066c0ce8057002e1e543dc80f0802f045c0cd8159002e04b4087850300da10ea00bc59d0016052200ac13920b1004e00980db011e2aca009c0db16f1002e1d0800a80230374648400f803e0012004c0c712090016082800180120014000878b24e60082004c0010f1649cc004807f013a049408490448013003c08c800124e600240ab87b880130014000878b017e001400087830f1604540428119001202e4009801b002e2414008801500c1006e66b816d1ad1005e00d801702da01d2004c119094a0022010c031015a030200bc03b007d00566798ccd033100464828cd719aa046a007c0850006025c004c0eb000b046404281150002005493980fd020e007c0028009001e0a249c0865701ca116cad9801102ee009a007c085022a000400a9273005a1e243c184bf020e000c26088ad0f16006c0238eaf1d7a3b0c7608e9503be19c404186390e761a6c152886c8013000400a80850086130496381070006007c08a927306c602e4365802d036202c402380a0800b046408a812901fa00540028107001e005c042800124e600240ca80f30052029c2608f32801f03f400a8119010a04540009273020e04a40028009032a1304b32800f004200a40538f3280532f84054813c8043045408c80fd002a02140008129000a22b43c58135066e47c2004c1ab034a06a40bb95b30041001600f84b7020e0024002966508b605f430c86232cde114c36440278a1a065200ac0010f16021400a815b009233cc0374015810a01f400a80010f06006c3c58115010a02e4031802501da04ac0fe401580021e2c08a80850232056c02480fd025237ec0b191bb087e069c30e8495031d00060ab802900aa021408c8003006a011400a800101fa010401392b700b64a3409b816f1f2e006c1a683771181009e05d817101823ae2000c001008a005401a80850006015408a811901d600dc0358059004d00de00180b9028e050c02d803709824b1c58f80e70df20384526402781d6011400a8035010a000c043802700d735f40b88cb68003000407f4045806a021402192810025005601a80850006045408c8045002a4b448e08041010201ac0d295b3036d02060008d69027632d2020c115006a470496880850006015408c80fb01fa56cc35880411ab901ae00a81110206016601a811525a202140018087096e007c0444015806a0214001802902b600540438d61004f000407e8129022a046425b819501ae03cc9d48026808b00a47dc4035810a00a401a807d009100d608a80b9010a000c01a877f00361504810817100fa3ada01ac035005202147dc8fbb023a0b5a01ac119010a045402c808b005201140ad80490efe006c035801f010200b404884b9237a001401a879f0dea32aa048c045003e0464042811500b2022c014815b00920004044408b834e069405b40898c92035a040c001022a192c9c086c50d42035a02cc059010a00a4001804502b601243c28055022a02e404c81731d863adc75a8113003e1dfc00d873b064a4a5c46e91b30482144432280850006))) (q (ReplayFast.packedGroup 4 0x1cc002800d003e00dc003968d00cd001e0208009000e0014006801f006e0004039801d005219e433a8079007a01c40168f250dea1e7c0254007801a001400f80370002001c03e80290cf2013a003c00d000e001400f803700fa00a413a8012800f001400f800100e600f40008073000a007c01b8399005219e403e800702f6004cafb804f22fd00360188019000201cc00d8005006a00343bd814d0076111c02d8039251648fc001400d803a0014000802f007e009c0068496804f009c24b4035803a006c000923900fa00d4013877b01f2125c01f403ba53a053200dc005002a00ecb464019800201cc00c80210029006600080bd0002050400e800100e64a74002810f001e006c012400980820004015800100e60074005800929d21f5c42183bf03d2011c3d58c3e802300640268044801f003c008403f801e00fa028c00f0361013600789a08013003c004404b801e319a024c00f0d95011e0078c3a808b003c5b240438d562d9a017c10f005d00f60078d4880770004700403780020482019c00f171900a60078698802f005c627401b8002006a00fc0010f2900760028111028a044401b800102c2005c00e800f003e003409995b300521bdc8d280d50d9a017200fc001006e059c00b807c803b00040ab8015029a0444000879502c2) (q (ReplayFast.packedGroup 2 0x2a001c003004a0004039801d0092002c01f8015001e008c92891171ec2014404987ab0065000e0008073003a000c004802b00bd000e00e800100e6001c001801524a2003a004c01d18ae000403980151ec2008c0054007803a0004039801502f6017c0558017009200fc0118f6300860042002c0410002) (ReplayFast.packedGroup 0 0x108041000a000c000807302f6001c06d80ab00023d1a003c00100e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38757 : (runProg 6 (evenMask 217) (s38757,get4 s38757 0) p38757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h124 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38757 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3467,(R (R Z7414 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z930 u84 84),Z4975,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1632 u16 16),(R (R Z5636 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6474,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,Z7495,(R u65 Z221 65)⟩,⟨Z1132,Z5118,Z1132,Z1132⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R (R Z5788 u62 62) u100 100) u126 126) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2614 113),(R Z6688 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,(R Z4075 u91 91),(R Z7713 u44 44),Z471⟩,⟨(R (R Z1250 u72 72) u84 84),Z5259,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2107,Z6062,Z2107,Z2107⟩,⟨Z2849,(R Z6838 u128 128),Z2849,Z2849⟩⟩,⟨⟨Z594,Z4538,Z594,Z594⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z5493 u127 127),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R Z2290 u100 100),(R (R Z6309 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3087 124),(R Z7111 u44 44),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R (R Z7435 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u20 Z990 20),Z5008,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5668 u91 91) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6516,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3763,(R Z7571 u44 44),Z292⟩,⟨Z1161,(R (R Z5146 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1965,(R (R Z5855 u62 62) u126 126),Z1965,Z1965⟩,⟨(R u113 Z2713 113),Z6769,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R Z4152 u100 100),Z7754,Z499⟩,⟨Z1321,(R (R Z5301 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2170,(R (R Z6110 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2872,(R Z6864 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4607,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5531 u91 91) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3233,(R (R Z7197 u16 16) u80 80),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R Z7453 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z1006 20),(R (R Z5049 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1761 u100 100),(R Z5708 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2527 49),(R Z6568 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3816,Z7635,(R u103 Z342 103)⟩,⟨Z1194,Z5179,Z1194,Z1194⟩,⟨(R u103 Z2010 103),Z5978,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2776,(R (R Z6789 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z518,(R (R Z4247 u62 62) u126 126),Z518,Z518⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4702 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5571 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6402,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,(R (R Z7302 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R (R Z5745 u62 62) u126 126),Z1822,Z1822⟩,⟨Z2575,Z6624,Z2575,Z2575⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3852,(R Z7670 u44 44),(R (R u8 Z374 8) u16 16)⟩,⟨Z1210,(R Z5225 u100 100),Z1210,Z1210⟩,⟨(R u8 Z2043 8),Z6012,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2816 103),Z6813,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z560,Z4380,Z560,Z560⟩,⟨Z1386,Z5457,Z1386,Z1386⟩,⟨Z2236,(R (R Z6234 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z2988 124),(R Z6994 u44 44),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4926,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z5599,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6436,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,Z7371,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R (R Z7419 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z934,Z4980,Z934,Z934⟩,⟨(R Z1654 u128 128),(R (R Z5648 u62 62) u126 126),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2491 49),Z6484,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3733,(R Z7505 u44 44),Z247⟩,⟨Z1137,(R Z5126 u127 127),Z1137,Z1137⟩,⟨Z1940,(R (R Z5805 u62 62) u126 126),Z1940,Z1940⟩,⟨Z2626,(R Z6712 u128 128),Z2626,Z2626⟩⟩,⟨⟨Z478,Z4099,Z7733,Z478⟩,⟨Z1254,(R Z5267 u127 127),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6072,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2854,Z6842,Z2854,Z2854⟩⟩,⟨⟨Z601,(R (R Z4548 u62 62) u126 126),Z601,Z601⟩,⟨(R u29 Z1471 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2300 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3094 124),(R Z7130 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R (R Z7439 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u20 Z994 20),(R Z5014 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1729,(R Z5675 u91 91),Z1729,Z1729⟩,⟨(R u113 Z2514 113),Z6536,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3769,(R Z7581 u44 44),(R Z296 u72 72)⟩,⟨Z1170,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1170,Z1170⟩,⟨Z1969,(R (R (R Z5868 u62 62) u126 126) u127 127),Z1969,Z1969⟩,⟨Z2737,Z6773,Z2737,Z2737⟩⟩,⟨⟨Z503,(R (R Z4182 u62 62) u126 126),(R Z7778 u44 44),Z503⟩,⟨Z1328,(R (R Z5308 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2177,Z6120,Z2177,Z2177⟩,⟨Z2879,Z6869,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4615 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5538,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6350,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3272,(R Z7231 u44 44),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R Z7457 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u20 Z1010 20),Z5058,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1773,(R (R Z5716 u100 100) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2532 49),Z6580,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3821,Z7641,(R u103 Z346 103)⟩,⟨Z1198,(R (R Z5188 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u103 Z2016 103),Z5986,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2783,Z6793,Z2783,Z2783⟩⟩,⟨⟨Z524,(R Z4322 u91 91),Z524,Z524⟩,⟨Z1368,(R (R Z5441 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨(R u113 Z2939 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4715 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z5577,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3335,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R (R Z7477 u16 16) u80 80),Z139⟩,⟨Z1107,(R Z5101 u127 127),Z1107,Z1107⟩,⟨Z1830,(R (R (R Z5752 u62 62) u126 126) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R Z6640 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3868,Z7688,(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1215 8),(R (R Z5233 u62 62) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2047,(R Z6028 u128 128),Z2047,Z2047⟩,⟨(R u103 Z2823 103),Z6820,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4432 u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1416,(R Z5463 u127 127),Z1416,Z1416⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨Z3011,(R (R Z7053 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4952,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5607 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,(R Z6446 u128 128),Z2435,Z2435⟩,⟨Z3437,(R (R Z7400 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R (R Z7426 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u20 Z943 20),(R Z4990 u127 127),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5654 u91 91),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2499 49),(R Z6492 u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3739,Z7516,(R u8 Z262 8)⟩,⟨Z1144,(R Z5131 u91 91),Z1144,Z1144⟩,⟨Z1948,(R (R Z5812 u62 62) u126 126),Z1948,Z1948⟩,⟨(R u20 Z2647 20),Z6723,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z488,Z4122,Z7742,Z488⟩,⟨(R u29 Z1267 29),(R (R Z5276 u100 100) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨Z2858,(R Z6849 u44 44),Z2858,Z2858⟩⟩,⟨⟨Z611,(R Z4576 u100 100),Z611,Z611⟩,⟨(R u29 Z1475 29),(R (R (R Z5508 u62 62) u126 126) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7188 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R (R Z7444 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),(R (R Z5020 u100 100) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1736,(R (R (R Z5691 u62 62) u91 91) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R Z6544 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3793,(R Z7611 u128 128),Z300⟩,⟨Z1175,Z5161,Z1175,Z1175⟩,⟨Z1974,Z5960,Z1974,Z1974⟩,⟨Z2757,(R (R Z6781 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z507,Z4198,(R (R Z7802 u44 44) u128 128),Z507⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2183,Z6132,Z2183,Z2183⟩,⟨(R Z2888 u128 128),(R Z6880 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4667 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5547 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6358,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3286 u60 60) u62 62),Z7278,(R (R Z3286 u60 60) u62 62),(R (R Z3286 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R (R Z7462 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1042,Z5064,Z1042,Z1042⟩,⟨Z1789,(R Z5724 u127 127),Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3829,Z7646,(R u8 Z357 8)⟩,⟨(R u20 Z1202 20),(R Z5212 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2025 103),Z5994,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2787,Z6800,Z2787,Z2787⟩⟩,⟨⟨Z539,Z4334,Z539,Z539⟩,⟨Z1375,(R Z5445 u91 91),Z1375,Z1375⟩,⟨Z2222,Z6198,Z2222,Z2222⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z767,(R (R (R Z4731 u62 62) u126 126) u127 127),Z767,Z767⟩,⟨(R u93 Z1534 93),(R Z5583 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6418,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,Z7354,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3672,(R (R Z7484 u16 16) u80 80),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1116,Z5108,Z1116,Z1116⟩,⟨(R Z1840 u44 44),(R (R Z5760 u100 100) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2590 49),Z6654,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,Z7692,(R u65 Z440 65)⟩,⟨(R u20 Z1219 20),(R (R Z5245 u62 62) u126 126),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2058 103),(R (R Z6044 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2840,(R Z6828 u128 128),Z2840,Z2840⟩⟩,⟨⟨Z573,(R (R Z4475 u91 91) u100 100),Z573,Z573⟩,⟨(R u20 Z1424 20),(R (R Z5472 u100 100) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2272,(R (R Z6294 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3018,(R (R Z7070 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z900,Z4959,Z900,Z900⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5613 u100 100),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6454,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3455,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3530,(R (R Z7430 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z4998 u91 91),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5661 u62 62) u91 91) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6504,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3759,(R (R Z7551 u44 44) u128 128),Z282⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨Z1957,(R Z5842 u127 127),Z1957,Z1957⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6749 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z495,Z4138,(R Z7750 u44 44),Z495⟩,⟨(R Z1304 u91 91),(R (R Z5283 u62 62) u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2160 u44 44),Z6088,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2866,Z6857,Z2866,Z2866⟩⟩,⟨⟨Z615,(R (R Z4588 u100 100) u127 127),Z615,Z615⟩,⟨(R u93 Z1484 93),(R Z5520 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7193 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R (R Z7448 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u20 Z1002 20),(R (R Z5040 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1757,(R (R Z5701 u91 91) u127 127),Z1757,Z1757⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3810,Z7618,(R u8 Z306 8)⟩,⟨Z1181,Z5173,Z1181,Z1181⟩,⟨(R u103 Z2006 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2764,(R (R Z6785 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z511,(R Z4215 u100 100),Z511,Z511⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨(R Z2892 u128 128),(R (R Z6917 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z715,(R (R Z4686 u62 62) u126 126),Z715,Z715⟩,⟨Z1500,(R Z5558 u127 127),Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z6374 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R (R Z7297 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u65 Z117 65)⟩,⟨Z1065,Z5088,Z1065,Z1065⟩,⟨(R u103 Z1810 103),(R Z5737 u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),Z6610,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3845,(R Z7660 u44 44),(R u8 Z365 8)⟩,⟨(R u20 Z1206 20),Z5218,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2029 103),(R Z6002 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2802,Z6807,Z2802,Z2802⟩⟩,⟨⟨Z547,(R (R Z4362 u62 62) u126 126),Z547,Z547⟩,⟨Z1382,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1382,Z1382⟩,⟨Z2229,(R Z6208 u44 44),Z2229,Z2229⟩,⟨(R u124 Z2975 124),(R Z6975 u44 44),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4911 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5593 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3399,Z7362,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3707,(R (R (R Z7488 u16 16) u80 80) u128 128),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1121,(R (R Z5113 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z3886,(R Z7705 u44 44),Z455⟩,⟨Z1231,(R Z5253 u91 91),Z1231,Z1231⟩,⟨(R (R Z2082 u72 72) u100 100),Z6054,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2844,(R Z6832 u44 44),Z2844,Z2844⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4514 u100 100),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1451,(R (R Z5479 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u124 Z2280 124),(R (R Z6302 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7077 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z908,(R Z4965 u127 127),Z908,Z908⟩,⟨Z1628,Z5620,Z1628,Z1628⟩,⟨Z2466,(R Z6466 u44 44),Z2466,Z2466⟩,⟨Z3462,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7415 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),(R (R Z4977 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,(R Z5637 u127 127),Z1637,Z1637⟩,⟨(R (R Z2485 u80 80) u128 128),Z6476,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,Z7496,(R u65 Z227 65)⟩,⟨Z1133,Z5120,Z1133,Z1133⟩,⟨Z1924,Z5797,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z6692,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z472,Z4078,(R Z7714 u44 44),Z472⟩,⟨(R Z1251 u72 72),Z5263,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2110 109),Z6064,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2851,Z6839,Z2851,Z2851⟩⟩,⟨⟨Z595,(R (R Z4545 u62 62) u126 126),Z595,Z595⟩,⟨(R u29 Z1468 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3088 124),Z7113,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R (R Z7436 u16 16) u80 80),Z35⟩,⟨(R u20 Z991 20),(R (R Z5010 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1712,(R (R (R (R Z5670 u62 62) u91 91) u100 100) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6520,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3764,Z7572,Z293⟩,⟨Z1164,(R Z5147 u127 127),Z1164,Z1164⟩,⟨Z1966,(R (R Z5858 u62 62) u126 126),Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z6770,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z4154,Z7770,Z500⟩,⟨Z1322,(R Z5302 u127 127),Z1322,Z1322⟩,⟨Z2171,(R (R Z6112 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2873,(R Z6865 u44 44),Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4608,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5532 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3234,(R (R Z7200 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z1007 20),(R (R Z5052 u62 62) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1762 u100 100),(R Z5710 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2528 49),Z6572,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3817,(R Z7636 u44 44),Z343⟩,⟨Z1195,(R (R Z5181 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u103 Z2011 103),Z5980,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2779,(R (R Z6790 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z519,(R (R Z4248 u62 62) u126 126),Z519,Z519⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨(R Z2210 u44 44),(R Z6168 u128 128),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4703 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5573,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6404,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R (R Z7303 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z5095,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R Z5746 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6628 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3854,(R (R Z7672 u44 44) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R u8 Z1211 8),Z5226,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2044,Z6016,Z2044,Z2044⟩,⟨Z2817,(R Z6817 u128 128),Z2817,Z2817⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4414 u62 62) u126 126),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1413,Z5459,Z1413,Z1413⟩,⟨Z2237,(R (R Z6236 u16 16) u80 80),Z2237,Z2237⟩,⟨Z2992,Z6996,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4933,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z5601,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6440,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3432,Z7383,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R (R Z7421 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z936,(R Z4981 u100 100),Z936,Z936⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5649 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2492 49),Z6486,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3735,Z7506,(R u8 Z250 8)⟩,⟨Z1140,(R Z5127 u91 91),Z1140,Z1140⟩,⟨Z1943,(R Z5806 u127 127),Z1943,Z1943⟩,⟨Z2628,(R (R Z6716 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z479,(R (R Z4114 u62 62) u126 126),(R Z7734 u44 44),Z479⟩,⟨(R u29 Z1255 29),(R Z5268 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R Z6073 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2855,Z6843,Z2855,Z2855⟩⟩,⟨⟨Z605,(R Z4555 u100 100),Z605,Z605⟩,⟨(R u29 Z1472 29),(R Z5502 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3098 124),(R (R Z7157 u44 44) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R (R Z7440 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z995 20),(R Z5016 u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1730,(R (R (R Z5678 u62 62) u91 91) u126 126),Z1730,Z1730⟩,⟨(R u113 Z2515 113),Z6538,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3771,Z7582,(R Z297 u72 72)⟩,⟨Z1171,(R (R Z5156 u100 100) u127 127),Z1171,Z1171⟩,⟨Z1971,(R (R (R Z5871 u62 62) u126 126) u127 127),Z1971,Z1971⟩,⟨Z2750,Z6777,Z2750,Z2750⟩⟩,⟨⟨Z504,(R (R Z4183 u62 62) u126 126),(R Z7797 u44 44),Z504⟩,⟨Z1329,(R Z5309 u127 127),Z1329,Z1329⟩,⟨Z2179,Z6122,Z2179,Z2179⟩,⟨Z2882,(R Z6873 u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4616 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6353,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3273,Z7240,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R (R Z7459 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u20 Z1011 20),Z5059,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1786 u39 39),Z5718,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z6584,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3823,Z7643,(R Z347 u72 72)⟩,⟨Z1199,(R (R (R Z5192 u62 62) u126 126) u127 127),Z1199,Z1199⟩,⟨(R u103 Z2021 103),Z5988,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2784 u126 126),Z6794,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z525,Z4325,Z525,Z525⟩,⟨Z1369,(R Z5442 u127 127),Z1369,Z1369⟩,⟨Z2218,Z6184,Z2218,Z2218⟩,⟨Z2942,(R (R Z6941 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4716 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6410,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,Z7321,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3668,(R (R (R Z7478 u16 16) u80 80) u128 128),Z141⟩,⟨Z1108,Z5104,Z1108,Z1108⟩,⟨Z1831,(R Z5754 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z6644 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,Z7689,(R u1 Z408 1)⟩,⟨Z1216,(R Z5234 u127 127),Z1216,Z1216⟩,⟨(R u8 Z2048 8),Z6032,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2829 103),Z6821,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z565,Z4442,Z565,Z565⟩,⟨(R u20 Z1418 20),(R Z5464 u100 100),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2241,(R Z6268 u44 44),Z2241,Z2241⟩,⟨Z3012,Z7060,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4953,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5608 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2449,(R Z6448 u128 128),Z2449,Z2449⟩,⟨Z3451,(R (R Z7401 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R (R (R Z7427 u16 16) u44 44) u80 80),(R u65 Z26 65)⟩,⟨Z962,(R Z4991 u91 91),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5656 u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z6494,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3741,(R Z7524 u44 44),(R u8 Z263 8)⟩,⟨Z1145,(R Z5133 u91 91),Z1145,Z1145⟩,⟨Z1950,(R Z5813 u127 127),Z1950,Z1950⟩,⟨(R Z2649 u60 60),(R Z6724 u44 44),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z489,Z4123,Z7743,Z489⟩,⟨(R u93 Z1286 93),Z5278,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),Z6080,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2859,Z6850,Z2859,Z2859⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4582 u62 62) u100 100) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1476 29),(R Z5511 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3102 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z61,Z3575,(R (R Z7445 u16 16) u80 80),Z61⟩,⟨(R u20 Z999 20),Z5023,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1737,(R (R (R Z5696 u62 62) u91 91) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3794,(R Z7612 u44 44),(R u8 Z302 8)⟩,⟨Z1177,(R (R Z5163 u62 62) u126 126),Z1177,Z1177⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R Z2758 u62 62),(R (R Z6782 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z508,(R Z4206 u91 91),Z7803,Z508⟩,⟨Z1344,Z5422,Z1344,Z1344⟩,⟨Z2184,Z6136,Z2184,Z2184⟩,⟨Z2889,(R (R Z6886 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4668 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6362,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(R (R Z7293 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R (R Z7463 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z5066,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5733,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),(R Z6600 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3830,Z7652,(R u8 Z359 8)⟩,⟨Z1203,Z5213,Z1203,Z1203⟩,⟨(R u103 Z2026 103),Z5996,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2789,Z6801,Z2789,Z2789⟩⟩,⟨⟨Z542,Z4336,Z542,Z542⟩,⟨Z1376,(R Z5447 u91 91),Z1376,Z1376⟩,⟨Z2223,Z6200,Z2223,Z2223⟩,⟨(R (R Z2969 u60 60) u62 62),Z6948,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4732 u62 62) u126 126) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1552 u126 126),(R (R (R Z5586 u62 62) u126 126) u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2385 45),Z6420,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3394,(R Z7355 u44 44),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3675,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u20 Z161 20)⟩,⟨Z1117,Z5109,Z1117,Z1117⟩,⟨(R Z1843 u44 44),(R Z5770 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2591 49),Z6656,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,Z7697,(R u65 Z441 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R Z5246 u127 127),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u103 Z2059 103),Z6046,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2841,Z6829,Z2841,Z2841⟩⟩,⟨⟨Z579,(R (R (R Z4505 u62 62) u91 91) u126 126),Z579,Z579⟩,⟨Z1425,Z5474,Z1425,Z1425⟩,⟨(R u124 Z2274 124),(R (R Z6296 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3023 u60 60),(R (R Z7071 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z901,Z4961,Z901,Z901⟩,⟨Z1606,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1606,Z1606⟩,⟨(R Z2459 u16 16),Z6456,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3456,(R (R Z7405 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3531,(R (R Z7432 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z985 u84 84),(R (R (R Z5000 u62 62) u91 91) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5662 u91 91) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6508 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z283,Z3760,Z7552,Z283⟩,⟨Z1154,Z5141,Z1154,Z1154⟩,⟨Z1961,(R (R Z5845 u62 62) u126 126),Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6756,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z496,(R Z4142 u91 91),(R Z7751 u44 44),Z496⟩,⟨Z1307,(R Z5284 u127 127),Z1307,Z1307⟩,⟨(R Z2162 u44 44),Z6090,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2867,Z6858,Z2867,Z2867⟩⟩,⟨⟨(R Z616 u80 80),Z4595,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5521 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7194 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R (R Z7449 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),(R Z5041 u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1758,(R (R (R Z5703 u62 62) u91 91) u126 126),Z1758,Z1758⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3811,(R Z7622 u128 128),(R u8 Z308 8)⟩,⟨Z1182,Z5174,Z1182,Z1182⟩,⟨(R u103 Z2007 103),Z5974,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2770,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z512,Z4219,Z512,Z512⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨Z2188,Z6148,Z2188,Z2188⟩,⟨(R u49 Z2895 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z716,(R (R Z4687 u62 62) u126 126),Z716,Z716⟩,⟨(R u29 Z1501 29),Z5567,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6378,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3321,(R (R Z7298 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R Z5090 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u100 100),(R (R Z5741 u62 62) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2557 113),Z6612,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3847,(R Z7666 u128 128),(R u8 Z366 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5220 u62 62) u126 126),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2030,(R Z6004 u44 44),Z2030,Z2030⟩,⟨Z2805,Z6810,Z2805,Z2805⟩⟩,⟨⟨Z551,(R (R Z4363 u62 62) u126 126),Z551,Z551⟩,⟨Z1383,(R (R Z5453 u91 91) u127 127),Z1383,Z1383⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨(R u124 Z2976 124),Z6984,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z776,Z4916,Z776,Z776⟩,⟨(R u29 Z1556 29),(R (R (R Z5596 u62 62) u91 91) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z6430,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3403,(R Z7363 u44 44),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3708,Z7489,(R (R Z191 u84 84) u100 100)⟩,⟨Z1122,(R Z5114 u127 127),Z1122,Z1122⟩,⟨(R u109 Z1905 109),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z6672 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3890,Z7706,Z459⟩,⟨Z1236,(R (R (R Z5256 u62 62) u91 91) u126 126),Z1236,Z1236⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨Z2845,Z6833,Z2845,Z2845⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4525,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1452 124),(R Z5480 u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2281,(R (R Z6304 u16 16) u80 80),Z2281,Z2281⟩,⟨(R u124 Z3080 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z926,Z4968,Z926,Z926⟩,⟨(R Z1629 u16 16),(R (R Z5623 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2472,(R Z6468 u44 44),Z2472,Z2472⟩,⟨Z3463,(R (R Z7411 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R (R (R Z7416 u16 16) u44 44) u80 80),(R u65 Z19 65)⟩,⟨(R Z932 u84 84),(R Z4978 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1643,(R (R Z5641 u62 62) u126 126),Z1643,Z1643⟩,⟨(R (R Z2486 u80 80) u128 128),Z6478,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R Z7500 u128 128),(R u65 Z232 65)⟩,⟨Z1134,Z5122,Z1134,Z1134⟩,⟨Z1936,(R (R Z5800 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u113 Z2616 113),(R Z6700 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,(R Z4083 u100 100),(R Z7715 u44 44),Z475⟩,⟨(R (R Z1252 u72 72) u84 84),Z5264,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),Z6068,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,Z6840,Z2852,Z2852⟩⟩,⟨⟨Z599,(R (R Z4546 u62 62) u126 126),Z599,Z599⟩,⟨(R u29 Z1469 29),(R Z5498 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3092 124),(R Z7121 u44 44),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z992 20),(R Z5011 u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1723,(R (R (R Z5671 u91 91) u100 100) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6526,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3765,(R Z7577 u128 128),(R Z294 u72 72)⟩,⟨Z1167,(R Z5148 u100 100),Z1167,Z1167⟩,⟨Z1967,(R (R (R Z5862 u62 62) u126 126) u127 127),Z1967,Z1967⟩,⟨Z2731,Z6771,Z2731,Z2731⟩⟩,⟨⟨Z501,Z4155,Z7771,Z501⟩,⟨Z1323,(R (R Z5305 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2175,Z6114,Z2175,Z2175⟩,⟨Z2876,(R Z6867 u44 44),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4613 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5533,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3235,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R (R Z7455 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z1008 20),(R Z5053 u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1763,(R Z5713 u100 100),Z1763,Z1763⟩,⟨(R u49 Z2530 49),(R Z6574 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3818,Z7637,(R u103 Z344 103)⟩,⟨Z1196,(R (R Z5185 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u103 Z2013 103),Z5982,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2781 u126 126),(R (R Z6791 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z520,Z4314,Z520,Z520⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R (R Z6174 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2933 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z722,(R (R Z4704 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1508 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3330,(R (R Z7304 u16 16) u80 80),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R (R Z7474 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1091,Z5097,Z1091,Z1091⟩,⟨Z1825,(R (R Z5748 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6632 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3861,(R Z7677 u128 128),(R (R u8 Z377 8) u16 16)⟩,⟨(R u20 Z1212 20),Z5230,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u8 Z2045 8),Z6020,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2819 103),Z6818,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4415 u62 62) u126 126),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1414,Z5460,Z1414,Z1414⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨(R Z2997 u126 126),(R Z7009 u44 44),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6442,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,(R (R Z7398 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z23 65)⟩,⟨(R u20 Z941 20),Z4986,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5652 u62 62) u126 126) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2495 49),Z6488,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3737,(R Z7511 u128 128),(R u8 Z259 8)⟩,⟨Z1142,(R (R Z5128 u91 91) u100 100),Z1142,Z1142⟩,⟨Z1946,(R (R Z5809 u62 62) u126 126),Z1946,Z1946⟩,⟨(R u20 Z2638 20),Z6717,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z483,(R (R Z4115 u62 62) u126 126),Z7735,Z483⟩,⟨(R u29 Z1260 29),(R Z5273 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,(R Z6074 u44 44),Z2133,Z2133⟩,⟨Z2856,(R Z6847 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z606,(R Z4556 u100 100),Z606,Z606⟩,⟨(R u29 Z1473 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7173 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R (R Z7442 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u20 Z996 20),(R Z5017 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1731,(R (R Z5679 u91 91) u127 127),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6540,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3773,(R Z7587 u128 128),Z298⟩,⟨Z1172,Z5158,Z1172,Z1172⟩,⟨Z1972,Z5954,Z1972,Z1972⟩,⟨(R Z2755 u62 62),(R (R Z6779 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z505,(R (R Z4184 u62 62) u126 126),(R Z7798 u44 44),Z505⟩,⟨Z1335,(R (R (R Z5312 u62 62) u126 126) u127 127),Z1335,Z1335⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨Z2885,Z6874,Z2885,Z2885⟩⟩,⟨⟨Z671,(R Z4620 u127 127),Z671,Z671⟩,⟨(R u93 Z1494 93),(R Z5541 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6354,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3274,(R Z7241 u44 44),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z101 1)⟩,⟨(R u20 Z1014 20),(R Z5061 u91 91),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1787 u39 39),Z5721,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3824,Z7644,(R u8 Z354 8)⟩,⟨Z1200,Z5208,Z1200,Z1200⟩,⟨(R u103 Z2022 103),Z5990,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2785 u126 126),Z6795,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z531,Z4326,Z531,Z531⟩,⟨Z1370,(R Z5443 u91 91),Z1370,Z1370⟩,⟨Z2219,Z6188,Z2219,Z2219⟩,⟨Z2946,(R (R Z6942 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),(R Z4720 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5580 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6412,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,(R Z7336 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3670,(R (R Z7481 u16 16) u80 80),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1111,(R Z5105 u100 100),Z1111,Z1111⟩,⟨Z1834,(R Z5757 u100 100),Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R Z6648 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z429,Z3880,(R Z7690 u44 44),Z429⟩,⟨(R u8 Z1217 8),Z5238,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2049 8),Z6034,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2832 103),(R Z6822 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z567,(R (R Z4462 u62 62) u126 126),Z567,Z567⟩,⟨Z1419,(R Z5466 u100 100),Z1419,Z1419⟩,⟨Z2269,Z6280,Z2269,Z2269⟩,⟨Z3016,(R (R Z7068 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z883,Z4955,Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5610 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u44 44),Z6450,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3452,(R (R Z7402 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R (R Z7428 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z981,(R Z4993 u91 91),Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5658 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z6496,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z267,Z3756,(R Z7546 u44 44),Z267⟩,⟨Z1146,(R (R (R Z5136 u62 62) u91 91) u126 126),Z1146,Z1146⟩,⟨Z1951,(R (R (R Z5816 u62 62) u126 126) u127 127),Z1951,Z1951⟩,⟨(R u124 Z2659 124),(R (R Z6733 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z491,Z4130,(R Z7748 u44 44),Z491⟩,⟨(R u93 Z1287 93),Z5279,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),Z6082,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2860,(R Z6855 u128 128),Z2860,Z2860⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4583 u62 62) u100 100) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7191 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z1000 20),(R (R Z5027 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1755,(R Z5698 u91 91),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3795,(R Z7613 u44 44),(R u8 Z303 8)⟩,⟨Z1179,(R Z5164 u127 127),Z1179,Z1179⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨(R Z2760 u62 62),(R (R Z6783 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z509,(R Z4207 u91 91),(R Z7818 u44 44),Z509⟩,⟨Z1345,Z5424,Z1345,Z1345⟩,⟨Z2185,(R Z6142 u44 44),Z2185,Z2185⟩,⟨(R Z2890 u128 128),(R Z6894 u44 44),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4680,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5550 u100 100) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6366,Z2329,Z2329⟩,⟨Z3318,(R (R Z7295 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R (R Z7466 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u29 Z1051 29),(R (R Z5071 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1808 103),Z5734,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),Z6606,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3842,(R Z7653 u44 44),(R u8 Z360 8)⟩,⟨(R u8 Z1204 8),Z5215,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2027 103),Z5998,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2792,(R Z6805 u128 128),Z2792,Z2792⟩⟩,⟨⟨Z543,Z4354,Z543,Z543⟩,⟨Z1380,(R Z5448 u91 91),Z1380,Z1380⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨(R Z2970 u60 60),Z6960,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4907,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R Z5587 u91 91),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R Z6424 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3395,Z7356,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3679,(R (R Z7486 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1118,Z5110,Z1118,Z1118⟩,⟨Z1871,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R Z7698 u44 44),(R u65 Z446 65)⟩,⟨(R u8 Z1221 8),(R Z5247 u91 91),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u103 Z2064 103),Z6050,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2842,Z6830,Z2842,Z2842⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4506 u62 62) u91 91) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u20 Z1427 20),Z5476,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2275,(R (R Z6298 u16 16) u80 80),Z2275,Z2275⟩,⟨(R u124 Z3028 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z902,Z4962,Z902,Z902⟩,⟨Z1619,(R (R Z5616 u100 100) u127 127),Z1619,Z1619⟩,⟨(R (R Z2460 u16 16) u44 44),Z6460,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3458,(R (R Z7408 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3533,(R (R (R Z7433 u16 16) u80 80) u128 128),(R u65 Z31 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z5001 u91 91) u127 127),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5663 u91 91) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6510,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3761,(R Z7556 u128 128),Z290⟩,⟨Z1155,Z5143,Z1155,Z1155⟩,⟨Z1962,(R (R Z5848 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u49 Z2693 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z497,Z4146,(R Z7752 u44 44),Z497⟩,⟨Z1310,Z5294,Z1310,Z1310⟩,⟨Z2164,(R Z6100 u128 128),Z2164,Z2164⟩,⟨Z2869,(R Z6862 u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z617 u80 80),Z4599,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5527 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R (R Z7451 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),(R (R Z5045 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1759 u100 100),(R (R Z5704 u91 91) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2525 49),Z6558,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3813,Z7633,Z340⟩,⟨Z1184,(R (R Z5176 u62 62) u126 126),Z1184,Z1184⟩,⟨(R u103 Z2008 103),Z5976,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2772,(R (R Z6787 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z513,Z4220,Z513,Z513⟩,⟨Z1354,(R (R Z5429 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨(R u49 Z2907 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4688 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),Z5568,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6382,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z5091,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R Z5742 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6616,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3848,(R Z7667 u44 44),(R u8 Z369 8)⟩,⟨(R u20 Z1208 20),(R Z5221 u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2041,Z6006,Z2041,Z2041⟩,⟨Z2809,(R Z6811 u44 44),Z2809,Z2809⟩⟩,⟨⟨Z556,(R (R Z4364 u62 62) u126 126),Z556,Z556⟩,⟨Z1384,(R Z5454 u100 100),Z1384,Z1384⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,⟨(R u124 Z2986 124),(R Z6985 u44 44),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4919 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5597 u91 91) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6432,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,Z7364,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3710,Z7490,(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1125,Z5116,Z1125,Z1125⟩,⟨(R u109 Z1906 109),(R (R (R Z5784 u62 62) u100 100) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6676,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z463,Z3958,Z7707,Z463⟩,⟨Z1242,(R (R Z5257 u91 91) u127 127),Z1242,Z1242⟩,⟨(R u45 Z2084 45),Z6058,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z6834,Z2846,Z2846⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4526,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u124 Z1455 124),Z5490,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2284 124),(R (R Z6306 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3082 124),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z927,(R Z4969 u100 100),Z927,Z927⟩,⟨(R Z1630 u16 16),(R Z5624 u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2482 u128 128),Z6470,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3464,(R (R Z7412 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R (R Z7417 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z933 u84 84),(R Z4979 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1653 u80 80),(R (R Z5645 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6480,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z244,Z3722,Z7501,Z244⟩,⟨Z1136,(R (R Z5125 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1937,(R Z5801 u127 127),Z1937,Z1937⟩,⟨(R u113 Z2617 113),(R Z6708 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z476,Z4087,(R (R Z7717 u44 44) u128 128),Z476⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5266 u62 62) u126 126),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2116 109),Z6070,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2853,(R Z6841 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z600,(R (R Z4547 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1470 29),Z5499,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),(R Z7127 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R (R Z7438 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u20 Z993 20),(R Z5012 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1726,(R Z5674 u91 91),Z1726,Z1726⟩,⟨(R u113 Z2513 113),(R Z6532 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3767,Z7580,(R Z295 u72 72)⟩,⟨Z1169,(R Z5150 u100 100),Z1169,Z1169⟩,⟨Z1968,(R (R Z5864 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2734,(R Z6772 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z502,Z4167,(R Z7776 u44 44),Z502⟩,⟨Z1327,(R Z5306 u127 127),Z1327,Z1327⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨Z2878,(R (R Z6868 u44 44) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4614 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6349,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z7215,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R (R Z7456 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z1009 20),(R (R (R Z5056 u62 62) u126 126) u127 127),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1765,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z6576 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3820,Z7639,(R u103 Z345 103)⟩,⟨Z1197,(R Z5186 u127 127),Z1197,Z1197⟩,⟨(R u103 Z2015 103),Z5984,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2782 u126 126),(R (R (R Z6792 u16 16) u80 80) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z522,Z4316,Z522,Z522⟩,⟨Z1359,Z5439,Z1359,Z1359⟩,⟨(R Z2212 u44 44),Z6178,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,(R (R Z4714 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1527 93),(R Z5576 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6407,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,(R (R Z7305 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R (R Z7475 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5100 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1828,(R Z5749 u127 127),Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z6636 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3866,(R Z7687 u128 128),(R (R u8 Z378 8) u16 16)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5231,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u8 Z2046 8),Z6024,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2820,Z6819,Z2820,Z2820⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4416 u62 62) u126 126),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u20 Z1415 20),(R (R Z5462 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2239,Z6262,Z2239,Z2239⟩,⟨Z2999,Z7011,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4936 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6444,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3436,(R (R Z7399 u16 16) u80 80),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R (R Z7423 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u20 Z942 20),(R (R Z4989 u62 62) u126 126),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5653 u91 91) u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2496 49),(R Z6490 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3738,(R Z7515 u44 44),(R u8 Z261 8)⟩,⟨Z1143,(R Z5129 u91 91),Z1143,Z1143⟩,⟨Z1947,(R Z5810 u127 127),Z1947,Z1947⟩,⟨(R u20 Z2644 20),Z6720,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z486,(R (R Z4116 u62 62) u126 126),(R Z7741 u44 44),Z486⟩,⟨(R u29 Z1261 29),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,(R Z6076 u44 44),Z2136,Z2136⟩,⟨Z2857,Z6848,Z2857,Z2857⟩⟩,⟨⟨Z607,(R Z4563 u100 100),Z607,Z607⟩,⟨(R u29 Z1474 29),(R Z5505 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7180,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1735,(R Z5688 u91 91),Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R Z6542 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3774,(R Z7605 u44 44),(R Z299 u72 72)⟩,⟨Z1173,Z5160,Z1173,Z1173⟩,⟨Z1973,Z5956,Z1973,Z1973⟩,⟨(R Z2756 u62 62),(R (R Z6780 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z506,Z4194,(R Z7799 u44 44),Z506⟩,⟨Z1336,(R Z5419 u91 91),Z1336,Z1336⟩,⟨Z2182,Z6128,Z2182,Z2182⟩,⟨(R Z2887 u128 128),(R Z6877 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4666 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5542 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6356,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3284,(R (R Z7277 u44 44) u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R (R (R Z7461 u16 16) u44 44) u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z1015 20),(R Z5063 u100 100),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1788 u39 39),(R (R Z5723 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3826,(R Z7645 u44 44),(R u8 Z356 8)⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨(R u103 Z2024 103),Z5992,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2786 u126 126),(R Z6799 u44 44),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z536,(R Z4332 u100 100),Z536,Z536⟩,⟨Z1374,(R (R Z5444 u91 91) u100 100),Z1374,Z1374⟩,⟨Z2220,Z6194,Z2220,Z2220⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z6944 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z750,(R (R (R Z4730 u62 62) u126 126) u127 127),Z750,Z750⟩,⟨(R u93 Z1532 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2381 u126 126),Z6416,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3392,Z7345,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3671,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u8 Z159 8)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨Z1837,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R (R Z6652 u44 44) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7691,(R u65 Z434 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5242,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u8 Z2050 8),(R (R Z6042 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2835 u127 127),Z6823,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z568,(R (R Z4463 u62 62) u126 126),Z568,Z568⟩,⟨(R u20 Z1421 20),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 Z2271 124),(R Z6292 u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3017,(R (R Z7069 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨(R u20 Z894 20),Z4957,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1593 93),(R Z5611 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6452,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3454,(R (R Z7403 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R (R Z7429 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4997 u91 91),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5659 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6500,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3758,(R Z7547 u44 44),Z281⟩,⟨Z1147,(R (R Z5137 u91 91) u127 127),Z1147,Z1147⟩,⟨Z1954,(R (R Z5841 u62 62) u126 126),Z1954,Z1954⟩,⟨(R u124 Z2665 124),(R Z6741 u44 44),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z492,Z4134,(R Z7749 u44 44),Z492⟩,⟨(R u93 Z1299 93),Z5280,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u44 44),Z6084,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2864,(R Z6856 u44 44),Z2864,Z2864⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4584 u62 62) u100 100) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7192 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R (R Z7447 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u20 Z1001 20),(R Z5028 u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1756,(R (R (R Z5700 u62 62) u91 91) u126 126),Z1756,Z1756⟩,⟨Z2522,Z6550,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z305 8),Z3799,(R (R Z7617 u44 44) u128 128),(R u8 Z305 8)⟩,⟨Z1180,Z5172,Z1180,Z1180⟩,⟨(R u103 Z2004 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2763,(R (R Z6784 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z510,Z4210,(R (R Z7831 u44 44) u128 128),Z510⟩,⟨Z1347,Z5425,Z1347,Z1347⟩,⟨Z2186,(R Z6144 u44 44),Z2186,Z2186⟩,⟨(R Z2891 u128 128),(R (R Z6902 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z714,(R (R Z4685 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1499 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6368,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R (R Z7296 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z116 65)⟩,⟨(R u29 Z1057 29),(R Z5072 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),(R (R Z5736 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z6608,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3843,Z7654,(R u8 Z363 8)⟩,⟨Z1205,Z5217,Z1205,Z1205⟩,⟨(R u103 Z2028 103),Z6000,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2796,Z6806,Z2796,Z2796⟩⟩,⟨⟨Z545,Z4356,Z545,Z545⟩,⟨Z1381,(R Z5449 u91 91),Z1381,Z1381⟩,⟨Z2225,Z6204,Z2225,Z2225⟩,⟨(R (R Z2972 u60 60) u62 62),Z6971,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z773 u80 80),Z4910,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5589 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6426,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3397,Z7357,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3699,(R (R (R Z7487 u16 16) u80 80) u128 128),(R (R Z189 u72 72) u100 100)⟩,⟨Z1119,Z5111,Z1119,Z1119⟩,⟨(R Z1894 u39 39),(R (R Z5773 u100 100) u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,Z7699,(R u65 Z447 65)⟩,⟨Z1229,(R Z5249 u91 91),Z1229,Z1229⟩,⟨Z2070,Z6052,Z2070,Z2070⟩,⟨Z2843,Z6831,Z2843,Z2843⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z4507 u62 62) u91 91) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u20 Z1430 20),Z5477,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2278 124),(R (R Z6300 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3033 124),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z903,(R (R Z4964 u62 62) u126 126),Z903,Z903⟩,⟨(R Z1627 u16 16),Z5618,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6464,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3460,(R (R Z7409 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3534,(R (R Z7434 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z988 u91 91),Z5003,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5665 u91 91) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6512,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3762,Z7567,Z291⟩,⟨Z1158,Z5144,Z1158,Z1158⟩,⟨Z1963,(R (R (R Z5852 u62 62) u126 126) u127 127),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6768,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z498,(R Z4151 u100 100),(R (R Z7753 u44 44) u128 128),Z498⟩,⟨Z1315,(R (R Z5296 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2166,Z6108,Z2166,Z2166⟩,⟨Z2870,(R Z6863 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4601,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R (R (R Z5530 u62 62) u91 91) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3216,(R (R Z7196 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),(R Z5046 u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1760 u100 100),(R (R (R (R Z5707 u62 62) u91 91) u126 126) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2526 49),Z6560,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3814,Z7634,(R u103 Z341 103)⟩,⟨Z1193,(R Z5177 u127 127),Z1193,Z1193⟩,⟨(R u103 Z2009 103),Z5977,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,(R (R Z6788 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z515,(R (R Z4246 u62 62) u126 126),Z515,Z515⟩,⟨Z1355,(R Z5430 u127 127),Z1355,Z1355⟩,⟨Z2205,Z6154,Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4701 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6401,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,(R (R Z7301 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z5092 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5743,Z1821,Z1821⟩,⟨Z2574,Z6620,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z372 8),Z3849,(R Z7668 u44 44),(R u8 Z372 8)⟩,⟨(R u8 Z1209 8),Z5224,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2042,Z6008,Z2042,Z2042⟩,⟨(R Z2810 u39 39),Z6812,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z559 u91 91),Z4378,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1385,Z5455,Z1385,Z1385⟩,⟨Z2235,(R Z6232 u128 128),Z2235,Z2235⟩,⟨(R u124 Z2987 124),Z6987,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4920 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5598 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6434,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3420,(R Z7370 u44 44),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3716,(R Z7494 u44 44),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1127,(R Z5117 u100 100),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5785 u100 100) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z465,Z4051,(R Z7711 u128 128),Z465⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5258 u100 100),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u45 Z2089 45),Z6060,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2847,Z6835,Z2847,Z2847⟩⟩,⟨⟨Z593,Z4530,Z593,Z593⟩,⟨(R u124 Z1458 124),(R (R Z5492 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2287 124),(R (R Z6308 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3086 124),Z7107,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z928,Z4974,Z928,Z928⟩,⟨(R Z1631 u16 16),Z5632,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2483 u80 80),Z6472,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3465,(R (R Z7413 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38757 ok38757)
