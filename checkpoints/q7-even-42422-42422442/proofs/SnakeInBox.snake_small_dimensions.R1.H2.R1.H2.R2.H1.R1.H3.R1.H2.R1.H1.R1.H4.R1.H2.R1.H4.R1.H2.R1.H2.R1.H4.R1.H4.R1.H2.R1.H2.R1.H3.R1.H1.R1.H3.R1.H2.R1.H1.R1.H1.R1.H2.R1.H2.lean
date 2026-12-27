import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31108 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 9003056057440805912656) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 1117010368419266646) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 8264961095818015064110) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 130851011411976) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (node (lf 11437512784544503578646) (lf 12080021532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 9150503893848021368884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129856913489) (lf 118756651761676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465157) (lf 1134999476013858856) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592311) (lf 9297933724652820332584) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 7896125303430559924288) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 8560181044298291658772) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526037914533249156) (lf 963870381587324982) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 136355548954736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3358987) (lf 7969885243834116915238) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1089541) (lf 3457359) (lf 135255500439656) (lf 1089541)) (node (lf 11142328842320922066958) (lf 1144046257687216240) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747527) (lf 9371846805035894243374) (lf 7449747527) (lf 7449747527)) (node (lf 139104396091627) (lf 108860778528776) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946263563) (lf 107213658325020) (lf 1946263563) (lf 1946263563)) (node (lf 12953510069) (lf 918839882200645660) (lf 12953510069) (lf 12953510069)) (node (lf 9076798002144061571222) (lf 9298167918430513791028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 118756651761676) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 963864889196724268) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 7527091329569755938856) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 9298167925027583557696) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440295513) (lf 108861718052886) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 127005338443943) (lf 963877535526600768) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 105564659515436) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 9150666047623862812768) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 129755660517446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 3557187603) (lf 963862685005709340) (lf 3557187603) (lf 3557187603)) (node (lf 794705) (lf 9371909855430677545006) (lf 794705) (lf 794705)) (node (lf 9298240007368016167116) (lf 129751499767816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3154239499) (lf 1597468) (lf 3154239499) (lf 3154239499)) (node (lf 499763) (lf 1080976068271767580) (lf 499763) (lf 499763)) (node (lf 136904298930391) (lf 7896125297933001785398) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724918087124272316468) (lf 108861181181966) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1237135) (lf 1080959579020197934) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 8265060171711282511912) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 9371954905720602493000) (lf 1876131) (lf 1876131)) (node (lf 1711436585663037500) (lf 9076843001849941131286) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1333122667058069512) (lf 13690830915) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912455598217) (lf 117659287601196) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 78074452492296) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 7674737355146901635140) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764670996) (lf 1135001672419213340) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 131956429430984) (lf 7379562419573154644020) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523735087) (lf 9076464693983683182604) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 139651063988252) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 1117015860944044060) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 9371909859828724056118) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 114359142055956) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466531) (lf 1008905279020367907) (lf 1466531) (lf 1466531)) (node (lf 6912925767) (lf 9150593959243499175976) (lf 6912925767) (lf 6912925767)) (node (lf 7852630117) (lf 9298167931624653324364) (lf 7852630117) (lf 7852630117)) (node (lf 140204243271870) (lf 114360215797796) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11611234443) (lf 16107044931) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 9372026947921477763116) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 8707538817509052563464) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 130855843250256) (lf 1335429)) (node (lf 130304812884109) (lf 1144031964036055126) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 7527136368864564609070) (lf 121510062301325) (lf 121510062301325)) (node (lf 59930564993069) (lf 7674728314962298044424) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282388647) (lf 1116991671687872540) (lf 12282388647) (lf 12282388647)) (node (lf 122610110881991) (lf 123157382692916) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792662138960) (lf 7305793435686459179020) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12080816274) (lf 810742501865848876) (lf 12080816274) (lf 12080816274)) (node (lf 8523341879) (lf 7895990182247599030312) (lf 8523341879) (lf 8523341879)) (node (lf 778327) (lf 9371864829330008408128) (lf 778327) (lf 778327)) (node (lf 140204310323383) (lf 8560262109091584475156) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 25841275035655) (lf 1116992771199623222) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535120453641) (lf 8855247897879028072492) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 139654620758136) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8560262118987189125158) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 1144050655733727352) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407054918) (lf 9150503890549486485550) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127639725) (lf 9076734907762302648328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020136461) (lf 107214061027356) (lf 3020136461) (lf 3020136461)) (node (lf 16711688375) (lf 1080969471201902620) (lf 16711688375) (lf 16711688375)) (node (lf 1777753) (lf 9298276004821570879540) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 129751768203276) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675913) (lf 1080958479508570156) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028284) (lf 9371765736944066543656) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321433) (lf 9372062987713613070400) (lf 15101321433) (lf 15101321433)) (node (lf 1693419988264484952) (lf 135249997512726) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 127005875364007) (lf 1144021520621748288) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 9371810775139363586092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 9372081019704308629600) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 127557308317776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 1134999473395925020) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 9371954891426951331886) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 5460875833932270125068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 123158389325852) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 14362001436) (lf 417835) (lf 417835)) (node (lf 136354006221000) (lf 9298077847537477845046) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028069) (lf 82473304375316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1826959) (lf 1144009973803499566) (lf 1826959) (lf 1826959)) (node (lf 97926681079912863791333380) (lf 117659019165736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 117661435084876) (lf 1892515) (lf 1892515)) (node (lf 139104597410012) (lf 7305658340891777351716) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 128104447402121) (lf 1080976073842098252) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 138550008840236) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803303) (lf 7231790284410349322248) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 108864805060676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 12685058213) (lf 864786790262095900) (lf 12685058213) (lf 12685058213)) (node (lf 14430134419) (lf 9298023803242437673012) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 7674521151578461880332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 878301994170105896) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 1135039055815114780) (lf 8389107765) (lf 8389107765)) (node (lf 122060556353738) (lf 9371954895824997842998) (lf 122060556353738) (lf 122060556353738)) (node (lf 69826975162455) (lf 130851816718356) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274378863047984037892) (lf 1135014320561684532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 9372080988917983051816) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 9298276018015710412876) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371))) (node (node (lf 8633859947400709554314) (lf 16644595832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 6715425586424339398702) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 90169080578056) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 8560262136579375169606) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 9076843038133824847960) (lf 1335431)) (node (lf 1062952877763674252) (lf 1117015860944044067) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 8855301942174068244526) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 8781532959386884407304) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 12819292311) (lf 918834384642424860) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415255) (lf 139650057355316) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 107761535320076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691175955) (lf 918828892922937388) (lf 3691175955) (lf 3691175955)) (node (lf 1581247) (lf 7379508369780556333096) (lf 1581247) (lf 1581247)) (node (lf 17114603743) (lf 136352327729216) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363702) (lf 127553281785876) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 56628540203047) (lf 1144014371850010678) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 7084369473998944649260) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 9298167937122211463254) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 1144052856904466556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322920488879407022094) (lf 131953073193006) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 132507057823917) (lf 8781623031379431981064) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017453136196747268) (lf 105564055535644) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711590057) (lf 918844280247222300) (lf 16711590057) (lf 16711590057)) (node (lf 5973401673) (lf 105565330604086) (lf 5973401673) (lf 5973401673)) (node (lf 16309182643) (lf 82472901722126) (lf 16309182643) (lf 16309182643))) (node (node (lf 153933104447496) (lf 1135014320024813612) (lf 153933104447496) (lf 153933104447496)) (node (lf 1581245) (lf 8855301938875533361192) (lf 1581245) (lf 1581245)) (node (lf 15101272273) (lf 9371864833728054919240) (lf 15101272273) (lf 15101272273)) (node (lf 16712130793) (lf 8560172038198548529174) (lf 16712130793) (lf 16712130793))) (node (node (lf 8486322021408760414342) (lf 963880277192015939) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 8855337969871575646252) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243913) (lf 5460866824533992112136) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 130856380121176) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3260777) (lf 1543626759) (lf 1543626759)) (node (lf 16308920467) (lf 864785690750451740) (lf 16308920467) (lf 16308920467)) (node (lf 7584096337) (lf 9372062977818008420398) (lf 7584096337) (lf 7584096337)) (node (lf 7584211047) (lf 81373255860236) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435940877) (lf 131954482479132) (lf 5435940877) (lf 5435940877)) (node (lf 1548459) (lf 16912449564) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 131953610063926) (lf 761939) (lf 761939)) (node (lf 1135043461982863588) (lf 9002749779680795328532) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1335331) (lf 918833285130903604) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 138549740404776) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 138552156323916) (lf 1990851) (lf 1990851)) (node (lf 1139544861982818492) (lf 118758262374436) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15637749897) (lf 1135019269370642508) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443769540) (lf 9150548925446248644652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 8559955857719852957704) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375413) (lf 114362363281476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3342711) (lf 1122313) (lf 1122313)) (node (lf 16443154597) (lf 1008901980485435420) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254343) (lf 7896107282434980642868) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788374758) (lf 90169349013516) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 945853788350218387) (lf 13087604776) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559221) (lf 1144052852273938460) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 9372062982216054931510) (lf 6510321693) (lf 6510321693)) (node (lf 136905775538391) (lf 7674728321559367811092) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95119098552453) (lf 900819985864613942) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575462789314) (lf 7895990184446622285868) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 131955757547606) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 129753513033766) (lf 3326211) (lf 3326211))) (node (node (lf 59926403915789) (lf 16913031292) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 7896017207143898185774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 9076843028238220197958) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 135254426697816) (lf 1597579)) (node (lf 61026049810471) (lf 1117024657037197379) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 7896107279136445759534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930162339885) (lf 7969885227341442498568) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624270987) (lf 1597475) (lf 13624270987) (lf 13624270987)) (node (lf 16577388695) (lf 1116992771199516700) (lf 16577388695) (lf 16577388695)) (node (lf 135804653068487) (lf 9298122882434240004148) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919587536) (lf 108861046964236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159251) (lf 11544059948) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 8264952085320225423400) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 9150548936441364922432) (lf 2089183) (lf 2089183)) (node (lf 9372058511608756486326) (lf 7305649325995941199894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120682653817520134) (lf 12885426211) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 8264961094718503436332) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 9372026971011221946454) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1605700) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664227982) (lf 864783491727163420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 8265105211006091182126) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590605) (lf 8781695088973470040072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159649513604) (lf 112155286855708) (lf 112159649513604) (lf 112159649513604)) (node (lf 136351657132200) (lf 1144024264971190300) (lf 136351657132200) (lf 136351657132200)) (node (lf 8120967257) (lf 109963377180726) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415221) (lf 127552879132686) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1279055281468375052) (lf 918829986596020270) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 614467) (lf 8265042157312772997160) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 138551887888456) (lf 1892581) (lf 1892581)) (node (lf 16712114393) (lf 8560226081394077073430) (lf 16712114393) (lf 16712114393))) (node (node (lf 57727112241189) (lf 1135017065582231619) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 8855355984270085161004) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 7969624018563054534664) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 1933420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 963864884028997660) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 7896026217641687826484) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735147) (lf 7969660049559096819724) (lf 8523735147) (lf 8523735147))) (node (node (lf 1225023080049508360) (lf 138546787147804) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 104466222563498) (lf 1117010363385823260) (lf 104466222563498) (lf 104466222563498)) (node (lf 680011) (lf 8265105215404137693238) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 8560036929110215540756) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 9150548923247225389096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 9150548943038434689100) (lf 7315726437) (lf 7315726437)) (node (lf 1720444884563509310) (lf 8560172045895129923620) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3154468875) (lf 14362894422) (lf 3154468875) (lf 3154468875)) (node (lf 8560262142083443769480) (lf 9150593961442522431532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 7231799291609604079624) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 9076843027138708570180) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598025) (lf 3187075) (lf 598025) (lf 598025)) (node (lf 30239992635415) (lf 1144009971319816220) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 112162266251316) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144045712696983726) (lf 8560036924712169029644) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004465171) (lf 1008898686447255592) (lf 29139004465171) (lf 29139004465171)) (node (lf 16980091061) (lf 94569274638376) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 8855337980866691924032) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672183) (lf 9076680871163843870740) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125905692565637) (lf 12214362166) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 9297942734051098345516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 131956428636256) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 7969876236634862157862) (lf 3482023) (lf 3482023))) (node (node (lf 11068532865973856059404) (lf 17047249022) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323595) (lf 7379517380278345973806) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 114358336749576) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 135253218738246) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1106053) (lf 3260741) (lf 9076843033735778336848) (lf 1106053)) (node (lf 103915460010125) (lf 1135024764781297750) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 9297978763947629002798) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712109) (lf 135249057988616) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 92368171745412) (lf 3441021) (lf 92368171745412) (lf 92368171745412)) (node (lf 11437512780695877238806) (lf 963869282075574300) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215052822) (lf 9298077846437966217268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 134149814779916) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182836931262867980292) (lf 1144006675268616232) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362592303) (lf 9371720700947792756776) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 8855355995265201438784) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 7969930269934786052116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 963877534855512118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 98967589650476) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 138554572243056) (lf 1892455) (lf 1892455)) (node (lf 3522827) (lf 108862791794726) (lf 3522827) (lf 3522827)))) (node (node (node (lf 872488965) (lf 3539279) (lf 130857722298476) (lf 872488965)) (node (lf 11142328850567594852366) (lf 1144046259834699888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436399631) (lf 112161863598126) (lf 5436399631) (lf 5436399631)) (node (lf 132507057873101) (lf 7969930263337716285448) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167489035) (lf 94568939094044) (lf 5167489035) (lf 5167489035)) (node (lf 12282405033) (lf 12885426204) (lf 12282405033) (lf 12282405033)) (node (lf 9076770979996205891734) (lf 9371954894725486215220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 8707908114877520871436) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 963864884029186092) (lf 14429905047) (lf 14429905047)) (node (lf 175926223028284) (lf 100066832859176) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 9371954901322555981888) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528306077785) (lf 114359276273686) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100616656707719) (lf 1080969474624847936) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745161) (lf 7896071249239915102252) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 9298240000213807661152) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 135253218738246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 3691405331) (lf 1008898681950502940) (lf 3691405331) (lf 3691405331)) (node (lf 925777) (lf 8855446057362144362542) (lf 925777) (lf 925777)) (node (lf 9298240007368016167084) (lf 130851011411976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 122891) (lf 117653515821084) (lf 122891) (lf 122891)) (node (lf 499755) (lf 1117004865827602460) (lf 499755) (lf 499755)) (node (lf 136903762043081) (lf 8265060179407863906358) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028083) (lf 8781587005880947834894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1564823) (lf 1080971124630487086) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 9150503887250951602216) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 9298239987019668127816) (lf 1925351) (lf 1925351)) (node (lf 1711436585662906428) (lf 127553416003606) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 11342766245) (lf 13691805772) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906181) (lf 123156845821996) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 8559928836122088685576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 7969885260326791331908) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 12148170917) (lf 1144008871808172060) (lf 12148170917) (lf 12148170917)) (node (lf 7718232147) (lf 7527136372163099492404) (lf 7718232147) (lf 7718232147)) (node (lf 140203907735787) (lf 81373255860236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10109185075051545919507) (lf 774711505823563816) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 8389140541) (lf 1135030259721961500) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 8855446061760190873654) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 118757188632596) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351717) (lf 1008905279020490804) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 9298167911833444024360) (lf 5839052807) (lf 5839052807)) (node (lf 7315693637) (lf 9371954907919625748556) (lf 7315693637) (lf 7315693637)) (node (lf 140204243140798) (lf 8560262117887677497380) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15772000427) (lf 16107724912) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 9298276000423524368428) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 9076473698983914684424) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 8707800060372300988486) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 134154378182736) (lf 1597573)) (node (lf 846771849111306380) (lf 1144031961552699459) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 105564793733166) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930661) (lf 7969876220142187741192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 109962438189190) (lf 3359103) (lf 109962438189190) (lf 109962438189190)) (node (lf 12282388631) (lf 1135006070465789980) (lf 12282388631) (lf 12282388631)) (node (lf 122610110881943) (lf 131953475846196) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792527921232) (lf 7969876222341210996748) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 98966046916740) (lf 819749701120606252) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341871) (lf 8264925063722461151272) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 117660629778496) (lf 8523604055) (lf 8523604055)) (node (lf 140204310192311) (lf 118757188632596) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 56628003282983) (lf 1116999922186387510) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745223) (lf 9150395803058917769260) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 139654889193596) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 118758396592166) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 1144050653250650179) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322848423588385046542) (lf 9371864819434403758126) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 130307900154029) (lf 114358336749576) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167620109) (lf 107214463729692) (lf 5167620109) (lf 5167620109)) (node (lf 16711606441) (lf 1116998268757737500) (lf 16711606441) (lf 16711606441)) (node (lf 53332287348809) (lf 9372062981116543303732) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 135249326424076) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 1116987276527599660) (lf 5972877333) (lf 5972877333)) (node (lf 21475369022) (lf 7527136365566029725736) (lf 21475369022) (lf 21475369022)) (node (lf 15101321425) (lf 112163608428616) (lf 15101321425) (lf 15101321425)) (node (lf 1693419988130267224) (lf 1228822) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6715398561535624495238) (lf 918844280247222339) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455614661) (lf 7527172396562072010796) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 9298276037806919712880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 1704016) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 1144006672784883740) (lf 16308936883) (lf 16308936883)) (node (lf 7583965261) (lf 9298239972726016966702) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 78074720927756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222791) (lf 131948911812636) (lf 11745222791) (lf 11745222791)) (node (lf 1414164371881738282) (lf 15033171996) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1117015867454570696) (lf 9371864823832450269238) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028021) (lf 8559964871516177481748) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122058542596238) (lf 864790095440904244) (lf 122058542596238) (lf 122058542596238)) (node (lf 11953940559313576148996) (lf 123156577386536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 123158993305676) (lf 1990891) (lf 1990891)) (node (lf 139104597409980) (lf 8707610890496253411364) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11342749833) (lf 1117004865827602499) (lf 11342749833) (lf 11342749833)) (node (lf 119311039013001) (lf 139649520484396) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 7305577260705321746440) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 7969930296323065118788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 12685058197) (lf 918829986595848220) (lf 12685058197) (lf 12685058197)) (node (lf 16309182611) (lf 9371810779537410097204) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 8559964867118130970636) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 1144046255204073500) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 9298239977124063477814) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 134150351650836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 1144013272338382900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 7379481350381815316524) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 9372062994310682837068) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 16912449571) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 7379508373079091216430) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 91268592222216) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522875) (lf 118760544075846) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 127557845188696) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1117015860944044099) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 9371810776238875213870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 9076680864566774104072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 16577454263) (lf 12214255644) (lf 16577454263) (lf 16577454263)) (node (lf 135804116164807) (lf 8265105214304626065460) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507057856721) (lf 7674737324360576057356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659603) (lf 918828887084392492) (lf 5838659603) (lf 5838659603)) (node (lf 17114341567) (lf 7527082322370501181480) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 138551351017536) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968232630) (lf 134150351650836) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88858040197222780681601030) (lf 1144021519950659638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 7527091331768779194412) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 9371954913417183887446) (lf 7986798631) (lf 7986798631)) (node (lf 3408153) (lf 114362363281476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 783718697226534940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 136351119769646) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 9076770936559321677832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835723) (lf 107215269134364) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711688361) (lf 13422362652) (lf 16711688361) (lf 16711688361)) (node (lf 8120901719) (lf 8265006136212335362102) (lf 8120901719) (lf 8120901719)) (node (lf 1108019665060905138) (lf 90169483231246) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 153937533648916) (lf 1144008874291871788) (lf 153937533648916) (lf 153937533648916)) (node (lf 1597507) (lf 9298023796645367906344) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 123158724870216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16712130777) (lf 9076680872263355498518) (lf 16712130777) (lf 16712130777))) (node (node (lf 8486322024707295297670) (lf 1080973869248479299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013063) (lf 112161729380396) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129454243881) (lf 5534653800828964536328) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211559) (lf 135254426697816) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 900814488306286620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 9372080992216517935150) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523751535) (lf 7231790286609372577804) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435940873) (lf 136350381572124) (lf 5435940873) (lf 5435940873)) (node (lf 1564851) (lf 17046683676) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 136351656640566) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 90169885884436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 918841538447507508) (lf 303139) (lf 303139)) (node (lf 1026932878649893058) (lf 139649252048936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990819) (lf 139651667968076) (lf 1990819) (lf 1990819)) (node (lf 2089087) (lf 127554355527716) (lf 2089087) (lf 2089087))) (node (node (lf 1044928033423917192) (lf 1144026463994478659) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 9298122878036193493036) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 8707529810309797806088) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391797) (lf 8560262135479863541828) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 16443154581) (lf 1080959575597105180) (lf 16443154581) (lf 16443154581)) (node (lf 48934106488855) (lf 8265042163909842763828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1080995317913796782) (lf 90169349013516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 963862685005709347) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 6641602578033813061672) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 9372080996614564446262) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 7969876226739257507860) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125905692598437) (lf 918834384642531382) (lf 125905692598437) (lf 125905692598437)) (node (lf 963880284776317062) (lf 8264925065921484406828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 136353804124246) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 1359910) (lf 3350935) (lf 3350935))) (node (node (lf 11068316684945203691532) (lf 17046683683) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 8264952088618760306734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 91268592222216) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 127556637229126) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3539277) (lf 9003074085033454960744) (lf 1335443)) (node (lf 61026049777679) (lf 1117024662070427760) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 8265042160611307880494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 8560181037701221892104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 136350381572163) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418967) (lf 1135007169977434140) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9371909858729212428340) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990160) (lf 9076734909961325903884) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429642899) (lf 11543273516) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 9150395800859894513704) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 9371909865326282195008) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 7231871356900223533078) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952352403462) (lf 12886237248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 9297978762848117375020) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 9298276023513268551766) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 114362497499206) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 900812289282998300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663629) (lf 8855401021365870575662) (lf 663629) (lf 663629)) (node (lf 139104127590573) (lf 9076842994153359736840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112161729912970) (lf 112163272884252) (lf 112161729912970) (lf 112161729912970)) (node (lf 136352328237224) (lf 13690830876) (lf 136352328237224) (lf 136352328237224)) (node (lf 8120901705) (lf 7896107283534492270646) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867109) (lf 129751902421006) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1279072873654419468) (lf 11677491246) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 680003) (lf 9298059825442386935848) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 139651399532616) (lf 1925349) (lf 1925349)) (node (lf 16712016089) (lf 114359276273686) (lf 16712016089) (lf 16712016089))) (node (node (lf 57727112241161) (lf 1135017070347386952) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 9150503889449974857772) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 8559919828922833928200) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457321) (lf 1949806) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 11363464594523139899412) (lf 1008900880973791260) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123159329734856) (lf 8264961099116549947444) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449960495) (lf 8559955859918876213260) (lf 7449960495) (lf 7449960495))) (node (node (lf 149538950201356) (lf 138551552344092) (lf 149538950201356) (lf 149538950201356)) (node (lf 1548349) (lf 1135024762163740700) (lf 1548349) (lf 1548349)) (node (lf 1558297154291384394) (lf 8855401025763917086774) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1135043461982748852) (lf 91269397528596) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 9298122875837170237480) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 9371909871923351961676) (lf 7852597349) (lf 7852597349)) (node (lf 1720444884026638398) (lf 107763145932836) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7181033515) (lf 15033172035) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443753096) (lf 9298167914032467279916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 7674521149379438624776) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408183) (lf 127556503011396) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (node (lf 65424633258023) (lf 819754091852234780) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 7896125296833490157620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 1946329093) (lf 1008898681950724136) (lf 1946329093) (lf 1946329093)) (node (lf 16980091053) (lf 7895981175048344272936) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 9298059838636526469184) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440087) (lf 107762072190996) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6641602578041397330052) (lf 13087719478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9371729710346070769708) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 136354475212896) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 8560172046994641551398) (lf 3514795) (lf 3514795))) (node (node (lf 11068532865973856010252) (lf 1080981565829988387) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082829) (lf 7527091332868290822190) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 118756383326216) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 127557308317776) (lf 1138821)) (node (lf 130304812884133) (lf 1135024766928781398) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 9371765740242601426990) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 1114120) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109960357789828) (lf 3473789) (lf 109960357789828) (lf 109960357789828)) (node (lf 11437512784544503480342) (lf 1008905279020367900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441748167) (lf 9371864822732938641460) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992464) (lf 135249326424076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98966046916740) (lf 1144021519011135528) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523358271) (lf 7379481348182792060968) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 9150503900445091135552) (lf 794719) (lf 794719)) (node (lf 135805995245751) (lf 8560226080294565445652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 1080971125167358006) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 7896017206044386557996) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 139654083887216) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 8560226090190170095654) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 135255768875116) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 1135043456478969976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747471) (lf 7896125293534955274286) (lf 7449747471) (lf 7449747471)) (node (lf 132507057873069) (lf 8560226073697495678984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946263557) (lf 94562496643100) (lf 1946263557) (lf 1946263557)) (node (lf 16711606453) (lf 963875879145439260) (lf 16711606453) (lf 16711606453)) (node (lf 9076798002144061472918) (lf 9150666023434607001652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679219) (lf 9076842996352382992396) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782145159) (lf 1008900885470511148) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223028284) (lf 7896026211044618059816) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 9298239982621621616704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1693419988264583272) (lf 118757322850326) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 127004935774343) (lf 1116998271643877440) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135164195684672269221896) (lf 8265006130714777223212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 9298276029010826690656) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 1622086) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 7717969971) (lf 1080956277062172700) (lf 7717969971) (lf 7717969971)) (node (lf 5436448841) (lf 9150593962542034059310) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 134149546344456) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 122887) (lf 117653516083228) (lf 122887) (lf 122887)) (node (lf 516147) (lf 1135019264605519900) (lf 516147) (lf 516147)) (node (lf 136904298930377) (lf 8855355989767643299894) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641320629) (lf 118756785979406) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1826967) (lf 1116988373153112110) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 9298077839840896450600) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9372062992111659581512) (lf 1990887) (lf 1990887)) (node (lf 1711436585126035516) (lf 135249997512726) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 11342766217) (lf 963882476215304259) (lf 11342766217) (lf 11342766217)) (node (lf 119310502109321) (lf 131952938975276) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487591464) (lf 8781289765007005958152) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506477) (lf 8560181070686570725444) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 12148170901) (lf 810743593928343580) (lf 12148170901) (lf 12148170901)) (node (lf 5839151123) (lf 105565196386356) (lf 5839151123) (lf 5839151123)) (node (lf 132507192090799) (lf 82472767504396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 878300894658461736) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 1144037459110920220) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 9150593966940080570422) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 127553281785876) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29140078370853) (lf 1080971125033140276) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912794631) (lf 9371954888128416448552) (lf 6912794631) (lf 6912794631)) (node (lf 7315693605) (lf 9150666036628746534988) (lf 7315693605) (lf 7315693605)) (node (lf 140203706269886) (lf 9002983975657512042532) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 11745452171) (lf 16644333688) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 9372062976718496792620) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579048063144) (lf 7969732104954111623176) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440955) (lf 9076734941847163109446) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 135253889826896) (lf 1138823)) (node (lf 1062952877763674276) (lf 1144031966183538774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 7896071250339426730030) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662957) (lf 8560172030501967134728) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 109962438189188) (lf 3383707) (lf 109962438189188) (lf 109962438189188)) (node (lf 16577388723) (lf 1144013269854748700) (lf 16577388723) (lf 16577388723)) (node (lf 135804250415303) (lf 136351522422836) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 8560172032700990390284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12080816260) (lf 864785697394393132) (lf 12080816260) (lf 12080816260)) (node (lf 12953575607) (lf 9150368779262130241576) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 123158187999296) (lf 1040479) (lf 1040479)) (node (lf 135805189939383) (lf 8707908119275567382548) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239321546759) (lf 1135007172595253302) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933166964745) (lf 9297969755648862617644) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 8855446079352376918102) (lf 7986864231) (lf 7986864231)) (node (lf 3522833) (lf 8707908129171172032550) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 1144050657881211000) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182422974478) (lf 117659421818926) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104396091621) (lf 8560262102494514708488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167751181) (lf 100066497314844) (lf 5167751181) (lf 5167751181)) (node (lf 12953493673) (lf 1135012667535654940) (lf 12953493673) (lf 12953493673)) (node (lf 66526963769431) (lf 9372080995515052818484) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880275) (lf 8781316789903305113614) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972877321) (lf 1116987273641484332) (lf 5972877321) (lf 5972877321)) (node (lf 21475369020) (lf 105564391079976) (lf 21475369020) (lf 21475369020)) (node (lf 15101305049) (lf 8265060189303468556360) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554777) (lf 7305793441184017317910) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8486322024707362447522) (lf 13422362691) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125765) (lf 109962706092076) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 9372081028500401651824) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 127557845188696) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 783720896249823260) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 9372026949020989390894) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 131952334995484) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 16107044892) (lf 1564861) (lf 1564861)) (node (lf 136354476007624) (lf 117659958689846) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905641205941) (lf 90169885884436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843393) (lf 900818886352863267) (lf 1843393) (lf 1843393)) (node (lf 11953940561512599404548) (lf 131952670539816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 131955086458956) (lf 1925315) (lf 1925315)) (node (lf 139104597278908) (lf 91270471270436) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 15637749925) (lf 1135019267223158860) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035209) (lf 8265105209906579554348) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 7674512142180183867400) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506479) (lf 8560226106682844512324) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 16443220149) (lf 11677319196) (lf 16443220149) (lf 16443220149)) (node (lf 1089988771729391762) (lf 7527172400960118521908) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140203773485231) (lf 9076473701182937939980) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 900827139132686376) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 1135043453861691420) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 9372026953419035902006) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 1212436) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127007083520135) (lf 7527055302971760164908) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906709733) (lf 9372081008709192351820) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 107763280150566) (lf 3293443) (lf 3293443))) (node (node (lf 24741897609229) (lf 16912769148) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 7527082325669036064814) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 7969741112153366380552) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3350935) (lf 8707908146763358076998) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 129756868477016) (lf 1204363)) (node (lf 1062952877763625100) (lf 1135030264486920288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 7527172397661583638574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429645) (lf 107761266884616) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 12282290327) (lf 963870381587218460) (lf 12282290327) (lf 12282290327)) (node (lf 118211661586583) (lf 8855401024664405458996) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 7969885229540465754124) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691175943) (lf 918841537910636588) (lf 3691175943) (lf 3691175943)) (node (lf 12819292335) (lf 98967321215016) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 139650862661696) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 135249863294996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120685952419553314) (lf 900825483422752832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 100067101294636) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 9150666042126304673878) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 118760409858116) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 1071952929991475342) (lf 810740295393411100) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 138550143057966) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091565) (lf 118756383326216) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 109955995164700) (lf 112711552835717) (lf 112711552835717)) (node (lf 105565331554472) (lf 963880277192015900) (lf 105565331554472) (lf 105565331554472)) (node (lf 66526963769417) (lf 9150449851752004452406) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 153937533648904) (lf 878300895061114926) (lf 153937533648904) (lf 153937533648904)) (node (lf 565315) (lf 109962437656616) (lf 565315) (lf 565315)) (node (lf 843877) (lf 131954818023496) (lf 843877) (lf 843877)) (node (lf 136905641238745) (lf 7674737329858134196246) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 7896125292435443646508) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642341) (lf 76974940848136) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260711) (lf 1769560) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 918828887084204060) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 7527091336166825705524) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 7305577262904345001996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435924489) (lf 136347495456796) (lf 5435924489) (lf 5435924489)) (node (lf 1564843) (lf 1008923970718318620) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 138550679928886) (lf 778323) (lf 778323)) (node (lf 1135043461982863540) (lf 91269397528596) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 319523) (lf 12080021539) (lf 319523) (lf 319523)) (node (lf 918844288368394372) (lf 8265105207707556298792) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8929278100447367282850) (lf 8265105227498765598796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1720444884563640414) (lf 1343524) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 9371909854331165917228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 81372987424776) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 9076770969544670511172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 9002857884217955877012) (lf 1116988373152940060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 9298059832039456702516) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144046262788374702) (lf 91268860657676) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1946329107) (lf 963862685005930536) (lf 1946329107) (lf 1946329107)) (node (lf 16980123837) (lf 7084324435803647606824) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 7527172407557188288576) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672231) (lf 8560172037099036901396) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517413499013) (lf 918841538581725238) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 8855220876281263800364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 138552827412566) (lf 16443613413) (lf 16443613413)) (node (lf 3416479) (lf 7305793449980110340134) (lf 3416479) (lf 3416479))) (node (node (lf 11068532865973856059428) (lf 17046986878) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939109294114947084) (lf 9150395804158429397038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 107761266884616) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 129755660517446) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 129757942218856) (lf 1597587)) (node (lf 11142112669538808283150) (lf 1135039058432458864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 8855337970971087274030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623630630988) (lf 8707754990291166740488) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 909820592747806859) (lf 92361661374492) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135801968320663) (lf 1144014369366392860) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8855446060660679245876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124957392) (lf 114358605185036) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118209782145171) (lf 13087637548) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 9297969753449839362088) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 8855446067257749012544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393833) (lf 7305658333195195957270) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059377319) (lf 12885450816) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333810761) (lf 7379562415175108132908) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 9372062999808240975958) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 118760544075846) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 918826688060915740) (lf 1466419) (lf 1466419)) (node (lf 663625) (lf 9150548926545760272430) (lf 663625) (lf 663625)) (node (lf 130307497500845) (lf 127552476479496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112161729912964) (lf 1335324) (lf 112161729912964) (lf 112161729912964)) (node (lf 136352328220840) (lf 963882476215304220) (lf 136352328220840) (lf 136352328220840)) (node (lf 12691900407449987498056) (lf 9371846809433940754486) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867061) (lf 135249460641806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279072875734867988) (lf 13087653934) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1614019) (lf 112161460944936) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 8855446071655795523656) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933528) (lf 118757322850326) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112224777) (lf 1144024264971190339) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9298077842039919706156) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 8707493781512778776584) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162411) (lf 1998964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764785700) (lf 1080958476085461020) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 131955422757064) (lf 9297978767246163886132) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523735143) (lf 8707529812508821061644) (lf 8523735143) (lf 8523735143))) (node (node (lf 149538950201352) (lf 139648916504604) (lf 149538950201352) (lf 149538950201352)) (node (lf 4362575925) (lf 1144031961552699420) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 9150548930943806783542) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 9371909852132142661672) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 8855446073854818779212) (lf 7047258181) (lf 7047258181)) (node (lf 14093884494345342271550) (lf 8560181053094384680996) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 90068884478223274941366282) (lf 15033983072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 630859) (lf 9371954890327439704108) (lf 630859) (lf 630859)) (node (lf 136905372803273) (lf 7969669054559328321544) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 129755526299716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899282953) (lf 3375485) (lf 4899282953) (lf 4899282953)) (node (lf 65424633159703) (lf 864790088797028380) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 8265060178308352278580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3557007381) (lf 1008913530189774888) (lf 3557007381) (lf 3557007381)) (node (lf 1135012671898681516) (lf 8264916056523206393896) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353229) (lf 9371846814931498893376) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440055) (lf 7674737328758622568468) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113757855906) (lf 963870381587218467) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 138553498501216) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 95119232770189) (lf 1117010366271782998) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 100067235512366) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 127552476479496) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3178821) (lf 118761215164496) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1204357) (lf 3342661) (lf 129756331606096) (lf 1204357)) (node (lf 130303739076749) (lf 1144031961552699427) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 7379562416274619760686) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478765) (lf 7305793433487435923464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730988573316399126) (lf 1080962874132037660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 117659824472116) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792662171728) (lf 1146892) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10000416900) (lf 783720904101576748) (lf 10000416900) (lf 10000416900)) (node (lf 4228309039) (lf 95668786282536) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 9298077853035035983936) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323415) (lf 114359142055956) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239724216359) (lf 1116992774085738550) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 8264952087519248678956) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 138555109113976) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 114360350015526) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 135255903092846) (lf 4630585349)) (node (lf 96218744414351) (lf 1135043458626453624) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449665551) (lf 8265060175009817395246) (lf 7449665551) (lf 7449665551)) (node (lf 139104127639757) (lf 8707800026287440527368) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167489029) (lf 107213926793244) (lf 5167489029) (lf 5167489029)) (node (lf 12953510057) (lf 1008911876090232860) (lf 12953510057) (lf 12953510057)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 127552744914956) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 1008913530458210348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223028284) (lf 8264961092519480180776) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401323098192) (lf 9372026958916594040896) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1693419988264583256) (lf 130851950936086) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100617059360903) (lf 1135012670153392192) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754491495030974873608) (lf 9298023798844391161900) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577781927) (lf 9372063005305799114848) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 118761215164496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 1116985074618007580) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 9298167915131978907694) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 135249057988616) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 385039) (lf 117660831105052) (lf 385039) (lf 385039)) (node (lf 516139) (lf 1144026463994478620) (lf 516139) (lf 516139)) (node (lf 136354476007638) (lf 9150503894947532996662) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104664576181) (lf 135249460641806) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1564815) (lf 1135014320159031342) (lf 1564815) (lf 1564815)) (node (lf 11953832472922519257092) (lf 9371864816135868874792) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892547) (lf 9372081006510169096264) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 91270471270436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15637749927) (lf 1080976068271767619) (lf 15637749927) (lf 15637749927)) (node (lf 128106595131529) (lf 136350985551916) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205353373736) (lf 81372987424776) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522861) (lf 9076689904751377694788) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 16443154611) (lf 819750793317302300) (lf 16443154611) (lf 16443154611)) (node (lf 16309215443) (lf 8265006135112823734324) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735783) (lf 7231799293808627335180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 819747502097350696) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 1117024657037197340) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 9298167919530025418806) (lf 1728715) (lf 1728715)) (node (lf 69826975260727) (lf 129752305074196) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29139809902597) (lf 1116991674574110772) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821732469624815622) (lf 9372062974519473537064) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9372026965513663807564) (lf 7852564549) (lf 7852564549)) (node (lf 1148553160883421374) (lf 118758262374436) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15772016811) (lf 16643981379) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8707601867903835865096) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473723) (lf 114362497499206) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 8707908156658962727000) (lf 1204359)) (node (lf 1062944631225090188) (lf 1080987068958376032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 8265006131814288850990) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 8707745983091911983112) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9814001136676590682123) (lf 3408255) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 12819292327) (lf 864791188308672540) (lf 12819292327) (lf 12819292327)) (node (lf 119311441649815) (lf 138550545711156) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107217) (lf 9076680866765797359628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 918828887084204067) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 9297942731852075089960) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 131954281152576) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363734) (lf 9076843000750429503508) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724199943) (lf 1135014320695902262) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 9371756731943835041836) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 9150593984532266614870) (lf 7449927719) (lf 7449927719)) (node (lf 3391763) (lf 127554489745446) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 1144052854756982908) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879407054862) (lf 123156980039726) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057823949) (lf 8707836055084459556872) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217805837) (lf 107214597963804) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711688373) (lf 1144019866924613660) (lf 16711688373) (lf 16711688373)) (node (lf 6510288983) (lf 7527136373262611120182) (lf 6510288983) (lf 6510288983)) (node (lf 16577880243) (lf 81373390077966) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972860937) (lf 1135001675037114412) (lf 5972860937) (lf 5972860937)) (node (lf 1581247) (lf 8265006128515753967656) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 9298077857433082495048) (lf 15101305041) (lf 15101305041)) (node (lf 16712130805) (lf 7674728322658879438870) (lf 16712130805) (lf 16712130805))) (node (node (lf 8486285992611741450374) (lf 13423370312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 8265042159511796252716) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 9372081032898448162936) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 129756868477016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 819749693805658140) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 9298276001523035996206) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574823) (lf 6124985642184786214924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1006739465) (lf 131948912074780) (lf 1006739465) (lf 1006739465)) (node (lf 1548467) (lf 16643981340) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 123157516910646) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 7969732111551181389844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1835200) (lf 900818886352986164) (lf 1835200) (lf 1835200)) (node (lf 125907840344261) (lf 136350717116456) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 136353133035596) (lf 1925283) (lf 1925283)) (node (lf 139104060407996) (lf 108862657576996) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 128104447385737) (lf 1135019264605519939) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 8855401020266358947884) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 7969660047360073564168) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522863) (lf 9076734940747651481668) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3277175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148056213) (lf 963865983540641820) (lf 12148056213) (lf 12148056213)) (node (lf 1761367) (lf 109963242962996) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 82472767504396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 918841537642201128) (lf 14161436819) (lf 14161436819)) (node (lf 8389107741) (lf 1144050653250650140) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 9298276005921082507318) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 7305793440084505690132) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99517413531813) (lf 878307492667850806) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 95669054717996) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 123159664394326) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 114360350015526) (lf 3318163) (lf 3318163))) (node (node (lf 59926403964965) (lf 16912449603) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 98967723868206) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 9003056051943247773766) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 134154915053656) (lf 1335435)) (node (lf 1433647) (lf 1144037463741677664) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 109962840309806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792429613) (lf 7674737322161552801800) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 16577388711) (lf 1008906378532012060) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164759) (lf 9150548929844295155764) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124990184) (lf 8560181039900245147660) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 11543085091) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 7896017203845363302440) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 8855401031261475225664) (lf 1827031) (lf 1827031)) (node (lf 9372063017957162926262) (lf 6125057705276382412822) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811084653856798556166) (lf 918841539252813888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 7896026213243641315372) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 9298239994716249522262) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 127556503011396) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 819747494782369820) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 139649654702126) (lf 6510223437) (lf 6510223437)) (node (lf 132507057627309) (lf 8707908112678497615880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 94567463469188) (lf 109964249595932) (lf 94567463469188) (lf 94567463469188)) (node (lf 136352328237236) (lf 1135017065582231580) (lf 136352328237236) (lf 136352328237236)) (node (lf 6510288969) (lf 9371810780636921724982) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867123) (lf 114358739402766) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153937533632520) (lf 900827139535339566) (lf 153937533632520) (lf 153937533632520)) (node (lf 581699) (lf 7896107275837910876200) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 136352864600136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712114409) (lf 8560181045397803286550) (lf 16712114409) (lf 16712114409))) (node (node (lf 22542605918217) (lf 1117002666804314179) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 8265060173910305767468) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 7231754255613330292744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 1900648) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412517) (lf 11543085084) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353741) (lf 100067638165556) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 7674512144379207122956) (lf 7584210991) (lf 7584210991))) (node (node (lf 149534520999944) (lf 136352529055772) (lf 149534520999944) (lf 149534520999944)) (node (lf 1466539) (lf 1080981565829988380) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 139650191573046) (lf 778315) (lf 778315)) (node (lf 1117027414004498612) (lf 7305658332095684329492) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 8855401018067335692328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8855401037858544992332) (lf 1876069) (lf 1876069)) (node (lf 1720444884563640382) (lf 7305793448880598712356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3154485291) (lf 14362001475) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 8855446056262632734764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 82472499068936) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522869) (lf 118760409858116) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335881) (lf 3539321) (lf 335881) (lf 335881)) (node (lf 1499191) (lf 1135002771930857500) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 9371846808334429126708) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788341934) (lf 7305658327697637818380) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3556941843) (lf 963877533915988008) (lf 3556941843) (lf 3556941843)) (node (lf 12685058221) (lf 7527046293573482151976) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 109964048269376) (lf 8389369885) (lf 8389369885)) (node (lf 140204444672215) (lf 9002893894868871446548) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 12215148598) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9150368781461153497132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 139652339056726) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 7674728331454972461094) (lf 3449251) (lf 3449251))) (node (node (lf 11068532857727317475340) (lf 17046683715) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082885) (lf 7084369475098456277038) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 108860778528776) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 130855172161606) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 1135039060579942512) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449747531) (lf 9298059828740921819182) (lf 7449747531) (lf 7449747531)) (node (lf 110016382146554406048989228) (lf 9076689871766028861448) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 92369915805724) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 900825483422728220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 9150593965840568942644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506990739664) (lf 8560262104693537964044) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12282159239) (lf 963864884028997667) (lf 12282159239) (lf 12282159239)) (node (lf 2089151) (lf 9371756729744811786280) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 9150593972437638709312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393817) (lf 8560036930209727168534) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 96218610196615) (lf 13087801408) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852041) (lf 7527136367765052981292) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 9372081014206750490710) (lf 16577847527) (lf 16577847527)) (node (lf 3473693) (lf 127556637229126) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 11274616860) (lf 3691421747) (lf 3691421747)) (node (lf 7584096337) (lf 9298122879135705120814) (lf 7584096337) (lf 7584096337)) (node (lf 139104127393965) (lf 9003074032256896827400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 548892) (lf 1171471) (lf 1171471)) (node (lf 516157) (lf 1008918473160097820) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 112162400469046) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329300533) (lf 1163278) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1279072875734867980) (lf 963865983540813870) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1630403) (lf 7896125290236420390952) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 9298167929425630068808) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 8707908120375079010326) (lf 2072701) (lf 2072701))) (node (node (lf 1333122667058085896) (lf 13691543628) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 119311039013061) (lf 9371864818334892130348) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487820840) (lf 76974940848136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375405) (lf 2015350) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950764785684) (lf 1116987273641295900) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 131956429430988) (lf 9371765743541136310324) (lf 131956429430988) (lf 131956429430988)) (node (lf 7449927727) (lf 8781316788803793485836) (lf 7449927727) (lf 7449927727))) (node (node (lf 149538950184968) (lf 139646432993308) (lf 149538950184968) (lf 149538950184968)) (node (lf 4362575917) (lf 1080987063388209180) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 9298122883533751631926) (lf 1810643) (lf 1810643)) (node (lf 69827109511255) (lf 108861583835156) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400995) (lf 963869282075697204) (lf 1400995) (lf 1400995)) (node (lf 5839069255) (lf 8855446054063609479208) (lf 5839069255) (lf 5839069255)) (node (lf 7047258149) (lf 9150593979034708475980) (lf 7047258149) (lf 7047258149)) (node (lf 140204243271902) (lf 108862657576996) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 11745468587) (lf 16107462768) (lf 11745468587) (lf 11745468587)) (node (lf 876619) (lf 9298239971626505338924) (lf 876619) (lf 876619)) (node (lf 136905372803241) (lf 8559964864919107715080) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 7969930297422576746566) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 11437512784544503578662) (lf 918833285130780700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 8855355988668131672116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946257) (lf 114358605185036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3556941829) (lf 1116985074618228776) (lf 3556941829) (lf 3556941829)) (node (lf 1564735) (lf 9150359772062875484200) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 112163071557696) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775308983) (lf 7969885233938512265236) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412490009117514285188) (lf 963870386754863158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964805) (lf 7379508371979579588652) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 139653010145376) (lf 15369543845) (lf 15369543845)) (node (lf 3383707) (lf 7674737338654227218470) (lf 3383707) (lf 3383707))) (node (node (lf 130303739125925) (lf 1117010363385823299) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 7896026214343152943150) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 8707908152260916215888) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p31108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124409348718dde1552402c7ed10e106c60ae81b08edf1dbc40251ad8b360ebc8d5c5710bd146a61d785e2a34f0a5c0d851a58be219ca8d1c68d0b2e19ca8cdc33d233546860f382d8a33f05542c9827d0331466e022919aa33b05542ca8198a1f7167487d519b87860d628ccc3370b2211c41b3505f8006004c82f519782aa031c0cb51958006464e0078106a3231ffc405518f89ca104a245c54b0cf1121e245848709d1463619a856706951296388866d0aa9128e25184e30949437603690dca3171a9c2bd8554a3130cf482f518784fa46060aa9180a30b1d8c33c5183891e0dda8c0c58b00ae06628bfc6a70e5e1c521b8c33f06e145f61e7808aa2f7019c1ba50c180da43028bcc48d06e145de18c8762a1f31be487c46db82b600fc0bd46d58d7a2b3a325c6db0a7a1b52323c64b0a76191a8bac2cd0ec945ce22984f9083945c627980ad223e186c0fc916f910a1f0e43087c2a2db1af468947c78ff61f1a8b5c5890b8545a60eb8222a2cf15fc0c15165812202da8b1c293051a0b62761c443018e195c7615057a0ae088a8b0c0ad157d05a60a9802b03e205a27a2c5f10c911c5e08b8f448e271c4c2a28716a2bf05740d9c5a70365435e18790d6a2bb03340f080910425456e19e84f906b5456630790068fd70b2c3fd87eaa2af145c24e5155850222443eec8750fb9454e106821503c202e28a8c0910171219e405887b10cd453e0af81e1003d453610b8672a29700442aa5149866e016c1b347ab8f5621a642c8868a28f091c16c514582ba168c2aa514381da121c236484d8f6221328a0c1df046144fe19e83c500760d6289ec5970bc921fe18183248eeb21fc3ba913b906e1482439c8830e4e1dde3bb8872a2730b8c3a04349866a0d2289bc02b0066394a404c879101144d60a98168a267017c0425131866a15741c98348a25f19cc0ef82d8a25b1aa4274512b8aba0e5c2e140e581ca041a894c3dd09da0fca05ec519063e1d9205dc0bb000a02f2893c5150e161d8a892c5dd08aa1a7a891c3130dde1d8a87ac30321e9448636f8754a23f0bb430d8744a23b20f441f87f6a2370c4c28887630b3e0bd427d874f0be2043288cc5112229445e279860f209d44561898764a22713f43a75111887e443e3299008821b1d343a786a70aea1552084c109000e0432046c15b007215f413881cb0301022e0468003011544360228354a21717dc1f2437980d60de2884c6ef0ec6138c35951078a4644163ad9103a09620d2880c8390f2b21d43ca4379867e126c2d28378a1ff0c743b350fd8ae20d4a87dc15d052a071c0d850f986321d8287bc24f05b143d61718328a05b40b456180ad14bd43ce19e815b008e007a878c577081a0d6a3b7c76f10d543be3d3884ea1db15fc0238356a1d720cc40247a790f61e9a874c3b50f5f166c87247738ee61eba873c0ab015a2972414c85910510dce19f8372a1cb0cfc1ba50dd867e4372871c171003d415632682369043415441050e18be219c286fc1b30b46169c3b350dd8b520dd286dc5a7036143660ae81b2a1af077c11b481d903a223441a50d58d5e1c52869c33f06f1434685e8522a19f0cfc2d48378a19b05742d481b2a19713e42298414a19317fc343486d911a20723c8c8590f21215e4368856a18f1a9c36850c5a18a368c31b8bdaa18b18cc31f8bd68faf13e420a477d8efa1f5a861c4fb05f21d3a3ffc87b0ffd43062d481b0904b223441250bf8f3620da3bcc77910411f0644087c0a17b413441b4827907e209a85dc80510661eb285cc2f3211542de3ea88750f3942d63ff887b109d411629b904510a542ce35e82e90e85425e84b8686a163167c8538710a15f167c338488b911622343e850ad83be08ca855c5990bc542a60ef863d02e608322f6c5390e2117ae2f585390bd9429e2a2854b0ce1429629c853b0ce1428e10582d902c608f412e50a1a06a221a84fc09f0bfe422a84ec59f0e21426e329909121331a2484bc88b111a216a84ac68710bf1de442f506f85d641ba849d04b10f94246286908f8ca61d52840c2e7210108ee14f82d7047542360af816105b1422e0ef8210a113194c821508787c613a2842c2fb0c7e1d42841c5b90d111dfe3bf87d90501420627b86bd0e8541fe1809062a0fb1fc43cdc8810f351ef683283248f171fdc06d877b8ef61e2a3b5c2f703be05bc83d840b041907763b587bd03b941ee0b782f704151f4e44087d2a0f30d041a184e8a0ef0fec2745075816a05d4109507384c641aa838c61103f141be27b86110e8941b6123906a956f0b8c1708ab6a0d7077c17b82d8a0d313dc09e50678d7a0c943a09065a09a1fc25fcc30306022fe2831c23f0501418627b8742a0bf15ec1ac505d8f4a1ec643c87b08cef40ec19546758cea150c33b505b864a1fe63be87f88f9f1df43e750598a1a1d6a421c76b108614da82bd0530eb541564308892a0a7224c3e5c8610f954146111885b0f9322343e4504f8d0e1d1442e904d910221fa825c88d1115412617b820ca08f14dc426904590f2210a821c3052083143481fc75b207b0ca481dc88b111a1fba81cc303206f0b8419480a90fee04fc81ac77b0f4140ce054813f2063036c817c79b11021e1a816c0a901562eea815c43f065b1414291432b865a0afc195452787c2104a292c527099e1492814c3010655) (ReplayFast.packedGroup 6 0x1e0c3e5821ea52b12b429252938b3e1c3a948c5a506e14a3e28683dd25094a36330875aa5171b843758d94a51303f409e5287a09a42ca942c75b104210ba941c09f041d4a062869274a04f1b84813527f8c362ba293ec777112149ee3f28894a4f31bac3ac5277822e0a0293ac30924e71b843ac5271847e1f82937d26b07e549b685285970bcd1f3e3e78822a4c7498c098526b902e1e7a413c82711291fb63f68886a4d315f40be526787ca13a2932c885102e0fd2931c79b0f2549860ce8230a4bf15cc0be525d80d60dca92dc573007205fa92cc595032d495e0738252a42b019490a525584461f2c3c15253863e1d8a928c5110ec5493e0339186a49b1a442f3521380ca484a91dc7e10f7e07e22bfc57f247548de0219236a4970b64924c6ab04a548762bf80472439491e0d7906d0361491603482950361490e1d68358a48315fc023835aa47f17e40f4523d8a9614ec36b523b808e0d62244c489090a13a291cc3f709d141de2049076a31301148c45237839a15cc137c26f030148d603587aea2f7166c8bd488d8ad62232919c3e10bf945ee1da917aa46316a40d751e3a3c60212917c349216a1702916c57d030148ae26e84a0a45314e4872522785ee422a912c8070ee605aa911c03923dd424e849875aa44300e4107521f8ad644d485d91d6a43b06c40d7818120da05fa90dc3cb011548662bf817e86eb018c1ba417b807205ea90bc039010510761db8084882f105c270841c8d3318dc34c5215845a168c86c5213845a2182908c46b0d5e03c28eac05923a9481e10085f5240d483e29087e3106d48360f385548ddb11d4376520b8a861902904c5f9240f024c0f4434b869616f685a85bca40b12e4902486f8b3e21ba902c4af1b29480e2cb856d0d1a1792900c56d0bc947fe2898532a3eb0c6416c519189f61d228c5c5a121a50a2e1458126a1b7157486d517189f2104a43cc02d10f144c608b8366a2530b3414f51218b1616547ae511b8076018c0425119806246322e3c24d01e117168c883668a6b171c29a85c4a1bf018c1b9507184a203c2819c51902953d661f1809c84770c5411d4f5785ae0a7a3dbc76d0f6d0d1e3ff8346911b0fac1a4487590ea3d741c98f5687ff02541ff910a9103213c3ff91d686ef16841bb487987d644c243ac38706fa3d62437d0a70e1d21862d181ae90b316a41bb40eda0f203b2252c59f0949212e1759032909300f48fa484785da45c2422c15d21bd20fe1769070907b0cf48c54833a2364462418c50b22411fee21b912882db054c0b6416b82a605aa1a3c335068d0d3619a834c833705540cd419382aa064a1b3c33706cd065e0aa8196832b05540ca434b872e0d2a3b4c7fb0ed11e8e3fd87a28f2f1fec3cb478d8ff61e323f2c83f0fc9206641f883c8fdb20fc40c47718fda1dc23b6c8330ed9205e4308816901f218440747bb90c21eea3c4c8610f111f5643a87d48fc722043f1478191021e02071c88101c5205644088148fcf22343f3408f911a023a3ecc88d0fb120be42c886e800321e40004537909614da416c8490a6d20ae42385368fd3211429b44db9062136a3f3c82b09b51f9641784da8fc720b426d42cb8fd20b2a3c7c7e505951e0e3f382ca8f031f8c16540e38f1e038a047c781011d1da63c1808e80031da4000476d8eda00023b8c771000147f62d08370a3f7017c8de519d80b646728bdc33f22f5459e0ad916682d315940b451438686450a8bac51122e944de0179136a2170d04885510d867a4432878c33d21e143f619e90fc83d3057c0f441af82ba06ba0d6c15d03590f961a083e48307056c0c1418182b606020bec15b02f905fe0ad817e835705740d54355867a0d521adc33d06b50dde19f837684a70584129446d868611b20bdc15b02f54186177906086af0cf41ab4353867a0d4a14ec0690539441e2d29106a1f701a487d51278632449a866c06d219943b619e90eca10b13f484251db872e476a860c1c52181126e24d85a5042b0a648bf420f841e0b4410a51f980760ec404451f780c643921a5c031069547d60828015016d47ce03191878b42439286dc58721b6461a8f8c5f10c8147be02f8082a0db0c5483647a18f420b2c41f87e8a3db01840e291a68f731fb43dc51eb87c610628f4c28905b1479e02e8084a3cb020c8f1c0050199478642685c0a3bf049c0038082a3bb167c2f88554a3b700c489590b50695436e42685c2853b057414e90da852f057414b85a70359469e0ae91a6a2f316948bc434b866a15741a551d9a0fa0c8a8eac33723a903b689684e901da11b28ebc335069506660aa8198836701a40ae829d036543060ae90c0a3ab11cc1b350c1852a43028e9c06721a5469e2d391a6a19f080416c449980da433a249c4990925460e0359182a20f0cfc035849b06ed21ee283910690ab21ec42a51d18ace1b028e7c0370111466e2b8919a8fc322343f082caa353166c8d451cd85ee09d28e5c1b50115472601b808486eb0cfc2cd83bd06e9471e0ae90c0900b1bb440287b8a38b07440454359867a0d628e1c0370105470629d8672a37f16642f251bd806a020a8ddc2d1046146e601a8084a3570f1c8d551b78532049a8dac2bd05760c5c8d9c26b04ca0b628d8c5ef0c3d460e2cd833f0772460a207c40f07fe13a28d4c5712351124e24984e8a35f)) (q (ReplayFast.packedGroup 6 0x14f429c8714a8174ecc13a540985b242340f18554a80f2d049c18a42a80b01dc5b05403a3de40caa00c04106b54ffe00a8126a0bb41740b553fd8d5a15529fdc45f1f554fe60c38f729ee30f6c1e8806321a537fe6ff8f7127ef01840d553f580ba40ca9f9c0d11d0d41ce0ef82f720e6082a9f8c45f08863eaa9f7c2c9043d4fb61a7845ea7d7025c0f453e9a4a64d9405e53e785ee08349f2c26305b14f8e28c875ea7c31b04434882aa7bf2f5c9dc8adea7bb19bc2aa53db8e0615529ecc0c7087603729ebc0ad27ab10ec96b53d3815a036a9e8c1e324654f3e18087bca7974f2c34353cd8df2494a9e5c64d01794f263358696a78f4ee49e2c79b2781211e171911f108e2224163905aa7870c5c16c53c18fe20caa9dfc0c704454ef62738412a5db183c97653bba7621d129dcc4f726254ede1a78580a76b41bc27b90a126254ece16b8212a76322243fc832aa75f01dc09a46f38de61bf42aa53ad85ee05dc9d5c1df04194ea60568618a74f19943348554850b0e04142533f85d64cfa963c30b258d4d562ce9354a65b10dc99650578a1a415a991c4fd26454a261739288911b00ac446521f8066487a9c6c03123ad0a2e075828a83bb055c0ee538985d64d0a93cc30924f1496617c938ca4870bbc9c4457d80b649620bec57d02f948660229242a2f30cfc8bc506785c6419a023c04724314bfe17a92fea4b7073c92d485980da21628b3c04722cd4776189911523ba1d8a9d2c31d0cde068485653a389da111c291534389ea4d0a9d0c4f105ce12e429090bf2671068e0d1805d03a549e62859278a603142c18286df26020caa8bbc51122ed4e7e27c84570a654e7616f83228c13184c304538389ea4e0a9cdc5070a414e669cb8555049641aa9cbc1a10cd242b29cac50309e214829c9c66b01794e46290938fa2061d62930c31524c1494e28c9252a71b1b2c3a5538b85ae0b3c0b7820ca71313dc09f53878896036a9c2c63f22254e0e055813ea7030c743358760a6ff11dc3f148718dea21c28b5c31f0a3202f43b1866710e140ce18f9032881b0ff420684e8850b1624013855d050a45ac25988818b8a475a142c02711010a0e14282c505054df6019856b23ad4dee6e08eb903763ad29bcceb31d6a06dc6e053778be216843385375800643928f0d05f21c9065e8f08196a17715ac85d52258ad600cc91250bb806642ea912d18d04b248928a6c59500b61ec48a68196a6e700cc2b59134a6e318dc05c514b8026452a85dc349217644d29b7c641016a190a9b6c217032d44c63d88809226246729b5c55d06914d2e1d5934aa1a343443a25369a17a1d129b3c40321d9474601f93668edf1dbc8e853678af2081c0bf51bf8e6246fa9b2c59f0ce54d8e01b8106a6c3417489a535f806a02e29aec069052a06aa9adc4f705de1d12918c06d24614d6627b8744a6af1bdc24e43578aee00ec1e08356a34717c48d153558e6e071c2f25353801615529a8c54b0c914d3e2f89144a69b0cf419f83d6a69715dc1ab534982ea082a1abc40306ad227e47180a9113d4d1e2a18648a68b31e407e8aba94a7294c0558baa84f7075c0fc923b0f7e412c3e4875d04f6087a90ec5a900da48720bec27102f94d0e057813ea683188c3178554a67f10dc27680af027e49ac99646ff8a2e1bfc09184a0a67b0c9c99dc7dd0fe54ce62789288a66f046c090801ea66b141c27887e2a6671334251533183ca08da997c33d0682104a996c4ed25ad4cae31686210aa94ca636386cf0aa9411e28392732206148230cc07701bd182630c8609208d415e0eb80c720ad4c9e2a285390dad4c961ed83d30b36434a82bc30b0cc2415a991c63308354c862789312a4e70c24939531f89e24c4c85f8520a63b1104282931b89e24c4c98cd0bf0a454c5e29280db262b1e3442041fb89ce139425041f783f60b0c0fb531385d602a409f53119f9a38941c18fe0a08f411c2e0530f8be60f927a5cde71ed206ec7a5530d8afa060a985c31d26131bdc11cc5150ec508d611c82d504694c1e3359302a60b1444981c31d0ec91d06330822284bb1af417686110e82220c44287d50f860972192c325260340ec3ac52ff89f61d3a0d6c5a703594bf627790b2a5f7075c42352f988d203c297bc0ad1d514bd617a874ea5e7137c25052f180ca06aa977c51522291f3e11187cf085d4bb62798744a5d7067c0d382b8a4af1abc92b52e990e6418282ac0bf20a94b9e7aa8fb925cb15e40be52e38df21d8a12ec16503ea0b2412e52e18caa1d5a96fc19d046545be30882ed20de02a48b752dd8f92088a939c50724e54b6e0eb81f8a23f13cc88f516fa2de07ea96cc2c504bd4b5e1ee83f4a5ab1b2c3a652d3860a194c84bc50d212d4b463b6882ca59f18c43128554a553142c95452cd860a1d62956c50d25594b2e413847ea593195488b529985f64a62963c6550eb54b162728418a5871ef43a152c1864a4afe8328744a57b139c20c52bb85f64ae627d874c87e31fb41f852b7830a09fa94cc4fb25314ad62d181aca56719ac18e823300ca08da958d04b0eb54a0e0b19282a55f1fe443b52ad8ca61d6a955d04d0e854aa636f8758a54f15e40c052a58b721a2a951c5ff0e894a860c3827ea53f0f74217529d8896445a94dc6bd18dd4a6631a874ea52f09cc3255097a12e1d6a3c1c23f030e) (ReplayFast.packedGroup 6 0x1d2aa37c5470a9a19c29a4c2f702ea4d228c9d1c3006e464aa1ac2f70d9e18ec3a552b3801a06aa923c6350d2d04ee055813aa2bf172c22d4e4b85de4e0a691c6e11f7d303e177906880d35334686831100d11b1623386f10d8a50f2432c6eb022e378a3c6c515260501a6a668d0d181e2194156806905420abc3c68d23142b0ab40ef80771429285e0ef81b1284a004c50b94331b8b17c49f34d239a462d92034c1df291a41b4923941900d240ca659c3811c2d285e001800d05ee05dc106820b0c7a02e2432c2ad181e077c11880cb215a1e3415782a110ca371465992b3142d32ce85694c519662d926e2d4c51a4751e4521888f1a3f0bbca37486585ee2192659c1df05ee23f4521943528e605dc31e820c942f285ca694c0fa99a531ca898c0f1b8a0ac41518d1f1966211469186e12956457c032814b0a2e031c725515fa2be3efaa55c1b31f7d3716a898c0f052e371414a94ab1a4653a49f15513855a0abc1508d93835601a4978829727ee0614422814b0a2e364c5858c01290f311462486e100ee391a6c9d48716ca33a46c98077022e375aa63d4cd298e3432a86c4cd1f694fd602f93f4a9530bbca5454c7aa1a531aa88c44b07e9543615082af055a2d2c03b950d1c0a543e02e941f1d7d54365a580772a123814a85cc4500be01740a590330a2e312461c87130dc21c5aa84c077030e540402e80c71d69541e70295059dda04a4795550380ee3db2a63c2a1055a531c5a58ccf03d6095403b8c2f1edb061ca808f472386022c0418ed506f6008401d8f6d0ad605b43d690eb271951c617784f728e154060c38deaa9ff045c79554fd8d220f4aa7dc6670179531e0ba8083298d53e60ff82d8a9ef07f4a7ad49f1c0953ce9b8820a9d6f21f482592789c971c4c7634dc19b82392c06a8eb6a9e301dca77cdc11b6a03446fc54eda9ba0a02a75cdeb1d6a033c73a4863a06a218aa55c185290f0c2ca554dc5a5e24fdc95a8b2f181e01dca438dc51a4552be03b94af1be553a69099032a9231934a4854e788da13a2a72d243205e035aa71c30b2551538606e877b0f99498e177926320d151ce1779407214251caa6fc44f01b953763ec8798a9b7075411154d9a34a4572a55d4ab20a64a326e2c661018e37128f2c05d23c9535e02f81268f1b5334690832f0f19532ea469245283240ca3c6d4cb03be533469082ad16c601dc50a878ca69300d41054a1585ee38140308865a692020a3c6d4cb03be533469082ad055e36945b18077142a42b4118864d29a602fc6d185b908860374344878d10c9532ea668d21055a0a845b180772995477e02f91dea9ab01840d85349a37a4d22a69d3ad0cca19a4a1954d1801a02e2a67c37b0b855336190814ea99751ec70293f71ee553266bc8655185d531e5a594c580ee3812a61c31b20d54eb631893aca983022c70254bf821e052aa55c661295552f625d8d7aa9770b8ca5cc305296f0ca43f794b5a0964a321f6c4f307da1d12a59c003035506b60d690cd035601a425154b180ee01e459c54af9bd206e471e54ad887a0372a55c0c7044952a68349061285f03cca1747ab8f561b02422c519063e2112a3dd47b19cd529e16b8274a94b0b8c3a147678e161d9aa51c2710419528631a9258a93f3a1c0678ebea93b027c09c549ba3b204e2970c6e125c148ce10c87568c47188c91954998b3e1c6287fc66f21fd525e31b820ea2d702f4331916aa92b112c6aa5493902a4f52a48c6dd0ecd523e83c810ca91b0c7433782330b4e4f8aa45d1d92705512604f8212908b2114a2493e2a91330bc0c38ccea90f0c7ca42c519256a21149f154838c66444aa40c637041951fe1709382a8fb075c9df547b96c6061c623528d8a1a4a32a3ccb6125022c9aa3bcae12706357a959c31b03be19ac95993e3234e42b220dc4df09ce106aa3ac5df0d2d4e060ef831d0cd64e04a1285a7215951ce5af92ed168151c63a290a1248551be826879b09ee490c3a2809f0bfe489aa36c4dd258951ae31b9150a8d3078c16c5467a8520372a32cb73277229c2a2cd4591731518e0ea820c84330b2410c827ea8c30924835543f89ee0bbca2f813c8c2f032ca1f458fa23e1fb49eb441fa3f6052a047c0c7060e075c17684f70152212c9dc87990f3e1f243f087890f8608741118243048a035c0fc81f30b1e063c32d841f0c2e009404792d0a8bf4284830545d8f861e7aa2dc0bf206551669dc8a96a8af2a5c9c18cc2a8ab29c49c18c26a8a70bdc31881770425514627f84e8a89f033481952dd83ae4b749dc544d902e4f529ebc4f30c364f5aa25c5f1041921160d9884500ca40ca8e0c5392381512690a884500d2052aa23c1170265511604f9242a887088c3e587f527391dfe11e877ea41b0b5c168920ca883110c06e53ed87ae4fb41ec543f8192007aa1ec24b0d651dbe3b79118a8770c04194543989e613dc55f54378492007aa1ac66d0cde0c74a19c2f720d642341258554a863175434f52dda5ba1e62a17c6b504e950b63ca8134a7b71c249ed542b9ee2000c01d90d307b150a63bd87f6a84f00fc13a54258466506411b542387c20f8c0f4542180820f6a906d08d241a0b62a0fc0c71801507603291a6a83706140df541980ca06c2a0bc2bb02de074aa0ac5dd0d39504e12582d8a8230cf419f83d0a81f2b2c9c18d4aa81b))) (q (q (ReplayFast.packedGroup 6 0xab415782a10176522402091130816452c8e3935507aa13343c888811f4d452e15682af01c201a4a138273291235ec05d82f92226102c464804111f61b3c36382710542452c11a81412a0d452e89e909d26ee52bc1ea8b65164e13343c894b10dc238ca464c069284e0a8415680e111f60c3c17c9165119254ac3a648c980d223ec18782ad05424594a1382af01c235e43678d7b124e16e446493551f6d23268a58069055a509c15082af01c223ec1879165124e099c3678271119244f4a57514b80d2509c15082ad055e03846bc88fb061e45946bd89270b720be413391a10d9e1b1c041806122963edc2cb88c8924f2bf452180a91d0d232647d830f055a0abc03482a122ca09cc11a81410196020ca02952d25f202fc47d830f01c20be4846942700d2548430b84eb09fa249c4649479109554b63898d7f1c0a348c6e05405a80a53bc6da552b89fa48fca5e5521829241e430b54bd88be39fca3cc44308763572a2fc019001602daa13c0e105f2520c0348d3d817648fc7434d1d80f20372440c4431a79200e5538d1d17491e46a5e8d32884b41f49ce426589a211fa06bc0df084a035a070c0e10542053a114c4231f490386070814e82070b8c182850d064e40ec93a40e1865e0ab447d822905ae099413382631102532c1188141019601a412a8fbd1dda3d547b98f2b005e054c2b4805701c2541ca4480831d0e00ec91f8f9907ce0cd41a687fd100600043c880a1020522061568069110252aca8e8e8729123812440c2ad055e01a45e1947900ee5482114d45f24a623ec197833105b2146488a822b20660de42cf8229211a4e4c8d082ad00d22204a13949f1c0a4fd48f791c3007209d2440c06904e209cc321917f107a11bc2488f731d7e3e947aa8eed1f723e647da80530b2a00bc2b2837f1101517e19882ad055e0cbc47d80691786517ca138e870152534ca905427a2ca00f4a1355219c0a522474380a91595517e0348bc30d6a517ca908fbe9a7b10f469e46438aea190a820c2e32081219603b8864aa53057c0ae82328343068411a4d1da76a3472a93c6eb0eb9425e3298443212d53462a18642823f047c08c801e850f0614143547996ca290ca3c94d1277154962ed8460a8bf548ca2f8ce71b4a1b846d4552395c22a5c3708ae4a663548c11b5165a2ca02dc00681e52662548e11885a3036153be5ec80a915c153a617c92d4a47f458452d80ab176d025e04b923ea9a701dc5215489a37a00d400680b6a41301dc57e4dc180ee2c9a6c9d4ef1b82033c0698e7e91f7053c47d82f9065e423403482ad054230bca748845017a364ca89948900ee290c59394d3241217fc3a5551389fa444c3138a14a9d301a415688fb185e0be4a8981d72a4601dc5218b6529d21f243a05523aa260ab419782a105f2522427e91130e9a189c13382d903d2001400680831c09522605d916129122d2a8b0c0a922c152266da93f7291239d2a89c2ad05420abc5ee8bd917322bf46c986e1030e01dc9fb9522a97f02fca5f550f821e516aa85d3f5010953ae19587ef28f7412c94053f98f364c4a904c31f04ce0b6490485f903d200140068097010653ac0c38b4a9b272dcc5cc93f915f923ee034814f06220ab415782a11b26542ca89947b11f62a5c59380a900ee3a1c702950f237923ee0aa8187148623ec047550b94e2300458580a900ee3a1c702950b2379548e6f582971c05544e18895131ee5548635385ed0da1364e1888b7317322bf46c993f8a4ef1b8c93b4827904e11ea971c46909d1051618c92e281db0514076551f8616031c330850d08760f743e753c3848e4f0a9e9c43b27a5547603b8b62a847508c16c4ebb9d7607c475954d385d602a40eb94d32a3751740fc551994e2545e82b8ae4a5a30c1419441918322063c968551580ee04da919c30720961f6491987e0aa13017404155038a2e052aa80c50910da209421784d908fd419683290608e830c2c0638740a9f70c1c11154f98a2e048c0a554f1860e0c2c67454e98f7e1e6417580a929a607e42ff9112a9cb10ec42554d385d6503a2d3c5a70e21534681a8894a8bf517c9dc54c781525392a32cc4714e2517ca3254ab97b602a4571547395ca02a45ee46238cc6188a0fbc0a90f3e1f0c0fb53798a3241e29a9c43b018e036a034c069029d40be81780dea2bf46f401a94d09edb10ec9474ec38a1a4a1250bc05d00c208c250ad253017a14642cf948e80d30ab4034830f20e62d2c18782a1142a3b0c2d18a169d87077c11880cb237a531250ac1df061e2854119406980d22d2a667c30725c101a68af832f00d20bdc8468ccf24a602f42cf91a5286a0bdc3a594731d861b1c0f19352999f457c33a82f700d24e148af82a1199e4bc40d593f7001a000c05c845f29e13b0e17b93850e9638061389152999f0cbc17b8069270a457c15081eb04aa4de4a438c2f00ee380476180031eda333a700d5011c0233a432a8ce29d87020c02e950919c6117c76154a39c0a3dcc0db8f54a90f0bdc13194f8a6f301a417b9385054207ac12a874b28e630bc13881e1041e454c01a8003019a4de4a81941ea2bf0a84157806905ee095431a9483286a1d2ca3986c704e2057c0f081e3041e454c01a800b00061554a7d81ab03d6457c2cb909d019a4deca0f9503290d457e31a924722be1a6aa39c2f72946) (ReplayFast.packedGroup 6 0x110c21447258cfa1c923c5c78b06554b6e309944d0f3d4ade19e834128be4c8a91dd07d0271258627e89609d0b115463ec5e10d3d109e213814e98cf319c8448c9c94234adc1184427884e2b2a306ccc3093713d49ea4427811e0bd45089483017603049c980a905d60c3c034860d163231f465182b3054e4d0c27a8c9f18b61e643cf86e10612412c3c488171d0a1c4c28b850d27aa4f4c3ae85ff017e109c3a5814b093639f2306c0a90c19284604780c1142202ec05494bca12b42dc09c4a1185ea0c3c846951300d2284484a8b1919460c248b0c2a718b5425605482eb05ea444c2ff82c72a9e07e2508c2f501520bac03484fd0e9a1ad45088b6519460a9c674823f01fa309ea13813894230bd488985ff00d2284484b8c9c942302a4175954d05ea13f43a686b5222617fc05482eb0f3e1e743e187d503f20b2499e496385ea1d324b0c6390d921d223b3c3190ecd1efe00180cc818303040a7421f862e53e2060cbc3011e0bd40608311211a544c05d923f017a494c2cf851900d2087c331948f09d61efc5428bf318fa031ca7247bf9596183603482c4843f023c17a80c106224234a89923f017a1934034860d05ca087c6219455184e1e7c321c6130896425210fc069011e0bd40608311211a544c91f860d05ca494c36e80bd0c9a075c4b08a4315be087c15392db152e1efc11f83070f921f64321828092c301a417a923f0c1a1e3e05d82c48c1b2a1464e8bf3142231f41758603a5b651749a140c19786023c17a80690182520c8b080bb0c06290c5428a7115ca0b940eb830b05660a9c54b9523047e3a1491d85ff0e961a9c99387108c07023c17a80c1290602ec0348c8900d24584162c0fd04f7042472840c181825462121c7d50f1d087e2ff861322262afa060c08f05ea01a417580a901822c645858b5f03ae03f409c879f0f8607e42ff861322262d02060c0a900d20a9c06082c517e50306a2d80a905d601a40eb82b3058a25844b18c9d1946316c64f8655199e09ec44788930c1a180c3cd87810f9604e412282430446087c07d80c10321284e5098ce4a8b753c460083091891284e07e823f0f8b1e8409c427b83ae02a417581f904f61f142679035262528462ff8613222631f23dbc05b0f6e15f2424c6af2a55023e047814e907f0c049ce46858456025a047c08f15c652ac0348ca1058b03f41624643821e516c11142c59d0e212477641efaa96551a047c08f03dd040618486eb22aa49e207cc0f902021dc2047c069054e190ca58864305660a9c342883f011e29c454b80c7060e08fc0eb82ed017a193492a408f8d0a02f432693b90f3a1f543cc87c905da023c35e80fd04be0b24162823f1802507c111408f99ca2844509808f188920fe15982a70d0a5194a7881d72a2e0bb49dc87990f461f84444823f21023392321c2b3054e190c342c06914b62e645c38bd905ce551c07e823f0d7a509a321c83f017a494c9c9864d0cda1b74aa9868515c22b7c35e86111f7a190c7dc4685a7721e8c44484f721664ee43cf885f0f861e243cc87d901520bb46728da1047e1844221953103f21a1406f8163058e16b4038827f030a074a41fc069107e2a146518c9f18b64ee4a3d8798907f0bb441f952315ca2a5caa18ae09b4f33a46d39521847e1af499ec0fd04bd20fe9dc87a3111242046bd41ef96c6290c27b8afd26261e6c3f881ef06562cba0f7cb63148613dc57e93130f4622243cf87c30f321f64054806916320c4499e8b272a420ae411f953103de2d94929939326121b745af8b55107e045c163828083df2c64593823f14862bf417384f706121f840f78744a67b01a458c8a4309ee4c4c3d1888905524cf2ab0c1df2116557e106955d807e556e2b98180aab30594aabce870db63d52973c61125cd555627b93dd1b41089607e9262844308941638220aaa701a45428b87276a327212ec25d15bd55462b9820eaa9f1f1481a954d81fa04e2aa5c7a311124202a32cc450d7a5192aa4c4f7188a4f769ee9080a67b42045b0507fa67a41fa0f9c0a90f3e1f0c0f982c92a61551e27b9288a13f0bbc27b879b209a427aaa2c5ff2549550e18495418d7a4a04a9fc23f111e22443e987dd0eee097c140812b0e4d54f601b8104aa774a243ce87a30faa222412d874502c617fc10655399c964284976553785de13dc3cc887d213f490c84f8744aa6b0c24956553395c6339c5ed94ab047e0b9c0b280fd2a5e04e2a98c2e92a624ee2a2cc0a927721e7c3c484430c3107de0348c5b152e338c5cc94590c2205940fb553181fa54be3ce87d504b554b68e18037001e0412a95c00704a554860348b1915fa2c2c5b18b27148608fc0eb82ed27720c1c3d054b1994225844b18a8518b62fcc0478b86a8e70b8c832d0650645509e85b825ea80b316c54b906109ee4f76443903525114d56003800f01054b2622592c8a45b0844106803f2459459600b80090171452e2218bd69cff1b741404aa7974a02a45534d3d860a4ab2493c66d27b923ee82592cc8cdf19bc9f148c984ce46823c8c0ad1d0d038616f81f880d3053c47d830f01c20be48468069284e1e44a89845f28f202ec91f8e7e8f2301a407082f90f221d3427e8d3c8f2301a4a1382ad055e03846bc86cf0f2235ec49385b91d0e3edca39913d0ca63eea3c8c0e105f21b3c4648069284e)) (q (ReplayFast.packedGroup 6 0x1e7c40b93d50bfe50123aec1df06260bcc153908d0eba0b623d0c08f0432030418982f3159601a464481df05b208f4941475d993e077ca4680bd24a619b4357855504a642a40b98015000e02e41054219843203040478b4b159601a464482f3054e21149c2806921621e743ea87a10eba30ba3d0c2e705e60a9c1599253270a18d43d0874b03c21ad43538d630dae058c2eb820f26be074a3aec2f3270a42c415382b30eba0c1c43e8a0f110528563148a14941f08fc18392530dba1e643cf87d90f120a040879033017e352c0559386910708fc17382f3062642349298519270a283c6ae80fd27061e643ce87d90faa49dc12f8d8d0d6a1c043a5863b23b921f61738d5f28ee02ac3cf878926a51d7617394571986338c3cf80ab08961e24a0f80da843308645218b6309ee01a458c82e716160304189808f05e61d745938307289a2d8435e908110fa220c44387d5206a5114851544d847e0c4c984925316aa1b74944811729d91d76060821914862d8c27b806916324f343ae42198182023c15382191595428e183823f0fc2075485154478bfe083a938c30724e1358e07e82608f43146488a866324a6199c1798313211a0b646b18c9f0c6242da10cc06919120acc10c87a11af9509e259944684870b9c121540781fa0b9c9a1c24304b542de28c92530d5e4772672d0b725111e8627b82f306264d0c0ea81ef05ce31146729289060e08fc3d0534389ee082c919c2d902c608f4509c2e701fa54bc9444219813e4d0c3ce87a30faa22246be809f246608640ea90811425086618982f301fa0862919c2e7188a54846004a1385ce33941838a129ac7423416c820d193e1abc0b9855499470bbca9c4c27807a0412597c0b50415086616c823d04310306060814e8c1b1ac4234825281831834060808f16ca0bcc1878b2f00d2328c57282e703be0b6411e80fd184e358c27a80ab27061e7c3ce88170faa096c0b193ab19d317fc9ea4c2785ce18fc84282110d6a027c6134b2f80d2328c6d482f315ca077c07e82a7246633a2306c0c10c1a2cbc0348b1914860b9c04781df289a501c07e9426a89b0bec31f922d2109509e18d82fb03be0b6411e82e70f3e1e7440b87d504be096c35a8163210a08341058b410bfe027c24d540f8c6a5016916874a965f18345b1940500d22c6452184f705ce2cbc1828c48a80b18345218b6309ee01a458c80c10eba023c1798a4309ee01a458c82e703be03f4944879d0f461f5444493590bfe08340b182a9164e08fc12d53dd833a0c54856503f860a40fa9e9c46b0d654a167028e8701aa3eaa306c60d029d45867158da19e0e04a479d4ccf84a20b6264fc551003a094a5ccc015000e02e2508c0150171183604782f301820c3c0ef80690c1a2a141598ae1054e2a5ca918309047e222c57182d9193e2b7c6678abf08961434a9a865307ba224494287dd017e2842445c30905d25502306c0691912023c0608b9905e60c3c0ef82d9054e333c11e82b305ce1834a3b954d28ae1b8404f830901fa4a2410584cf02c61d64445825a8c1b01a404780c117320bcc18781df05b2327c1538ccf047a0acc3064c9f85e60acc31a8c9e8c1b1e6482582f30c1a0c2428695350eb21b846d0460d8f3a1f543cf881705ce330c05580fd04b6058c9d585ff0c19327e9d5874b02e61aac36b4b9980d22e6465091610566327a8b0c2f32a6e412c9409160a6870b9caa652e1847e03f412d4b9985e6077c15982a7173208fc941c0fd043235f25cccb9919c948ce11f8218a2970b7496850b185ce503a834c50b2a4d3ab6170948a9caf178434b4da785d24bb2624d1d925112f6610881e30cf103060a780c116951d769ee8b608183109c04782f301820acc153945b17b229c45729523018e1984286875d11261de46219385157d310e1ee843b085d2f6604782a70622030415981eb05ce369c5ec8c4919d2358c11f80fd018e4e0c27a80ab07ba10ec3cf879d0f12205c3ea80d907e6096c03c921e97b30bcc1738e5718023114a2a823f01fa2f643ce8c430faa18d412f86b50e95395e17382f300d2395c31a92f50e9613ac35a8109264e03f4944879d0faa097c130823d047e058ca3482d9283e454c33c81e10cc21efc7564e578cea51e422f94c92011369e0478ccf85e64e123e8c171016a083a060c0c1084f01a46444101822e040210cc2e709ee54ea060c2a70566516c0608ae314e22b9454b8ae12a460ba435e823f2a7e1d642678743246621f2060c08f054e516c15982e7084e030410c8b99199e08fc6d387990fa221f49c190811ac218dc07e81392506096a10ccda5188a13dc94494b50f31030621382e728b601a433a8e5701822e64667888f112208fc37087810fba08647dd4e57988a368432a8fba884f03f42134da78dc248ca667d549188d2e660f78ce6884f0b9c6d48da7216e41a2060c2e728b60304aaa954909ee1af4859940511064b843ea8da6818336a46238ce7199e368a047c427011e03045cc8069029e24945c38a5b05ea4e4ca89914b247e02ec22f80fd0212395a5cccb99029d2f7631987489733109c0478afd054e0bd41598b9897b31434370830905ce423c447953f0f361ad494484eb0e992e660348b8714b603f45cc9483247e02ec13d4b9997322f745ec86e117ae194c7df90b11f751ede19b87b6a647) (q (ReplayFast.packedGroup 6 0x3ff2a91c35d070a548a8a4c5952291548e7e8837f1fcd138e2718532a71f141c9c75521811638d2a8ec2f50e95502e17b816f2815546627b851d217a4182a8bc23f02014afe1718611257e4e72a89c43f0ca640aca7cc68729e3217c41d54ef89721492a76c2f52905539e190927ca9cb166c1b85465a23a4b4294ad465252912b628184ad0a415366173813ca8f70c2c9c84285a8f60e6c1c78f90827713d409d404f809e0a125d3c2e1174d200e17d8802a87313bca1c528d86164a3299cc2e726714f4e12893d28f070c1c3c150d189de43425fbc30917ed476617091d8a20b141c8828520980b0c1418183011809534e25b8b34a997382c1c98e2ca99312e42578bd0a97b0bb43a154b5802a041aa58c4ef09e2236a5d3c2eb174d47668ec813ea95715ec1ad548fa142447aa42cbe71c96298a9c2c41127090a7614e849ca8f73e5c1c18f9ea8f31b340bb8580a89b511c705944d1c5951de6fe8df5070237da3a8c2f90ea14e3e9c78522a8cf1494a32d11d0655517e0748106a8ab056ca2a545da4820f52a2dc30510f52e9e1778ba6a8b30e6c7e5484b89e2212aa2bc2e1027d511ea238fd307063fa2a2ac15f041951361c08e18a88f0e3c1cd8fc2a88b0b8c96854378af21922a0fc57106b1346637086eb1a315026182903ca80b12bc6ba540189e213b455d53ff8dc22a529c8c50727214fc65a38b43208e2c82124c24927e14d4629e9350a7fb18b4319835aa7e3092ca7353478a724d1a9f7c2f728114fb627784f115a14f963cd9388a7bf3f7c7fd838f1c454e1e2bb8352a70b15dca00535985a60b3413a426984d24f928fac24723e94b9e16b82d104e94b0e2b9856f22a6083c106803d294d4a8625c84b71a6d49f628d814ea47f02ac52850b7a11a50dc16c507f8a8a14e4368503d85c64b0a7a8ce8103e23d42741c307254137fe27784ed1aa1376e7928dfb02523b8a6d1c8190a4935f625784b91ae5348625c872899c7519c1954c9f801a4ffa64ec5510a8e1c52212c42527112f5e182903d25511b6e2a8853f0dad07ce18f81f28c0702bc309860281d703ac0a54047808e4b9436d8416978705947aa4b7385de1e6c826924326b2027ca23428985b20a241184b5f9afa1af46444adf854e0ab412941838af2060a075c0eb05b12a9e2638fb491031a0c7d54849863e4f3498481268f7f0b7483f4427818207da14dc299056d03ae14d80ea84bb0c0483f40e7806a4542047c08f029d025e00287be811f039c12e8313012e0bcc04781b500d2494c05e82b9051a109ca34936481cf0974189809705e6023c0da806905524c2492980bd211a1bd43998731154e21249b281df29960b641188c9f03ee03ac065887101ce4d5486993ed00ee11844408dcd1c4604ac6ed48498a7651a44248180954f025c179825d0626494c39886f5211a4c24154808f036a01a455381df041a082ca6582d90462327c0fb90b7000e18f48a84aa784ba02f41798313036a5214a5793f526aa535ca6c903294b741e49fe84e8900718ec3edc6c90e95025e04b814e83e74234a8940eb81d607da04bc1f305ea0974189908d2a2602ec91f925300d2023c0da9269012e0ae4738872f1d06042464482591ca1025e05e92530626109c04b41f78d5e094a0f9d4cd03e6200c69041f380d2023c0f981f7170e3284a2c8a8483ef023c0da825d24a60cc40348313017a07dc21382b903e601dc9738bc301fa296a213c28d05320b64115903283ef01a404781f30662097405e92530b3e1b74189809703ee316c5c38ca117e6184403b8aa683ef023ca0281f7047e109c18392a10fb61e6c671954714b5109e0478a71084e2dca553c1b5030e46946ff4097851a0a6416c8097206507ce04781b51b462b7c64e8bd7154e2d7c17781f2985f14340638c2ea2df061c9f792a0a0a749f43944d7fa0a60882213c16522dd09766bf825d084d48260dd8f729b830b74844425d84ba053a6bcc0ab205e4e0a12ec25d1b8235e45b093f09b8335e412e82f3270e01a4047938503be0c3c84682d91b820ae412682891ee642b411890a50192032ca3793f1227a007c7db80b50376082c01c8e049b830bcc03482a924125474a698dc1213e223ca9a520998ce2f0a834c30920d1319e07e8aca974b1c34251425d80d209741908ba5170e0b7c6334ba5a70e097403482dd21122f5c5af955701522b7a5afcb5f02ca2f5a553d3df1b4509762138ba5270e01a40478aa7270e097452d8069241203f45e1ce052a5a3bb212ec08f00d20594a0f808f02ca01a4aab94ef295602a412e4ba5a70e01a40478bc3154f2e94553955897872f0c9c38d79011e01a40b292e7283f0bd47aa9269a4d24b943a552e7811e059403482a925ce5016a99808ea70f06d404753858cea53247dd533b860a0cac3f7929da0964ab2941c2e3253947761718744a1631bc4233849ca1471ad439e4d638de21bec9674d5d897604da671c1d705ca1e02617c6611885095e2a2848a83eb1f043c0825703e92d8617d9384965f4f149444b27a8764cec1414b1982e22cba50ac2fb05b1283e0b9820e910715ec36b487d8fc2058ca3147a1841617c42bc86408b5f16bc344475d81320f9210cc31f211a28543a740c1802a003c066408f829e0304047806905e608640ef87a1270a1d745218b1916820b9c27a80ab2706) (ReplayFast.packedGroup 6 0x45c28f939baa0220d29bdc2e325d94c6698c9288a6a706bcaa7494780522342454c8a90052251a9a6c38f1c114b6696c8326a56f4f9441b528796c24ada89ec2fb0e9d06bea7381ae944f235c0148a269b470c7c9844c9d91524ce449a499f8c9a10ba49bd287106d06be64e899f0a32151c29f833f003a004c005833d003244549c99253019a06bc81991ef1092368c0ee913d07ae23b449b80c726f53ece0569352993b32744cf49af83ba26ba64ec331062600742a882b3054e2b7c16c8c9d0cd60ab428d934d002600640668fb2993b0c4c88a87610a2a32729abc0c718853ece9bc92532066327424881dd135e13fc2f08fb2a69b153400c939303d21b6e36d912aa65f147c96bd0bf267147a60b2823f142546be07e8132a2b313c427688baa2830cbc16c512b85f618d43a5510f8bba4d3283ec43925ad3e8631a92f49e9f4abc3954da3803a004c14c91ae827b41f409e4cb39fa20fbc74e49f185c650ea4f4c5dd0d3d274685f8524937751949cd49b5805227c24a9c9f10052230248acc4310da1e6247ec4490a4523be0878129029602fc06c4349a2061472199c8ef066650441a484fb23fd23c61709088916f13ec320c5110a650d2645b81dd11e25044288853309f2153429f864113e223f41a488ba91fb110c8ac485da926217245bc8f1116e0774a08854d0a8e19c447e89d1146210e488748fda8220d242a685470ce223f447048f183ba23c245bc1dd116e26d450f932f11a122de0ee94110a9a151c33888b711fa28c499788e091fb110c88748f1943e0d2446848efa82207748ff84fb116f26ec01488b68e431c847ce48a78a1e127a44ccfa11e9e07c473e4807861e4502400c37f07163f6a3f5cf9f072e3e421f6c4fb0a1e14ca0eec1dd07d91dce1c08f948edf368c44346a5a88e0e341d183991f89194628a84e88a570dfc1c58e0c87db0cf419f952687d30e5c70d4341a49a229a07cc451143d00a607c802906ca0cfc1a0833d0686548c03dc52f0a5613a2014c0f9067e0cf403d80290952548a014c0f9067e0fa4014839506fa0774710402987d201ec1f6802913b916be1c18e2a8acf0e6c6594029836a0cf429288370f364134ab38c0f248641849ad8029013e159c2ff8417069a201c3b981691ec2551c4a9816f277224521f4c07b067a3f4419f833d1f9203e41bd833d07120fa470a43ed81f20dec009800b011201ec07c83ed1c560cfc2d7837d1c4116be19e8e1487db01ec07c833f067a16bc1f688370ca214941ca83891f9119461cc91e887db03e419e879b209a0fb4921935b013e17fc20b807d11dd16be07c807d11f90fb619e83ed2ace3f4225ac2f702de529c83d44aba9fa303a0eec37b07d101ee03d89dc810f523c9c4407b8866077441b879b209a303c921906126b603cc04f86b50bfe4ee448e807b11e2502c255407b886616bc0ee88370f36490c826935b181e0cf483093b90ac200a41f380f906f6151c29f833f0026002c0da807b010e3854710834d0702200471e88570bce44ac33d91b11c8512ae99c895a83bb03e427b85250a4612a425a84ab0a02141c4f489d903ba27e22d7c0f906f6116a1f4c0130016021207cc0f9069227721b2c5290a5a41e21a4c00b003226bc99780b907d2270c1a480ab08b23a721a4cca313c50cce19f801300160cf422c83d307a2178404141dd867e0d0c9ab40f987d213dc19695651386555c1f489af06660cf441a8837107621043e4886d0f3641343c4885f181e490c830935b01e6027c1a486b50ace17fc3fe8807082e226422a89e3276a18040508505123a16bc07c86b90d4a256ca0588f103ba031c32b822101ba06ec34441dd923a0bbc49e81dd2a5a41b43f5899f060225ea07cc5670ede210c07c8651018a0d9421845af93c6226419986b7108619442d75565aaae559441b95678f36413492183ef26b555961f484f70659558e25c8a1aaab3135c291526f815649baaabc33d1f3150462979410aaab03cc607532f88a64cba1f4c44107d22772aa9c5050a410fa6005801908664cbc05c833d138602ac1f48e90a65f13e4997554f88a2278aaa5c4b9095e28021f6c2ef0f3641341f69242aa9310dc21f89c887d30fac1f49470a9fb42849ad532f86820cf49978415284317fc04f9470a82314ac83c51e9867e0cf41cf838d1f813ece22a94109e4b00d4a1047219f6611e479245bd90f20e4c2de434b8b0e0e5c2ae872106950a3e14791e8a8ef03f451f513d8bd253f489e4285850a51da926c2ed0c2213bc3a243498ac60d224b1c4fb12c51ef617787bd26b5219e02d86a32332219c36050b5878e022a4c9d18d216a264a2e2c06101050d26016834884df01642e24043808609ba895c59724991ede0aa87b68f7317bc33e861e83370554351827d0a6e1ee40cd49938e4644aa1a4c3ef0691262e2ac867d0b7d260e4c989830dbe262aaa1c48f24b955062bf8453248154fe0e5808aaa77016c0cb553980760d52a9bc45701763a1a223c4470c1e4342a99c5970b46074a2e1c58b0b85065e2c58196aa63195443d552f85da1844868552d85e6427a96ac2f909f64b52a95c3130ec505b6017856902d941ae17b906b28d219caa93d5272a563882a91d5231fce3f241c88feaaa573f241cc8feaaa4f549c71a83831fad549e1bf838d1c29548ea918fd706fa))))) (q (q (q (ReplayFast.packedGroup 6 0x270e28884fb0ec604343b24199804a06dc0269361033107fe0ff820505b126d63a684dd0ec6423443849afa78a4c4a086c59f0e9e17c408646f98df245da4d4c0fd278a04e24d0c06706e5265e2f885a10aa9263e26285dd0e7926162ef869c930715742c2867d07de48ba4bdc71523ea1c3a2f9c5f3012a0f92005c00b27dd25d600590b6823f002c08f496f8016358a493c00b124d185e005861692db002ca194969801648324b2c00b22d5256e00593da92a7002c9cc4871801621c24a1c00b269d24f600592ce926b002c9d346f380161bca498c00b266d2476005932a920b002c9a048f780164ca2252c00b094923b6005914e91d3002c8a24833801620ca086c00b021915560058554803f002c00f48e5a1ca150c1f245af89de141c2d748e1808a507a0e4c59d0392535246dc5052741235e02f91b8832f086c029819691a313dc8ec48af8b4608b433c48ab80760d62454c063237121d601d9132865b110419646db80160844106809121c516f643a8f608a8f51dc58a453f969612bc5a44501860a4e72199c2e12875002e005833288ef1144a334343a23a00a2005c51b0016053a19fc5110ebd06c62ae85bc835f19f4868402985c24b4200cc3190ec9002e00c800b0027146488a400b93f2002c28081b100522d8451388ab002500a60d7850111a200a45b08a1e836306c40d789e2836306bc0a689dd0032117c8884013829a277422894b112f60cf4454400b829a27740d781b100161c6c280833f11a2558c511801309e251ec823894320da261219fc14d13ba27640d7954f067e13c447094ef2206423a19fc14d13ba27640d7954f0a4620d4825909113f106c600c80bc801705344ee800b035e006436e93e30e3612e419f82a108ee22bc28b907909fa24f4aa48525106a412c49881b113f10cfe0a689dd00261144a778835106e412c3cd833f193a00740d888e0867f24d44b681b18a0e4b1a00ec4b91141004e0a689dd035e234451189650a0e4e82005c6dd0e3606bc280814d13ba006486b81df03ba4f8caa7800b0a02077c00c90d7061e0bcc0a689dd27ba22bc00e82d8801702fc0a689dd0a020bcc2a3853f067e004c0058343036205240a082a1094e0604aa5820b0aa3027c98b433d861654c200ec01d00161544129907b271618fc8a841dd861e42b20d7c6db0566004c00580830a8e1b6c15488ab21b205344ee81af0a7e0abc0c094a30026002c041890511d22394a8b88f711ae0cf40ee88ec91af130c88748ab8a020aa400c8547061e077c15994248db705344ee81af0db6235c51388af12f612e42838521106e413422088ab11b622841508968915700a485982a11155235e0a694b113b9230628388fc86930d2493948af944e52c44bd84b9208e22bc014898e8db71404005863529da547436d82f31c011406460814d13ba13c428088370f364c4c48e4501829a277446b84330032148c292850109524454502433d867a23b20eec73b03b9251e9fc88369263288c50d92731309235e7d5814d0882277245dc30b0cc2031c76145af8eea1d122a6c3870742381a23bc931130628b43758a0086cb0f3c264401980320cce4ee83650665006622080191f5503e67e885af1fcd00662828019035e03e423b89d50a9a456445d88370f3626a4a3f88e0917710cc29147e3a6fe10a223bc5070a9a03e48ac84330c9a516c43d8523132e0c2441a883712de412c436875507ba10bc21487e3017e11dc10f89a08a9b153407c80190d1e45643488433035e193415088bb0a0e21ec29182bf061220dc4ba879b270622ba45dc2a10a8e004c005897b055a54744828083036209c4a5748b3861221ea2a6c8c10a9a256a450c9d12671153607c801922b210cc0d7854d26721e8c4208a050a451536254834111c225b4282932e87a7059473843418a0e4cba19ec33f067a0a1207cc019250e254a00cca0d13ba51bc9a9801928de0f4c254864d141a27742928837209a4de407c84fd068226d446d4341928e00a41a040f98a4a20dc3cd891d01f24e244e140f991a226bc468861311750066a3783d30a9a151c00580190ce603e45b080b920e60d940a740f99cd20f4c51888db28de0f4c25480f909de141446b851d106e20ec420904d10be1fe485988ab065622cca3780f911ae27243269083055a2282734c3d306ca51bc2a685470ce639a400c800b0172053c839c1df063a14fc00e800b0aa20bcc10582d915be41cc0c04e6996c226d2518c36513b927261e984a90a9a151c4688a0d13ba13c40148a1f05f619cc282851f106e20545b081df11a2002c00c80b9139202ac9ea85ff042128361b283d2935f53e4292493193061b843718a0c8b87170c426819487a70ccc0a788c1135e0f4c19989dd0a9a151c0148a310ce651bc98e893105e64de42048407211528c64d784fd26f251ba502c33313ba276628389f88c070bac30149af8666117c1e9497b946200a447043d3866627742a3853f067e0cf4a3780f9135e0f4c1e881d10bc9231e309933e81f306bc28d801d00260c7c9bc93cd2612212407c84fd08be006400580b91182278c22889d9118e045c4bd48c79cd202ac4e140f9835e0c7c9bc84eb24fa4f3428c91152612007400988492a561b740a580bf118e00a44c78a0501f202fc32693e4918f193446888c7115e10fc9f2c503095e) (ReplayFast.packedGroup 6 0x240af8011002e4f1c49982f712e9179646e85410012006c2a985e50da60414492922f1e2517960a8850f273e22f417080090036233408388e306561fbc3f8904b13ea4b34267879b0bca04fa46ec1510642002400d870b056e233408388e312cd23362a085530da1179605480ab122105460a888bd13da237449485e505ee239a2f2c8bd02a227b446e88cd06561fc43cd92430a9215040ae80090022056c2a785e5010652bc44f48cd8a92154c47d9253119a1c52481d3b120dd239e8b28925287d238e0b0815b239923760a8831f0aa6443c2a0854902c2002c2888145117a27b40048011002e02dc2a788e301060c0446e88e7015239c2471c00909ee00442a78083206e23760ae815b2946238a432c0791ba91c5e69e928d128105460a8910f0a92154c38b82a50e311c5e0a8910f003600441528127117a219417b88dd131a280c51786eb0e2d237688789f511370c14481486582a2443c158801b00220a9409388bd11ba002400880831136242c4c688651201242e18282e109ee0c9c3f7904b24f240dc485489b945e264444d8932924324bc21289cc92070b840b0815b09ee4194a1789e291bb054488782a5117a280c4bf8921113713dc180903682a322f41708151129223741828903113628944fe850b13aa00a43de90650fde1584825875b259a17bc37486e527c1240e46e830512062814501490391ba0c14170816102b613dc506906513c61ad435e80f312ba09d417b89af124123762a985490e1e28bc5048a2909ee057c0ad93c71266240c3cd904d24864d6c859809f0bfe23744b5490385c205740b087930fe20c9c17f829f021e07bc259813512d601dc1518902929322f4170816102b62524517899114520c0419990650fe21ad435e879b12d6303c079827505ee4ee44994949860a00a43f7904b12924aa4940897e929327f493c8986921314449cf48fb8a224c1a46ec2f70425234e17193cf0e8512b685e84ac915b12e4823484989fa2f7241fc4ef0a411d5e39992528a9f051c94382b11091051e3ab88d31212051c13589e501e615242a989290e22153c16f883f115a0cac054923a907f0b7c135892901e620fc3f8879b1a462374451c0a90271153e48588a312660c0417086e1064e278c3f784cf11f5051e4f2875712ee3bc446982f9211a05840ad82750d6a153c484815d0e4e1b743708929028e0c6c0a18eb1018e2522393c727255e0caa778c90912cf24649e289668a9f24244698757250e12a40a7891906561fc43cd896705f2153a4b3c8bd277227b24abc5490a820574004801102b6259a2a7c9570a26153c2a485410036154c0b0815b002e09d449486d10e2213ec3a7908d0a66050c86883e50c8a13a477884a308d943462a4854102ba0024008815b21a2114c4b3c0850bc6074a4abc009002e02da494c31f21192426943899a91a71d5c94382b68eaf0a8c3ab88d2920f1af47de48d3a50e252c48680090036005c05b88b1020a02a488847578546234c3ab8909120d24968a789569213002400b80b71d0e02a445e490792120b7418b890706060c8c3f7904b02ba0584466893326022484091829f0dba4b342678c4911452336008801724a60a64a2747578546234c18b815d02be05849308233017e0504326829f0dba1d5c385866b119a2484494844309664a547d58fb50a622492466c009002e0cac3fa8789016e3a1c054800900360414466950528811d5e4b3832b0fde412c3ab830512d6237475ec2df1d791d5e16f875712d6237475ec0a91351259e4998305065640ec3ab48d38546234a495c4ef06561fdc40c832c91a7259c004801b002e02dc49588d3020a4442758ceb51d7a09f475852878622057c0b0833105b139c60ae815b1cea36d40db8e70a45f27b48b2d16512ad48360ad8f54a2d70e4c91751658d7a27928acc2f30012057c0ad801729e651528a7c0fd1179443e0a688489dfb1164a0a484992ae2124887899b1b463bf28a2c7f100513bf64f688bd13aa27d2778c549002211648724849a21e21244f64dcd810a074a424c8bd12ae006c0048105133627544fa84f725121e6c3f8801100364f3492988491b9a27c44bf4dcd81fa1524008873321a619ba6e5cdcb1b9a3bf41ca8eee9b9b0e0c1c48ef09b97372c6e4837d1b99443e45e801b001204148878956a23b114c299510fa21e447405589bea23b440c888510fa2062d84887911181fa3942887c0a91231440e0048017016e438e5b09164a1a313ec9cf84570c664b12624c2e71891170e2c585c29437286c1954d5d80f2357285bc457082d24ae46980a9125517f631090b70eca1374272874f05a217f285bc2cd05aa1d3c27085fc93b31c1c4ec443988724a7a847c59b23a541e605680ab14c541ce11b894304613b8e64e93309dbf54b441b4ec3a38e0772734c0dd262a148a703c52b1c0d38062aa89970b2e0f426b1c2372a52185a64ec00d000602e248ac915270519be7718ec908e63b7a1f9c6f50cdd0d161ee843b0f12205c3bc80d907e610ac038834506ba0f5a518d31501b928b62578520821b04343b14a2788d2046c2504a238e0e1c042aa4a1f895e4e5250dd11d0a4128361828a05a55240ec0144a01a9ae001c89949f985c64b024f1c2e1027a00a24eed42901bd276628a875e93ab0c144e8c2dd09ee31224e4c2f90e99)) (q (ReplayFast.packedGroup 6 0xc9e3f387ef064d270e28683370672194c99149a7829a26724d2c335067251fc27a926e932f13e488e497f8876110c4e34977a3ba270430789e092df49ec956419984fa06624b2c1fd04d1256e30b814a92af149498a861892a7077c167824d041a422c01f801a9177249c26988ba9297248485f890a9293077c2a794752459087618381870439230627988c08a6f14dc44b494185ba24f607e949a926b189c00f493196be35ea327c03d1422041a0cdc403270d01462dc8077254a1a2409a80dd038206fc39587290bde193c02885690335249e18584410cc221ea492c6372171248627688c080130c4c17a84fd001124760f2809c9223412c69e490d8c1e2522482d2ad088642623d5c45126351c7e63780fd1565043612c810c8ddb1a8c38f86ec821b1eac0b5400980120432480c00912ed23e6004897e91ef00244cb48eb8012288a45ec0091c0122c600489c28db7002436d48718012296a08fc009023d21ae004896e90cf002449346178012185a41ec00912c920ce004895a8de700244a94555801221c22a9c0091279153e00489348a9300243794541801224c2252c0091239057e004890482bb002447b415b801212920a3c0091079016e0048832803f00242aa401b8012007a00bc1ff02fd004602b919e80134a1c02d8017036a057c8da805b0012006c00882a50209004602d8017036a0ad413982550e36005c0da815d0022056c7aa8f731222528c3988fbd0ad21cec8e783bd1f7e3ed41bd88671f490226095812f1bad016e00b81b502ba0024008815b1dda3d5448894a3005e016c38d87370e623ef47df82590ad21a8c360886b21d602241bd83c7231a3e6202dc01702ba056ca5189111ee63d540da85490a82004400d85e923560dec1e783bd1f323ed47d2937d00b616543fe880923aa0d9c8cc8f2b08de46dc7df4017a50e053c0ad815f11d6153c00b82fb21c6082a043c50f21a5005e475854f028e45642a08553002e443c3698087134e252c4588009003622f408280fd1dd5005e0a388eb0a9e00240af815b002e41249b8907a828f23ac04388f9055a051a47cc90d11d624044ab837b0a9e07ac00480170172021c1f3814705e6515420888f8920323ac2a7815f250e41ec04389011179243649088ea9163269435e894a828f051c4588901028e269c0af815b121a41ec82485ff128124064d3910f17ba252a47cc5410aa61b4c004801b020a056c492922f1da242ec77b48eba50e23ac0a3808711f224ac4804e719e9639c47c681b71c6d39c60de81b91be1348e308843f09de413a4d1c50f09824e7a486c087116224344d193b5134d2f760f789a496cb19349584b1f8d7a40f2517c4ef065928a6228952e944f0bdc8fa4a258f2a28863f9832a943b183c279830513f1282618d8a14853b471c14e4a058d3a17c434f4a038dbe4aa4259905293fb093497c49f5812a0fec88549ed8a264e7a439c4ef0d7a21cc859456f8ade15b43a449e5800e000c09349df85da4eea4e6cb1f14962d945ae815182a24ce24c5d2d72055212e220884a91530edc454403180620d32295c38d0a551ee62ac87b88acf0e4c2b345858b0a262a4dfc03723dd266e28b8a2682db09640b6496985aa25a22f9c4010be5264631593d0931b0edc8f9426b84d604220fac2e503e906460aa819092a74eb44a94289862a0a224c3c30722dd097616e825c84330bec10c497f8a2a288c3b149778a2a0bd4189810c92d7093c359410d821a44524b3c3132611208e18184cf09a610bc3e788230586416a4aec0ab28e1252617184f32581250604f9471116124ce18e82d8925f0c143de49298a1a2452490c2b1221d246627a91d8922305749068f7303723eda425c0c71095242e1739382828f4a1c0a3814e91cf13ec299489f84e60ada44dc6df1d55051e0a68147133505863a482f90dad051e0b0889b22064a640ae80090022056c0a3889f0106528a44fc89f1d0d238e17c93c28e2f11b4933416182be058419587ef2096238c49482d906361c5c4fa48e38642226c17d82f9028e0af246ed3c528fd233617089a891374b5488745378ff240a217fc6bf0d7214da0a8c79b106e287a043c00900360544043810705fe2494260922f0a82154c3688f1285ff22f44f68151010e13042a085530da2006c004810711c613dc4d78918810f021c0a888bd05fe27b22f2c4590d3d021e45e808711ce27b2043c8bd010e1b742f2925313e9179601487f10f3627b444d93b905ee2462043c151117a27b404382ffa21e0b84004801b020e179435a826d20ca0bfc84645e5a21e05840ad8275059a4c2488782a51199021e4f688bd11ce22f44f68087060a179445e85410012006c2a981070da2238c92993c71795021e170816102b60c9c83287f10d6a1e6c60780f311ce238c13a88dd05c20c9c3f7904b010e24244fa89038a1a4b3237bd2f30a6517960a888bd05c2179488782a50dee1cbc466898d145e0c0448190891439240e0a8850f117a002400d939f1242041c47148cd8a1e002400d88cd273e041c4718087937e021c48c48cd89ee057c0ad88cd144226444818301126627e48ec82f70bfe5122466c89b00520bdc3f8904d13be41bc48c45e58bca27b445e88e7119a24a446ec2f713be240c48c48cd89ee15242a9871105262334182889b05ee277c95f8918919b) (ReplayFast.packedGroup 6 0x246c2ee869f0d3a17fc326909326b5246e59b89138116531247fcabd0fca2ad23b8c50709de148c41b879b02ce0bfe537933917e1059e2778926822b0c9c2778a0718822b7464d8b5d19c20bbc99c80fd00ee0c1c0c3823f0f321e7c3ce926314261f843ec87bb0faa0454088816703b2076c13f81bf04be1dc42c382fe91eb22fc2838add276a366246fc2af11be110428384ef0a4620dc3cd88f527724ce45c248f589de249c53748df98822b744258bd491ab235447a8d9708a223fc4898d9b11be326400e8ada91bf1144a77883b10be20dc3cd831111be2f4c9908ada91bf077c9f382ad11bd244e47a8d9708a214141578c9915b613c4a02932e91ff235447f88f51b2e11446cd94ef1076217c56d801d193202f432686890b720ab45ad48ff987e4f3466f85192a561b7456d82af19324ce411f87990fb23a0c1598b5a91eb146488a9253260e193436e8c3f15b6141422084f111ea366c25c932f0a3e326441a82a1055a1f243ec8cdf130e2d6a47acadb0a324c1c61f92530dba4f3415982af19be2d6c64c823f2672537474148dfaa8a2d6a46acadb0882367c28384f111aa4c6464c48d589e20abc6cd84b9208e0a8466f48bb888222ea462c4ef15ae481484f913a917f28a46b848b9a1662a0a406d09f106d1f9631b912488f712e4277847a8f2f154c4a9475f8cc210dc94747598dea0cfa2aac2fb1161136e0ef93dd24c2193405f8438895b0c1416f94b688f71dd485943438686148a21fc43f0ca6516a215d275207650ea1d2d2b727450ce62d28554864f0c9c19c842b117e13c4256433b8af60d4a19cc33908561e5c40643398856141c45f84f106760ce4907880d085622fc27884db0f464a243af83a5061225641508978874b22fc21584f1074a11ec4f043a5918a0cec19c842b117e4cd444785070eb619343ac86dd09e2483c25b875f064220dc29184330fca221c33d88b90d6a4184a0a83a4918b0cec19c842b117e4cd441b8920917310ac45f84f106760ce4283920f096e136c3d192890ebe12a439e82af0bba253a3afc99d085622fc19d8339266a4512359c62d2a39136e45f842b09e20cec19c850709b51556869837900ce40ca169d4e924b20be436584df09ba18b431089b50aaa0b4c359875f0cce129245ac6fb0de2007a452c467287917f633185fc904f0c0c75648118a2e15040a5480d8972279a3cbc4af13ee259c4eb476b8c22277a2ddc66713b112b619d83390a0a483a193c327029d11f627784ad216510b628c800888570c9c4ed43a78cd64f721d2c995136626aca7689b8866f13ec10c433581fa372a193c9a7066a0c9c4d64335874a12ec45c8327087a27041d38457066a0cdc45243a7887a0e9438d89e10b6e0e9c19a833720263fac8d48fd6874f14c419a83371fce3f448d49004874b22e44e083a7074a0c9c28989e7098226b421689ef08560c7c4eb843d08f910ae19389ad0a26275c4fb88bf09ee209c4bc8317085510b619389ad0a26520c4b082cd107a10ae4eb89f70a1610f421543a7874a144c45c939f13810e964f08443074a246c2898327074e26dc4c48a2b062e11f489389fe874f144c19389f7063e368c37c898108fa25c21d2c91b060209dc193844306420cd419b83a5136e235403c82e106461fd43c4880f01be03741d3809f0152031c2dd892d128a23fc0ef907b056d0e96180832708860cdc19c83a5116a26f41708da3064626c405e87ef0a1219344368428874b0c042218797074a368c4fb43a580f222e419a83370672271450588c509f20b8405e83230c9a1fbc3f887f510da1e6c3c4880f085a10a406f83a5074e031c26780a9095216ec49f92891246190447a876b12bd1e5e03c84b1022e0e9409a8797102111f6284842b86760cdc19c84b1074a20344368825085652fc23e48cf86aa0d4c001922891730c9c4d688bf088a26921d2c335066e01e41d248a59fa23f9c03c911b1c55209e19d83390a1649ec93c447b86760ce4286896e87e30c74458432788f6116419389a70866114c4e389a5119d0eae36e825c864f11ec22989a712360c9c1f888b911be13ec23d8453066a0cdc10c88a5017602b41d543f189f6269c23d845908a610cc19a8337134a24ec10c8913017602a41d5ce9907563a4212ec11704b90c9e4d3891b08f61164229833b06720fc44e789d305c622e427b93b51226209c6d186f9138a25cc2848301064d209e41388d912a225dc87a8333127125de27b87f1209a25da46cd3b121010fc64d3847b0866269446c82e309e60fc248dc305138511ee289847b11ce246a49dc2e112fe26944e99089138d246e49d89ee904f272c50c844b134911ee49d89a70952131425f88bf13ce11ec182882713ad11ee4d382e106760cdc4f789f713ae13ec288831f11621d8c10c82f90dba246c4ac80a901fa04e43cc88250a1211ea4f6c2c124ed1df63fc877d25b1209e19d83370a161b7c41392a8927727b445f84bf098a269c19d833909ee279c4eb81ef135e256448d8a11127527b64d388bf17ba0c1470089ed1d5a2702700c9a705c642244f04bdd917e2f744d389c1087626925eec4f90c8227da4e1d2ad1042270a1f8c3350672112c30783f125d924e64b9906d12712d7e116829e94b7083c2dc80771447058c0e0493ba1ea0ccc49d906d12f128463f785090fcd))) (q (q (ReplayFast.packedGroup 6 0x1db6193876c928b179455e8a6f25f6296249fcabd108e29622f2c5e51a92209c61645e58bca253c5378abd09e643d43f787f10f92413449f819115b924fe18f9253017a193433382ff018e0bdca6d87de90e7116443945e5957a253c53784f321ea27e43fa85ff0f124f6403b807914822ad42ef85e491ff235401888ff127624fc5da93b5157a24fe279860f108e27e41818b709277355c4238bce91ff251449d893f09ee23fc65190f5165e0c0c6ac87f10fea31ec81e89f90f361eec35a85ff23b2303c04f80f32816296c59f494f860629ba4a2c2e3127624fc47f8ca3060643d43f787f10fea4224063865708861f243ec879b0f12246c11180dd181e1be492982c9025239fc660493f9aae209c61d48c5818e195c462493b85c624ec56b8a6f157a4b2456e493b817a193456b92831579235646a8d0a91e70bcc31b81df11e61a6c34f820d0cd207342b985e892734a345ea492d8256404a495c4f72512321a493c07929bd248e3079510923736646518d5a91ff30ec6518c2491eb03f464348f3855e0bcc31b81df124a0accaaf869e91ab053401848c58c1e112c88b868705860afc82848bf8636052a303c31b0c6e0bdc0ef93ad244e504c05a8606910b13e42298873898a1902410d0312485203e1e885a51ee11dee2988e348eeb14c47eb4031806235ba3b8c24d0c2d00c66ba892b0061197e1818c40806300c468543f58c3602b44428887102e2064aac83f48b230c1c83144298cba1d542c884288c0f153ca308d62822b0c0c0eb9442806300c40478031022a364456a84f700d2324c944879f0f46205c44490811b1e181c17981df0552336411f8a1302c6083410585ff0c6e027c9ea8d548c0f01a46498bcd05660aa45aa91e919b104560188d91022a30e20c8cc2f10424a3208acad500d2324c27b92890f4622248408d8f0f3a1f543ca879f0f761e643ec80fd05de0acc1548b5519b201dca8a8187047e3a0c0df84a904be1b742d690a28063235408a803127260c440c8877505e61dec303877103be197c56c8a2f10760ab49f3885f2a8a29023bdc50511891dd69c98505117e2f020c8c51906224f34891819105e6077c15982af05b2094c9aa844da98a2d220c8d3930ee235c428282af09de28a42918a5925ae2e120b3c2ed1a4500c608a88d5006206443b8844d05e6181c2778add15ae194c0b3444d91ea2f02018c11511aa00c40c843a9a772392c5da4191862206441d4844d05e6181e84f8837145d113698e8b8503de2f421d4c2f10752077c134820d2842082a1d4c4ef263a2f545e894c9208e0a845cb419189de2b7456c850709721dd482382a1152900c66bb84410a0e0abc2778523106e1e6c018931b267254b45c2403189de141c2918837209a0abc54182e90e8a17fc0c88a590062163c55e4191855e0bcc15982a92ac22a5434b864d116500c619384ef0a0e148c41b904d055e2a0c17487450bfe449455a84b700f20f9c3a186b90ac2230c41c87951076203c52c860702ce193432e8697105a16b42ef90eb07522904018951482cf22cc1548a94822b235408a844d02ce0644479865f89de2b6456b82ff08a2196e85e94ee832311340b38873054230b41938a2f106e4134830935b0ac217fc35a879b181e03d40799243014a028404f8e4b11fe07aca0581910cae196c32f8d9513f646c435b904483230c9c0638a2f1076217c41a886d0882141421783df1ae61adc6b890830ef6064459248ff90962f02439ca6f15b22b5c22894ef1076217c32b9083055a29020b3c44d24a61b740b3887311e713bc47981ef190d23ce64b8505088235f4997487395b22a0c10ec4b910e5059e92986dd0a324454333864d0cf6113418882f115921f7c0ea88ff03d60a8415687150d4230b410e8441064e12e497486bb0a4a20d441b883910da1e6c82687771c964d6c6908505018e10bc21883df0b12187c429884302b223cc0b3897c843b2d6466e8441018e01dca70821c91ff146488a86630d0a07a481982a1193d1f7ea09897a8ef728bc06388350f920882226c0bd0a3254ac9e691230ef6113415787df276a0c449b285f917820bcc43ed46901d6030412947df8c9a29bc2288a2f018e20d441d87c90f12217c159822101ba1a240dd8a40889b1464a9586dd279a30ec66d8ad7089a11043ef444d889a32543cc823f0fb23a0c1598b568fbf4f3466d80bd0a32448ca95831118761bd436e93651096031c29d8bcf00160acc11e816716ad1dee2208c2d279a02f4157883d0ba6193428c952b0dba448c3bd887d05e60acc3ef487d85de1bd436e84ef05661f7c2a9869f0a0a031c48a88ff060e246c99c823f0f3221f4509491b962e31ec03b8455298123fe6608c5908aa4cbc25b8cba8fbf212c0638b85172e2bec11f81668ef72a54541823f018e059c1598a4082cf01dc74180dd0ef61f7a08ac8d5022a35dc22081668eeb13bc56c82ff09721dd245cc4b9263d059e28384ef0a4620dc3cd904d02ce0bfc99c892717e10bfe45c8ad882cf13bc0b38c3d0972411c1508bfe822b0abc08a82fe91bf11442248d56888f0ba422342ff85fe1dc62288d7085ff13bc17f8add19364b5c51742ff8a0e148c41b879b089a0cf417f444d992a4ce456b411591be0abc15982a9022a141c3b884330892113447f891b184a1f9460c491b8616) (ReplayFast.packedGroup 6 0xb7c56b80a904463654a75939d19b61fbc3fa904b0f121d6c4d480d7192a01dc1518b5684474b5449e8c9481bb342c0f9822305c203720f9c0b1029e0b0c0f982f905b613ec10c8d0b15920cac3f8879b17820fc605488f502710b0e6b882c307e2197c55e88f11ab5197e46e82238cee088a1f8cd490162053c28887530586197c1f8930305f61934195844b0fe21fd43cd885f28fe1e1452c465f858602c40a784fb0e4a086432f8ead15b9195636e872685870b0c68b8d010896053c0588aa50caa346c329885d1746184c9c488630d0d217668b80b1029e340416186551a362a9432984f50156112c27d82fb0e9e17fc42e86868cab2a9427a80ab09f60fc410c82db17464b6c9c142c3981a340468b814f0162240c68d86550a1a031ca8f82c3122a2a92481c4fb04322a943018ba291ff0bec31a912b10061b0c4a448d5849a0a7a461c0bd24a6258443448c1900602f492988698dde219a429c0ad0c2607e2421c4f109da2af212cc0770b7254540e082590e55208e31d8629003d20266be8aa68ec34e94335831d0bbe4f243b086ef0aa5197685382528833197432c84188fd3392c85f88c08f0b184c34346b189d21ac4236465f860a197a20cc41923611c9605d82ff1d0d1b063b6882c8d3324dc196464189de148c85e911e8c3f2f443708b96889b2b649ff8adc8753356c6ac86e119810bfe17f80ad0156296217fcbb501522af2109c451292902c60588d7481b702ac41040b18062084c06d80b111aa0bfc1d4832b0fe21e6c9dc8ac887530f9c48f8bd5060a296401487ef0fe2412c826935b20c2158428692ad0eb64b3432c865d23621a8c20c42ff91f62f0419587f10fea1e6c42f93b915ae184422186870c9a4c12109c0db01622354018821305fe0c1449f84f7206e3ab45da42ff9ab6211c5ea421391f624ec49f93b519462ed206dc03111aa02c406d82130752187c326844d09ee2cbc17f860719360c14820444d85c6113230fc31505c64f7430f864105ff13dc59782ff20da325230fcadd148201dc844832b15ae1fd422b86990f7642b42d6941a889b410c56e43a9806202c406d83a90c9a2354109861f05c60ca43f7904b089a181c36084f71892416464d46c1a0b22b72226c8d5006202c406d821305c60ea4326844d208636621d4c0310162036c46a82130c3e0ea4320c4570c6e1a6a30fc305060233821d4c0310162036c46a821305c60ca43f7904b075233342268d992516240a226c2e3042603721d4c2e306521fc482687ef20961c6c17f89fb1b32336c56b850d259a1d6c32e84f7189241849ad86e70cb21584193c6c110d220aa17fc2e301b9088e69e8adc8427077c1098301199a289c56484f7165e321a109c21311f6077c17183290fde1fd43f9886d10be1ddc1118a270752134c26784f715ae2b64541844320ce0bfc3268327085e02fc93042ff95b2077c5138a830d7a2b5c9f193dd0dba1c94193422384460b8c19487f510be1fc482688fb03be0c844fc85ff260a193417f909f05ee0ada17fc2ff064e0ffe0b7904887530b8c19487f1209a1e6c49582fe864f2b5c56c8a410443110c8414213863a144427c81df0df2494498186ef10ce1cc431e822106022a5427b8b2f18b20bdca61817728f2084c1ff824884430c7492886ef0a224c0c43387310442088e27b8ac88443221481e86b5044205e40b9950b0899088631e820f0b0210141d440db816223540188221063623ec06d822309ee2cbc193830511ba356a111cabd15ba2b64279830529d62c7c54a906d1505036e47d81df01b613dc5978327060a0c0464d82a519c1036e47d8abd15ba10ec2868305288a3eac3f787f508b2412c3c48ab50eb6415406d422181622354111822112360c14a228ead0fde24446ab422383be088c27b8b2f0c3e0c0419587f10f3651fc63d8a271981187e27b8b2f064f0b8c1948ead0fe2347c63d422385c62af456b93b125d9088655e8ad7143a2b72058c8d5016208845b893c714dd088611090f50fde1fc4825879b12724ee41114221817a193418190f50fde1f2411084f720722f02110d47d14b102c619388d50062088405845e58c3e106642b87e8844330b411090f50fde412c9468d7684474a3456e4221817a19349298339060618dc22b867b03d613e41f390f50fde1fc43fa87c90f3641343c48ac909ee515c607906126b6027c05080a501ea158420c83e3018e088411180db02aa076c30f8853101200048a4804b019a3b0206dc079295902c619388d5006230b405882e321ea1fbc82580db01bb42246bb40dba51a3662058c1eb016213dc18180db21ea27e481e87f10fea17fc35a879b10be515c607809f01e635cc4958d710cae110c841940b1691036e0f580b109f2221405e925326ca18ac2fc85f709ee43d43f887f50f361e24a2b809f083210cc06d82f70421036e1818c4918e2031c68e40b186060f9c17188c315ae42240638657088643d456e8823209e1fbc3fa903d0c02182c3e4878910be088411180dd01b61a240ec807900ea162c0588ab50f0a221442186b715b10ea627c87570c810c9e46a803111fe179419383a90f3e1e6c40b87f1128a209c9eb8b70928b43d46124327806223544a288fe80a30c9c0284609864e1822000c32700011fa619387e8905b0c9c416482b864e20aa421c3271085)) (q (ReplayFast.packedGroup 6 0xb624d3c1df05e6269a56dc80725d6247a3cbc24f03521e5a56cc1a7100d007629288370f36500456c90471526007462b4ad99aa632444858ad2916736244598cd293c30a344f04ad7947e007458a4ad596a6411c5914ab589722d3a553c56d2aa116661b4859909452a9626e918e931346944c447678a2a1d9a54acb6711762c32541d1fb244247ba532c099261d17b629e85ec94b7087ca598810945705043068a2a81b3149498a80d89463119c3884a2b83ee129a50acd6d121632b24efc9df14e926264c4867293fb119c36849df94ee42cc53249bd88ce277a4d4c517023623b44fe47858a4a20d441b904b209a1e144d492fd13791e163c28d8893535004648904718aa06445f4491b9b1226a41a0891a93fb03ac306849c823b04744fe49df8e0a25aa4e2c8ed0db526a653a8ae7067a362248dcca51b120cf45fa486b83a654cc86c46ab83962714107465d82e6074a2e4c40709d10a7693e82f312ce17240ef82af061e0acc15485170c1a0a7439986ab21ae201c32e8865829619a492246ab8282246a14ec2f303be0aa4157830f0c1a145c15986ab053a0504432891b0fca21ac4d3d0b9134e083214ec517061e201c14e814a90cb050450a849e8d570bcc0ef82af061e183428b89671456050448d849f0df65094852937713be083400381808b931724261927d055e0acc0458109298a2cd42a388648b931724401927d05e60abc15986ab13523e8431a912b09be137491686c30e6e12740f1801f0b421a5a4d4c5c916c224de28d844127f51aae3788a5a8bb3005400380c1102117262ec85c924fa1f942ee82af05e60aa44b3851b135213fc28b83110d561a5c49b86790bee4b8a355c6250c6221ac2a989e70e7a1aac27482d903c20f9249bc6970cf224dc29d89de8b9349f415785d90552146c54185d30b921cc417985170622279c51884a095070acc15782f312ce26a4503845b0c6e1a5c33c853b03c6084410680b5030124aeaaf82108bb349f417983110a36253c22f89670cea264423082b3055e0aa42ec80c1012e47940a0892b0e620ed4251492b8a2e26a449583d706d623b416c860d03ee12822ecd27d0622145c28d894f08c2117c15782f30552052c08d8121123e02d454187310bb2173c87489e709392a0e28d894f08c2117c93e82b3055e26a4a7a83b7242e42c44b9820e94df3dcc7db81b91ea924ae28b834f06a2279c45a840f133624ac2504a5b8df61cbc411874a94b3361445d8c30946348d424e49cb92e6272a515c21f0cb9289e9ad874505d22a1a50ed2170415286629c920a942b493c7614a118a7a15142f34a0b993a46e2504c05d23c5281e34e8a050cf127fea7b94ae91d30bcc4ff465d861e0bcc86b88070cba429c85291a111d1197618781df2662435c007865c93ff077c159820b13ee010a4fdca17237927de1088579041527be87b89728c1b183416c49e788ce18344f0d469003d277e45a81f728d1276e11f933c93b30e8c1cb8e0893af0f4401d83d893a7145498349cf8d3a1a6c2e4855293970bdc83a49c789be4ef24e2c03522a5270e2d2859907b1270625c8d6a937b361c6c5927319a926e61808eac936f411c51b49b3959a4b1c53649b189e22a8a4d6c0b5123d18ee17d84df08ce1d3431d874e9357077c50449a98a8a14e437d86d90e79034e7d58ebf01a638124d3c03f22a12696802867d200d26760e7820e923f247c059801a932b4d948d2898983c60842499c1df1265261e380898704a651a447549878a7214f429d8253225d24de4c389372309261e2a2854b23091d762fb875c93034d943b24125824a047400d4977a42625da4bfcd1122da31924bec31f0c4a18c447c497b89be48aa4bcc35b07a925de123829e92e718f4315801e923f247c00d4971a7e63eaa06ac0d51d0d25be476820a92c328c4292495f811601224adcffd1e0e04ac79d495991da28524a8c51b08b6253e2208faa92934c442b3934d1f812516182830b17ed24fe1e481d2927b173c2ec801e92770c6c4ad493988ce128249bc25328d124ae09081410a82247e4768f589237129c25084c306df437492790ac834b0dbc0d285aa9223005423492668c7718ec36b49038c6a422a47fc4b91b111076031841c91bf077c10548639176313a42ec8bb17e91e1645d8c328f0713bc28286570a3a53c4841472d91da0b62392c6e122aa49ca33bc6611afe4a32109c2130cbf146c40442138162084c06b8803107a44ac15494a111fe18d45b082f5056648b439b81d5248e19345648d770cbe1c946608c250cee31ea392d51f185919de17387828cbf2c24a8f8b3e8c47458c86a42138162146c5b0821327f5104e29284b91b390a3e14790f707e3153c11943c3865e0ab492542c3801e000c085422380ee2bea109c21311be36320f9cd7d1add03762a7869a81af02c40a780d703e6088c06e84fb08ae144c29992990c66520c17c82db1a1613241e1809f159235dc18283230fe21e6c09c83f105850f0e20b83c30d3d0b0e07e8b848447115c27d85130a6618cc39c874881bb13ec22b85130a664a64319874929060b4416691750ec6188c06e866706721a9c00f8147099215bc209841707aa0f8ca448081016d07ce0a780d701624a6439240dda4a620f4396862d2321035e06e8d0b0586053c05881f31b320c142868b61179e) (q (ReplayFast.packedGroup 6 0xa74005893704a60b5c0ad82f3061e041c0ef9285016a2c220adc1410a2e2d8418781df05e60ae49f39487282618ac31e820b12e64dbc0ad8617133611a4253836909990b5e18790d7100e168c922950284a724dc93e800b03be0a7417990a9054e2c6415681ff05e6077c187860d16c2145c0a08617199e1b4c0ad9253094e12841b7836907720ecc00f93ed08822644326900b201a401438e88b282b7056c0ee878d0b4d07fe15682f303be2c64854830f21ae201c56d85a30386333c58a801e820f077c50b81df13f62872032c66316a9002e032800b053a49f408391e505e60c4428b8b61043e052c15c812123de47ec4df8a832692485c3cb863d07f2101c16b84e913fa09d20d5c51b099a4a847da4107a4fa0c4400585d90356025c0a081072a0d06ae28b814b29ea04844d64065801606ac03281fd8c6e3a12032c00b24fa0bcc18882a70a2e176415681ab07ae025c2208141053a019430681fd1f560fe42e441fd938a0b640338a2a80cb2d8412984410cea192c1a293ed017e0b5c476805d00ce019424e891b03fa07fc7d5893f1f6907f60da8fab083607f41fd840903a613a42e889e68837149441c877706f63ed41df841b094e1b7439489611d0e008c7dd8fb913063e6224ec4a911fe128c19686dd14b2122e41a904b21210f5e28b814b0242247c05a817101020d44084804884a71d8c4c38764835749f417982a700160a7428d851706220ab412981ab0c6e1a5c34d85d70b9a07344f39077041d06ae28d829d08c211040d5425385e60ab418885d9054e0f5c33a848b04ae18dc12987d128d20b6433c81e10b42150499943d785e60c442ec8517054e1d8c3808707108a07dc4c3897328d21f445aa950b0bae19721e6c08106a20f521a2c34f0c7a05cc2ed85808357146c26692a11ff903566b58daf1c962bba005c3450356050449b927d06220f5c14e8951079a47940058345035649f414e83d7126e05044a883cd05420c4497782f301aa10cc2ec809722a253146ff8517152a12e4292863b020e20ec7318e6f0f1223ba06ac69d0d363eac2e585532826080406a8e04879b0bcc18882b90bb2025c8a883cd0d2e556c8a943cd8c624a9c355820b05ae23b4032829e868b24dc93e82ad054e0f5c977829d12a2178472b869d248e17fc2198dff0f0a12e41a2850710c6217429182e926d10d166d78aef12ba35aa0d9ccab11422bba0d5c93724fa0c4428b83d725de0a7410f814b024206cc15c81ab068a46f490b808b00161e5c1e683cb14de37fc54a84b90c763a821a2d27d053a0f5c1a2400ba256491ca1a86c704ce172c00543458622087c15c8517029604840d594f512ca528c9779401043e2a5455a8ad4836749f418885170296048410f893705e60f5c977829d055a25442f08e570d3a491c0d983b7079602044d441b3886617840d94207868a1e7a0d9c3110a2e052c10f82f329ea081c10081d30c1a43340d9849d09521e12396cdff14962d9c5b4863b24851aae382870d13c119ce51884a28c774fc405589b714950f5e14e927d05e60f5c04b863b22a21aac339859724062f62339d27d053a0f5c04b863b0d5619d428d82f3028245448f2867312560a84396868f0422454c0f181810a7219e2495c51b24fa0bcc14e83d7012e45440a086730c761aac33a91e5018202fc32682b909161cb4219868f0422454c476827100ce44ac25184a91bfe149441a886d298a4fc447cc505253d1cb633a869f140e18c42d089788d570c4428b82f3224e1d8c38087070e5a0ae42a9866322a605dc5aa467388b6493c999859f1312281c4be869e8c7749f41eb809701820bcc8a8863b00ba072c4b7463b87ae025c93e91510a360bcc1568311054e050490a851701820a74339925304ae2b7ca3486790b2e168499984a70946194431d84a908661e12339c2f3054e167c24589950e022c3433185d7003d0d065768ca9068236ba328c3d52482074a24bcb1b2672291a1ebd27d05e60f5c8d18597092e0a8489382a70cf2078c495449787ae165c8d1829d24fa0bcc28d84970d22194433c81e3041a0844339955d06224f9a339d27d05e608340e780d28ca30bcc189866311f2175c96182b8892f19d4396867306262cdc0f193e716910f5e10f829d24fa1aac39684970916095c1eb808b167e457c15c86510d1e0f2c107922309451946179869f0c6218d419785170296521c4df820b05ae1b4413a43d7853a1aac93e872d07ae13fe34780d287af49f41888517029604842ec829d0d56146c15c84970e5a4ad434f93e708b6078c476867902ea1684107804107ae12a4a0089ff15aa2a5224bd27d053a1aac396851b0a2a0c4c3b186670cc623e415c87010aa650d40bb869f041e27d428a84ff0296125c328472d8cea0c4c11c82b903c63712355d27d05e61cb459b86ab0d1e17c43188b5504ae49f417986ab0622176456f90cf0f2d2d5618988f88e5b49f428d82ad16922c3412b82f30a2e0c442ec814b15be048443581710e592c361898663161a23e25a4c2f30cea117c28a83130ec6364c5cc8986967f26342d08a06966f0bcc33a83130472072c58a448ba13a167c2454b258972353a58fceb31d7206e475a4b179ede06e47d44b1583c6512a586c8450cb925c618690f68f2f25c475f42398cea4d9411c41a7834e1e5c16c4b098ee2) (ReplayFast.packedGroup 6 0x2fc0058a5709da4a2430d8af3097202ac03b80d8835b0b7c21282c703591e362bb857b2a39068633481a08edf0c548a3475f815a293a0ffc66903fd1d2e0f382328d5706747ab92608c774a249c48b8c838f071c34e461ba5124e245c5458f8f3620dca7743a597c60e946d54515a5124e245c741678cae059a266c61324fd127630d8dac835b4e24057951a80cb06b4005806516da4c745354065917649f40d6806507bf13c42758dff12022b1a1a2c4510ede4932129d3b51585081e9448b8080cb06b493e851b00ca110422f874b040e259c6b386750cae4022103c1ad00ca11043a585050a4620d441d87c910da1e2442f80c7040e212c5638ac10cae449c8b483071521081e06385050a3611040058bb917762efc32b89270d12449c25c89610862081c2d685b9108a01c41ae8af704a6074a032c00b035a49f445d806512ce2efc4258ac680cb49f40d688bb0016019424e850509720d141ef449d8a2e002c2828521106a1f2406383df03ae212c5639115224e1934a7d8a9087bf2ef45dd8bbf14aa004c9d0866702ba2e02032c1ad0016019425c8bbb068b212c5614065a4fa06b445d85170622002c28280c708820cb441a8837107221b4826877700ca212ca5e8e6915861af403b8a7f055a28f2032c5050cf62eec5df890f14aa4454032951926b61d8c32685570d6e1b74218842f1a4216241ef85e4840f2ac498e8baa835b11240d684ed24fa081c1a284cd015a127462586130a2a313c4b3951318a51456a778837102a4cb224ec4ed093913361a28207001606b45ba8b79194629321a2c207035a49f41a2863b12ce133497d8dad0c062bc2266c96700162f845f38ca314c5116e25c8bc687eb12e452f4345801613b4283833d068a4bec98d8ae8868b2f7c3f48a5c840f002c0d684ed24fa081c1a2896708b6314c26683f516f50d160d6800b040e0d1426184b90b1e313a261c4ed0a4a20dc3cd904d2626447c53b434596f214141a288370f36392c526445b835a081c005850708b6163c98d8a7688b729343f48b78840f22ec0d6863b24fa259c26184a90016146c05d90791d3a116c2ee820725f6212c578420789da521428280c7040d130e93e863b12ce002c28d80bb0a2a41e47508e9d0986116a1a4ca5f0692293a31dc1ad24fa145c31d8fb5018e1aaa31dc51724fa0c442548525106a21b43af91150ec619342489033017e18ea3afc4a90a4a002c41d8789106a412c9468fb317951aae3558505068a4454362c8350c9a1b12355c505068a1aac41b879b09720352362c86d0c751336629911f16f508e611c83e4886f1c7c0fbc1091dd906b693e843703ee06b4157800b0566534c04582f524d20c44154820b294507de22481f7035a002c28d80bb099a41e422d8e9c886f10dc3af44cd899a14563628524899b06b428d800b08b602ec2fd8e9c83ff172c34e41ad889249f43af84c30e3607dc276800b017614542ee82b3099a04243c685070a4620d441b883b209621b440a8789035a17ec5b783dd0ff63a847538e63275210a48ed41ad89da1774261830b271e21ec36e864d0e7a06b4361869703fe12923c6c109017641e4731878595a603f4648475f801607dc93e84ed01761c942838523106a20dc41d904b0f361e243af85fb16de4c4c30c8a75146649cc1538a668ebf13b43a5c5070d8a148a392d0791d0d17ee05580ad1499145605d84ed0a3619d422f90091d3a145428385230d8a194c0558a728a2b17ec28a46cda63a2dda362c8350d67412c94645158a2a31322fdc657015a2f8228aca79118e2dea11cc5fb05b107de224927d12ce002c0fb84b90a0a2b3c98d8bc683ef0c4c2ec80bb0a2a1d8c38091150b3e449c17a82390cc6057403284a503ee1acc16c814727d640cc2488ea1202a0fbc7eb42398a2a0c4c3b191150b3e259c17a8239234a17e4a8e82d904ce48f2355c30b0ebd197618487248b0313cc49140178af2005a1a2c4ed11f9016602c8580835b0d140d6463b886e23e2315c2e713b518362828a288ba30bec48142138016084a2e7c3b12235173602e91bc8b93077c93045a78aba45aa2cac5f1117916062ca91308aa30e5c4c9415d8bfa0be426b815d09be1d2c31684a511d650f227fc2e305c22b1226bc2f902ba1d32266c6cb0d8a496439e86fb0949129e13a85ff27651276320911f0c36135c932441b89722b3a1a1c5070685102617c86cf0e95101e25c83498a0e0d221ebcbe10c1e2f9a1d9c3010606300a1b7c6c50d9a007a0d3c1df034d0d169188297052a128a105d2f104150b5e58b8f60853b00ec1ad425388be5172105c21f2566296a0ffc3690b9e066637d85aa82b7164c0cc400ba4fa0a74005815b03fe082c16b8637124a02cc18781df05e6181c06582d912a60ae2105d27d001607fc0ad830f03be0a741798517041602fc0a089a70c62254412985530a9e172c1b481dd0d3a06a4a0e84330572128ca4384a90aa2237a129d0f728260ae2105c30f21ae219440341ff82b649f400581df053a0bcc1058925163207f40ff88f30c2e145c1fd840925c5082e93e82f300160ab415381df061e146c306815b0a2e082c06489a70c6a18941f2945084170bcc86b8807038a070c27f93aa82b749f414e800b126e094c16b82f3061e041c10584330a36056c15094c515ae2d3a105c51b24fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1454051c79b106e287c209401d889213b41098503095e147c00e82af10761e24032851b0146035615989cc8147112403b80d515a5007600e84ed042612bc22485030a3e20e43ca883b0f1220dc3cd88350fb20cf405180ff036609641a0c2ad149509669c182bf058249dc1568b2883670ab45b340ff80ee04d408b80d51539028e27684af0892140c28f88390eee1e5441d87bb0f1220dc3cd8835104a1f6442081b304b20d045468a9d047e045c3719427050649dc23f848301ee03fc163830709b21edc05180c30ed10d069c1890b057e0b0493b8c5e867b007403282a109da084c25784490a06147c41c87770f2a20ec3dd87890a3606cc12c82a71399096603b80d515d6096454640d58156037a00ec4ed042612bc22485030a3e20e43ca88370f36019428d801d05520abc15989cd00ee04d408b8a9d1216317a00ec31109da084c25784490a06147c41d878905e6019428d80d50c6a3e8489584c709ba1f4400e827104e6083c8a98f0b013e27944778f3c803b12bc00e81b281ab13b410984af0892140c28f88390f2a20dc3cd88350fb2035419e834107922a7408b82ad275e1cb21e4d3831c960afc160927719e50d0610984ed095e1124281851f106e1e6c06a82a1067b0cf4578847d15190cf67258a1484471bac96541dd8892088c2768507095e148441a904b24f2077405d8065067a0d043af8957146e0acc389889b15310d0605d84ed0a0e12bc290883b0f1220dc40a883510da412c1538a57015a4ea474e8ea1113a486c6df807914760f2475383dd08524cb43f384630c110cf62768507095e148441a904b24f24c6c5ca84af0a0e02ac98d82a71d3a3a8490d8dbf00ee2be20eec4490446141c25784ed0a3a20d4825927910da20dc1a08497067a111c0ee878d19a107760ef82f312e20aa40ee864d10621e3457341dda1ae07744d381a91045111e28384af09da147441b88150f3620d482580ab27060afc3ad864d21ae19744d3433d8446125c28384af09da147441a904b24f2111c668833d17f9111e111849709da2174276894b0542322c19e8bee868311241118507095e13b428e8835209649e424b83410ff6111c3c88a9a888f141c276851d106a412c93c886d106e0c443f487e319a22a6430782af088d1fee27687fb0fd233ac19e8c028ff7334419e8a668683088c24b83110ff60aa41a04447a09a141c276878d144d0d061508507095e13b428e883520960bcc1a082a7020e111ca628a48888f141c3f18a89088e2b9a3fdc223092e1fec276885d8a0e12bc28e8835209626ca3fdc4ed0fd2360c19e8c34892f112411184af00ca146c24b87d12256141c25784ed0a3a20d482592790ff61ce47da47fb895e146c38984c720321b7c66947d185e644ac31a82a905420a9c263940f02120784785854700ee38d49af808d041d125e1118507095e13b428e8835209649e424b87d115251f8e0ef92a910620afc32685af046e17fc4d347d1906a412c93c87918f220abc3f4894b18b91e4641a904b24f220dc3cd93830fd20afc9548cee892f0bcc24b81df12e2187c31885530a9e06a40ee461f83be0bcc4d382888683141c25784ed0a3a20dc3cd883520964e0c3f482bf25520d0224bc2a90a0e088c25784ed0a3a20dc826879b106a412c30f82a1054e277ca71849700ee3ed47d5921b1c09187e28384af09da147441b883520960aa43cd93830fd20afc95488628447019410980bb05fe248441d8789106e1e6c10984490f22187c15982228c3f141c3898eab089a4c6c30f47918892084c153822381be088c03b938914811e361ee86530fc64242392cd190dbe32d2362c3050602332a1efc07712c10196032927c874b4a2463140d99a0a22b46574065874a259c005806501b20f7c6b38bbf08a25004563931301521e7c3c482b30c322d1a1efc3a501b20f7c22085072802148c41b879b106a412c00586c526360aa4a9a8a908d8b081c152953517250f7e03280d900162ee498e8ac0874b036403283a50a3611449fd43a5801614145608d6511722ee2032c441074a019406c89d300160f7c563931d177d0f7e15794010016141c29188370f361b121d2c06513a60e9400580d9177e27041ef8ac7128e14921d2c00b01b2141ca0083a52802148c41b879b05421b16103931b157519b69448c78880f2b0c9448c80840f081c52a43a5874a4c6c561840715210e965dd84071725036622080d900ca4c2c28d94cd0a360364392845f001602ec1d280bf1d3a02b4320c4ed0156294419686c500250e9600580bb0e4a146c22f80d900ca053c81983a5002619b49298b5509221e347fe8cb30972116c99f8ace874b02ec28d845f0c8e0d241d284b90a4a20dc3cd93890c350e962828641074a2bb2392c0d913a6019206cd4e701b119762ff932c8c3702b42668ea88693401c74e90e70156183c53040d98892002c05d80d90692186c28387248c37146c0a784ed0a4620ec3c482af0566186a1a4c00b1796002c5d082af14ae252c5c140d9801602ec06c851700ca0c6c3c8845b0a4a20dc41d879b0f122f2c276834901564e0c09d82c111de2f1c32e8b948c77392c31d474b8eba1d2c1f240d98a0a146c0a782a70542002c05d84ed0a46036441d87890c37042405693a90a8e398a06cc4ed0a4620dc3cd851b029e0a9c15082a9043e) (ReplayFast.packedGroup 6 0x7d22e9c6c3221116ee31386391065057618a86aa82b316ec0ae415782ae05643f0458185c616043f692ec8ba30be445845698ba6147e318869e8a3b20cc8bb451588b231f2263c4c508b247fa245c6c70949104e20983708787199c3ac428983be0c3c17986350ba244ac4d393e7173248b414483c2815f13d430980af271249ac83e447789ea278a224cfcd1ff60e64712443f857a1dbc15d44139342104a214d44d0d4a381a209c5a121ba08d2203c5b91e9d0e9635e947281ab0bdc06a41bba4a6145438a4179a4fa004e0dd801d2802004c28f84af098620e43ca80a3055a2cf2009c01d00ca0e9406c8313037605e46608a910a0612bc98f844117260f2400943a5837605e406c801d00ca146c01884af074a101c2098d070882149441a883910821f643ca87f90892028c6b482b11689104e00e80d902f2146c0328031074a101c27784c310821fe44f88cfe880f12bc2818cc9195e20fc17188410ff221fc5fd939308ed0e9628d8065006237fc261801d01b205e40dd83a5022e20e43ca84af1e56050421443a59bfe130c41b904d0f3612bc2818cc915224c7c9218c0f26b641845c9809f01e617fc35a90b928162fec59080770882031c73441bb803a0194a008109074a130c41b879b03750e96109841305fe088e05d8e62821b15a4086417981b200740328179074a0a84204822315822af421f8aa084474f3427884070a06122c1118d4e89170a8467f44098bfa02f492986670e0620cc2528408880f0a8406b43a581b24f3400e80650a362c942638109268a3c2a1b1c0fd18f10d861b083630d810cf6123817705ee0cf20bcc17924f9088e25c8a1a82f30a8406c93cd0a3237fc032801d0162130c41b879b0632101c3049289190605e463f845104b20a9c58941798f3605e49dc8b8082f3494c28c91150cc620cc5b982a7053205e458990332a12531206cc0d9003a354a06cc0d904460e9400e806501ae12bc0d98477998a11dc65741b3895e141c18486eb036613449c8443f895e11da1d2c43f0916088c06c82a50a0e00741d284f115422b0453f82dd0ca640fa1d2c4c3106a20dc420904b0f361fe41d2914b060a4ab463f448b8446036400e848b2802130c41a904b0a3a353a245cd031aca2834560443f8446036400e80651aae3404421843e8447019400e82231a9250042618835209649e465f42238a3e0364154801d044612bc30d84f11586114436f848b0a49186e00e82230542130c41a904b106e1e6c203851d8dbe4242111cac109e2287c41b879b25120a8463f41b3a4f2045c11140d9a802036400e80650366352206cd40101b106ee3368aba81b3147c26188352096036400e81bb055e342493c82a5195d081e0548b928377147c26188370f3620d482580d9003a0e9455d9289190a49e41548c5481b3007428f82070376130c41a883720961e6c28e8d091542341406c94e3048e3024a619313173d147626188352096007428e8ac724f20a84548451d898620d4825801d1aa6019428d84c7095e49e428e86df20320a84389451d895e140c00e80650a36331c3e8931f177506ee10384c3106a20dc825879b209a06ec6848aa11a0a341ca71924326b6302404f85ff244e4ee45cf41bb9576130c41c87770f2a20dc41a87d9209612bc28e8d6b0542332c08b86e3026a0a0c39481bb055a4fc228ec79b24f2147495494e3057e04fc04f861b0542332230dc5af0bfe0a845fd922727722e4a28ec2a1198d081e10384c3106e1e6c203861b0a390e961d28aa08c37130c41a904b25520afca7188370f3612bc2818abb251204fc98f8bed013e17445c04207898620d441b904b0f36413420386092512321464194e305de081c6314609958a11f453f4207a51204fc6418bed013e4d6c2ff90b92772081a28fc065003a352228ecac72512321228ac0bd0cc64e4c929831f0d4e1abc89582d903d24fac28e44c38a0628b2224c30113da50ea223c2f727850076a73801c869319ac3b090f92701007693e801d00ca111c28a834905ea02ec224851b09863a74276c0ad0156295a261c0bd08be1a3c3ed883c869302c428184af06924e4c26143498176112428d845f0c8e18241a444c389da112428f883b0f1220dc3cd883510da02f432686290c363ecc2614629855e18ea30dd35714991826224931b0c35145600e84470a2a12bc22480650a3602ec2638ffd1d42117c05680ab0c824e4c0638a4c8b231f7c34281e90a3b327c819451580ca146c17f80bb1afa13762638ea0888f111c93e4497822e1642009c01324a6167c10984af00ca146c2638ffd08be44ac3e8917e88c70a84533444789da084c25784490a06147c41c8795106a21b400e851900ca44543268429017e310a214d2532066043c14c8c9f13ca04d405c949e882723d456443c985ee1b2c92c88030c5226d219ed04d0f3652a20bbc16f05ee4f0c0f08319048e51a40bb81751066047c9f189772065096641c87771076217c2dc9083292234820eec59f0fbd06ce28184af143503560b788de803b49f40ee801c8147045c9d7401d80ca007405d80a320f20abc224851b03662b74257895701a906ce276851501ff1e6c41b832c814741e422480ff01462b7425789570681028e0519389179503fe224851b01fe2b7457784af12ae27341538a9d0e261b8c75540ff89da)) (q (ReplayFast.packedGroup 6 0x187630e8d290dc632da313c0fd1545189619c925287eb0fd457786e3153901364a28c13060e32da012c02500990d0625983408c3b11bc39241bb9afa06ea2fcc4a90c750a26a7682888b3300c45f9452b84aa00c226ec0b30e050a3e18a828e821b194c482402f805e043226bcc8f1452322a265d3ed159e2a0434c8ad0890f1d7c54844299ea23eba205c6111ad90d0e22884f10685100e2d291d288034c745e543fb86060c1453c43f58dd60fd21f4ca9b249a33421ebc3d7177d0f7e5668a2915a10efe292852108a210c2103c15f1a1d06de0558206809b01340db905d03250d9e2938670868f0fec200869485ff183c83e42f1a89a10a4352852b07d10a860ef83ff0c4a1bca137cffd1e7611cc7f3422987123fa20f9c4df2579079e8108ff308f23d0a016c02d055e49f20afc6531a2903767d582291d7d032e22a81ff02be1f3406e406f83ce08da02ac19f00fe01ba016c02d08de197a016d27d005a132c016894f0016106c032851b08aa5432016c51b042600b403280bb05fe07cc26e402d8a3620244a7802d24fa084c21980cb017e0ab420d83df00a9032e016927d04aa00c4156831b2a06084c065841b1f69032e087821f086612a424892530a4a20e43ca93af27da187202acb51169a183457c404987b2275ca84402d929e0954018927d09fa0bc41f3831b0a3600b4024846106f61d3497a86cf0d8e189c201840b003e17e42c1836910220084109841b1fae3b147f5805506ce0d1c405404984aa00c418d802d2a0649f427e82f1090e0fe4889402d8a360954018846106f6032c93e82a109fa10b428b83e70426012420d92f50c4e100c205814109ae3f5c7508f3d077e160c1b4802d20263fac137936a8837116c98e841a877f16648748673093d012628d82550062118427e82f10a2e0efc1e5874d25ea0fe420592e30c2e09cc13880488c3b2b545a745f983ca3d622c7c8550c3915862288aeb263a2f8229dc53d0a721c62265c33d0161118e317869e886313c4566442f89e229b219ed4ed02f109662778c34828b0be4a414031828a2fbc12c842f028a0abc018843109960cf426584631866084c41a904b186e1b7c8488c30899712e42578c3c88c714942288a73143e30ea218c56100160cf6536858f0a0e31345bd845126421e8c628884129dd00c600985190a36002429d8031095e10c426584ef098620dc41c879b209a1e54536833d2486303c9ad9061013e03cc2ff86b52816118a265c519001230d2218c51b006212bc28184310996163e98f8b6e8a77002c2b08431088214ea2b0c00b09721b3453a453b8a4a20dc3cd84cb26422dba265ca73068a2932218cc4b189e2de42c78a76885f10bc0a2825917de146c0ac8431006212bc15682a109962c3c6018a770146440450f44d9814628ca265c4ef098620e43ca84af08c72ff40518b06885f0514a73825917de036428d94ed086200c423182a1085e1cb2231ca790366118a218c00b14da4c745b7442f83662ff212cc1450357539c60541458a7606ac2fc8519063e49f42658145042605e45b087cf106e41343cd8835104a21b42578503088210c46538ca9151609642788657085e2c7426c8341054e3172218c4410426140c6468783181e490c9ad906101f603d405085610d6e322c4aa80c70c020d8432b84308f0713bc22084af0a062a1c32b8783085e28d426c8341054e29ea0a2c2f30a320514891952b0a320c7c3b7d3e903c621f2265c1ab0bf214ec109817924fa2d843e784af0016494c36e876f099632323e7c4c3143e13bc54544cb82f218dc257851b10721ddc39485ad0d3e11542658791895e3ed23b7c2b30fca1ccc045876f298a01e4588478da63e2e0a2c7c4510b1e4c822fcc1ab0bf11dbe15995208bf322ec648453b83562a044258b8282cf2b9c52f816715d90d0608b86e308fd06ae1a0927d03560abc005865e885f10bc40e9552885f1104063842e835705e49298519001206ac18f80bd26ca17e415782a10a76211415691bf04d21e44537878c8b230c1c3b741aba4a602f42cf82af05e2198c15085910e0223ac0af81ab0f9b1154a1845918b3e0c7c2c84791978a212c566478d956a1e34580884b14911e361a28af88edf075c28280c7088245a43e787cd09a62064aa94759a736554a1fac6df15310d063ac94e70ede0fd445d817909fa53a457794ed15d6114425c80c707be0d023b7c8bb1a290fd645d8d15055e2b4c3b7800b07e91dbe3b780b087eb4a3444a88190882149482b83f48edf12bc94688950ed3206422085248ec31b8c6794759a9ce22ec4258bcb04261cb6257872d055a3452396d39510721e5468a8b530542028c66b45e58ac2179200ec01d19050b4e6ad86e31995056616981588e0707847ac46cb89de13c454546c1a7722b4a1e4c31f07911aae0f58fb925ca2f0a336c23f060e4d0a335d2e524be1a5a32ecfb72412381230dc63b0c35190616791288c7718ec4ec84488c770e441ce839f1c1918a671293df0716385a30dd4cb1c451026a1594aa8113376c0448ec9025a371a0ddc1bb03e5101e203832a837712cc6bd415988120be405e81590cce06ea0a3d46d082e051c3b146098b72280a0f6c30105be0c8c0f687f084bf079c85741ed81fa08fc0f6425b87c6006a0fac6c7114907b63e9879b0272096c12f81f103da) (ReplayFast.packedGroup 6 0x3f412c90a102710abe63b8c8504cb111407c425981fa372c6a290811a8d093611d80a30f364512051d54d014508ee18288d0846f172404881df046e069c106803f0171069e31881a6846f4f742e4819d03be024464e8b9922a24d7c36d8171043b47c42b681d28427077c3d0908a83671c1c87f41ab92d208da0bcc56d23e1059e0968f2a81ff03fc0a8c31d24a103fe434930481b30ffca35907a816b0c743b3870b16bd023e30d85f9011e11241ca8fd2811f0e84a2c406980123432032c6d30c6248b2028ceb70e8500c60048068805b0024047401d8cc20b92004c02d02ce4c7400480511705002693e80d9016a0024028927d00ca00c41448213003a06cc31b80b318b9002606c927d00ca00c41448051001202d465640d980a249f403280310426002454680d9036618dc0598a7a816b084c257815080cb014401880ff0a0e02d439f84ef02ce322c0bc84d708a201945c140b581fe141c0288167016a322c3d58b83095e084a0bccc650686322a05ac16701fe0144018800901b249f46478179042606cc05a417981fe141c028878c816b02d462b416780a22a0207fc05100123242028c0ff00a1019676f852280a305e40d5850702ce01940288ad1095e084c10e823b096e2aca11dc2e909de28bc41b904d04b108761ef8a5683570144257821c80cb49f40b382f5056601440d584af04260aa4084823b00ca13f43a686b5267203f43ce87d50c562e5432f8b22847712bc109851b0a7e03f432f8bc0835749f417a81670566014425781792226084c2ff8a570d5628fa0b3c05102ce084c20d4167895e01420a8c03104260bcc4069394816b18fc059405182ce141c11d805127da059c2838521106a412c05a817915260c2493c9047220a084c3268ad114ae2b3c17485af07be17fca3a91250cd606ac51f40b580a24fb40b385070a4220dc3cd933902ce141c02893ed06262a8c568847b05522b3a059c31503be0bcc85c82d9016a02cc126861715b2006a028c15100a20b7496887690fed01460a8850702f2014411d826513622a4ca76830908620efc94e883484cb05e40a880510a0e08ec2908835209649f4a768a932a6a2b32028c1510a0e146c11d94cd00a108ee27892d70a4101460a8850702f208ec4d894ed077e20ec41c87890f76217c3ca877700a108ee0a8850702f2148441d88390f121eec42f87950eee49f4a768051855200c410b8acf159a114402882a7147d05460bc800902a2084c11d879b106e149493e94ed0ac108ee99c800915a506a618d811f035208ec3b8829e84b34a8c89241ab811601dc0b28de8834f077c18a90f70a9e0c540d390ac806300c40d5826526721e6c41b825884cb099453641ab8356002406c826500620cf427e832d0a0e4bd421782af0bfe20dc3cd93392a2629ca196c2650062002453c8c4d09e2262a0d5c26503550966132825906590c4e16e89ba85cb194c60842af8882148a132c8bb02ce00c210ec21300121004569416782ce0cb441b80090f364ce456941518012054456941af81fa2b4a0b3c00909e22b4a075c2f702de4e944b993aa8147320ca3f8a8a80270c7c9e682fb1182494c37782e4801717fc9e54009a4fa059c132800b002600241578344802723041a24009801209940b384410a32077c00582f3062602c42818013056654ac05e86cb01d61cc411681070a46197441b8b1d213e28d2009c1670012099400580b10a06087422082f3126608f410b86cb0a4620d441b883b10721f643c487770026323c84f8a8715120fa453d86e324ee348405182bf035d0fa60ef948d06260a9c24b8a35013e18621a2c2f31266077ca46862324a50996216802d0012087413283450c1a2e0a1a2c02d150e4c745c44265805a2a2c98e8b8c80131464132800902f1099628c825502ce085c10e8313068a259c9e683f32a56448c05e80b10dba193443384af0e62099417981df12660acc07589f724ae27ec3ab94191e161974a3b426582a211042578525106e413413283e9149d09962578525106a2094281811704ca028a1a2c3450426054412a84ca868b08741a2845b08fa11042828486868b0d14576931d17c50d1625c834514c214141ef4345914211441a24487890e54bc22d8a5e892f077c17989ef2171059e0b3842d885a05e21a2c8db1b55059e10e80310cb60d1410980b112ce116c23e8451090e059c53a447d95ce12e497e8769110d116e99c81ef0f4622246c0845120de116c45043458062196c27785190a560874257815108fa130c41a88390fb21e5456793cd2a561b743398345092e299c15984d8892f0c4c28c93cd2a561b7489184970b22293a339ca73092e334232dc03101fe2b422c8c2f305c9121e32d92fc85cb14643b7421d867a08744b380b10eae1e4210ec33d272600c405e864d24a61b7433986990162084c893821d14be29d454c82e5090d087625c821d14ee29842c88a9a8d334e4c0188acf08fa2b42339d393006203fe27880ff2671197e17a825503d649a40b28ecc8c7748fc5cf444d87ea1132213c42701d5028e08b84af0a06028a230c45f08c225cc9db4487847e0c1c31d4283836e121a051d5530eb220d441c80c30fb220943ca828308fe120c051813508ca01d43db463b818e075c92a458f8b1e213a317cf891ef20e6c6f644638bae118a313c62718c9))) (q (q (ReplayFast.packedGroup 6 0x3cac7da812b1dd916468dc922084a72eec1298d688afb0e0477945678ace15f4801837d1fb115f61c383811f9d159e7f28fc707263fc22a6c4ed268905ce0b980b5061215322b0d2e512bd15363f082f328c514fe2228c548a5733fc0558aa28a4b18e449a413d85c204f443f4523842602ac10245218a1e130447344a785ee40f44fc86b5094d146e7a18e3d02523c42282c63d0a09141e28183871c5914161a791728a0713f4114839d070a386a114c3a1073e08a227ec62927be0e8c1c68fe089b313646a642d58776437a00ec2d5003a349a26bc4d71292159c2a644f19e723cdc1be8f3089df46b4035932489b3194c32b8c2a89af252426b839506fa386a26bce0d07123f12266d023203e1a0c80442d5803a195c60941e38a220b540ef81e313024942265c3712522168419f4325860a0c92261c177088f4b9c223410b88d2042a25ec4fb139112e68bd9033096f441c03584afa30e4f8a24ecfb911023eda24bc4c508a6239a122c2810b160914193448781fa4254970447d889635e223dc1ef00621662230c53929a10d9e8708366881741e40548ac687af0f5c23086130815118624e8d6688bf29543088ac488b729742668ac08627031c189445185e65202224c5710aee1a7a220c60f09550f1e1e388aa886b07142e240098012319a218c009126110be00490c4885b0024623441b80123692200c0091ac10ffe0048ae287e700246af43e9801212f21efc00918010f060048a96877f002462d43a78012330a1b5c00919cd0d360048d32868b00246a5434380122e1a19ec00919110ce60048ca0866b00245ed432d80122eda189c00916150b960048afc855f00245b1426f80122b92132c009157d09660048a84849f0024565423780122b8210ec0091695084e0048a42840b00245a0420380122ce20d1c00914e106560048c448327002469f4179801236a20b9c0091a8105c60048d2c82930024639411d8012306a05ac009175d028e17588a280f701ec5108a8e80f700240a68a9680b33dc41b583d080af01ac02f83d4808307ac0da819d0b924f7402080a30426015c1bd817100b201ec0a4811d041e074c50c91f10aea0f2c1e083b70a7a11840bc91f10aae286487085750be20b3c10b8277016a02c40b98193032a45342e187a50ffa12cc3ba93731d9e44647b241959f1611cc78d921f1e2d064e0c985c31f023b5c0958f1c832712cc7f5417382e6064c12c8fc4832745343d287fd032a11cc0c98eca832b3f4c9b98f62832711cc9c68f3082e73b6478f812b1f11047602b807b0b924f740ce8041014605c410982ab02e605e4320811d0c2d05e6064811e82934f7402080a302f20734107407b8b924f743ae80410146067402b817100b2185c22f80e900f501660ce93dd0082028c02b817104260aac0ef907b0b92032430b811f0c8201641018173029101669ee80410146084c0ce805702e21724064811f0c82167c167837b03be41ec0da81eb042e09dc0e881cb041e17c48f8857521c2155c2bb80b5067204240c980591ec23f3480092251e0901667a99137226a1e943d690eb00b20964446914d1cf101667988f7b00b23f120c9c19303463d6c1028f47032a1ecc3ff88791ce5081689085891e91068e89b91350f4a1eb43d890eb0346162c2c48f7d10f239da0d1c1951efa21e474341939ec244dc89a821d0f4905c60b880810405015e02093dd0146015c2cb8aa70556178a02bc04101464f7410980570b9206740c98205034637320c9c041041e05cc05193dd0426015c0ef907b0b92067415580c90c2e047c32081498212047202bc1490b924f7402080a303d605c4107819d23e215b40e980370aee155c2ba85f11432008492781b5042e09dc0a08237049e09947ad91350f4a1ec47be81930afa015c7964265a43e475c3fe87b104ca45347a6426584b23d248c08f1884b33c047f792251eb9093e2de91350f4a1eb43d890eb049e0df41c9834d07d63a5a127c24f1f8a3cb48c08f74849f0e1c8ce8f7a846f3d8489a87a50f620874127919d046e3dda127cf351fc246047bf4237a33a0e047c2421da43e3cbc7bb80591f81080e10e820e8293028c22e411d8b3e484408e88670e1d028e02081df20f64f742e4819d062a0e9c9cb86650146153c87b82f3040617fc34782050d1a03240e981a30eba093c92782370291093621d843d156105260a0814f0292190443887050a5a02c455d843b04dd08de042803b249e0b6c3ae864d017e093411b8141029e052432088710a5a3194a91892f1a75093e0e981a3049e020400d811f08d60424078424d81fa493c04280370282053c0a4864110e21c14296866f016108de65689291905080e020820f039a01041078171062a077c9ee80a30a9e43dc17985c90d3e1d7430b846b00f6053a051c631141d01062e4823705e60bdc1018041049a0b6c04f825901462dcc9e040a3a78a028a12cc09f159a02fc221878a849b0aac8a8803d0c4e25fc07cc64b1e2501069ee83a7046e080c17b82f305b61724048809f0c9a02fc0ce82ab22a24d7c020803d03a61a442f0924f049a096415782e504ca03e40f78c6081f3372c07c80fd086a318a172cc6b066a33f2157cc69066a33ea132c9291a0909661328a9e849b093412c830504ca3db45584265887a03e212ccac704ca2ae2126c24d055e) (ReplayFast.packedGroup 6 0x1e405d824d1bde38e46e18dbb043617ea126d1db1c1e36dc70884ed0589065e0cb8233846609320cbc0bb060e394c72f8e5b1c9e39240cb8e5c84670a141d183991de9088e0848223046609342de82859ba20e5c6e4424d9e12373c1cd8ef2846702ec03c82330c5e38cc6dc8ddd04fa0a0a119c12b1bbe37641a58de2844702ec084871f060e188c72c41a986e600340078716832f158c0cb419f833e13ec111851303521a4c39d85328353088c319819f054a042431a806f05564b940d4869d1dfa066c04582330e3e151c1429231295d08ce05d8ee51ca23b741198dc683530aac0cf82230c6618d405d82a5021218b4310854900de1a7477e819b0ac206a4298873c8353088c31686210a9201bc3618747094a0a3c0f281a884870fec9ce423387360c1a0cfc2230c6a18cc152819e84470aa40a7806f0d2e1cdc8c8419f8012042405d80ad1cc501be39f867b00de0b2409d400980120cf207bc4091ee101be07b84fb23fe01bc3468735232101be26280f70a424a6496a8739109204248fe806f0e3e0c1c111406f80de131439c884923224e1c07b824280df1ce4262884923224e1c96a810912c603dc290929905560b3c209806f09ae28040cf80d70176045c11987330ace11e41418e92846714fc12680fd04663c041be8ef484670e1c19b419f84660efa037c4c50e72464407b8521059e18b42a786690c420aac27d874d05a20b3442492d50212258c94c871f197210bc0378231086a039c213406fa42a067c7648c9f024e144c037887127a50b3e39c91910c5a188415584fb0e9a0b3416784c510924e1c96a810912c603dc290929907be0ddc26b871f085e10d42d189430ba619e221ac1d303062794764442f9972045c06b437790b20ddc0e9800303050f7e15583de884f035c1838a01022e39321efc4c5141203dc29084fb0e721d341668a010a26052a1dfcf391e5e0e0479a433787263bba121c08b09ad03de39f867b066e04ec298868f0e7e19ec19b813b08ae4a6422c9537060e13ec3a782cd04861b241a9869101ee47f492791870a1e01ac0a5433784861b2434882c908ae4a6422c953706a60c1c19b873901ed0cde8fe924f043d0c1e3148a5281ef03dc3f585ae85930aa40a742438d1e07b6a8e9191029d075e69a8d39121a34aa07fc05b156e1be465c83071b4602f492980b10c9a1b7419487ef0f921f64183811705020b249df405b956613ec02d88b725aa03fc10b833703ae115c6d180bd27d2132c06b871f021217c42fb866f01da46420ebc1d70df232e418392d5048607b462484f51755090e5bf842518d9075e02d84fb03ae08645ce41d78df232e402d92d518c208fc18384fb03ae090c31586b523221d3416782cd22ea4424928868f0dea33e4292860319e903fe02d8ab301fe301c47d88c1118633e45ce80af19e903fe45b92d509f61be455983bf04322fac07f8b6a877f23ec461845c81ff03f416e80a9027225043cf82c717f20efc3e181f901fe17fc364919080df0f942fb806e87931c7c6078c7487570eac0a080d2877f0c041828cbc8757071404590c121f6275c21a436b8106022c03183d0848306e40b481f10f52215c3dc40f786ba20042d740e38226090407b846501c5068e23d81a28443195c1104343849e08440f7813b0cf600b219cc6b501e6130a009c3c900250cd6033918a865b13cc17f87ed26f5061e1e0818703450b2e1e082370dc209ba162c5590bde163c2c242618ad2153c4e7421180620cf209dc13b029d06de04d82d8815b13b4056832c82cb0eac92941018dd604041608324827700b40db836b06220ffc018833902764e4c28c9253085a05940ea81d7066a0bcc0bcc42705b105961b5842d060e08fc17380fd280e058c3e2809f015602a42009497066904ee0168031067208fc1ff82e701fa05e41848261085a05941659035027204ec04f80a90802249419a4165805a00c41ff81d502ca02a410882f3066905960ea833905ce03f409c84870f3e1e740b188170faa18ac162833502ca0abc1598430858b0bcc228820d080217fc24d426182f20c2411f83ff05ce03f40168261066a0bcc16281d5042204e4243879902c621b42288c2f0801084619a809f015608442178400858b0b9c11f81790612098419a82cb0cda40d40b181390276027ca4b840084c302a40eb87c4836f00c401681b704c2093c7d084eb22561ad419e8ce50c55098601681b705ea042489586b529da0a2431a83a7077e0f041ef890b01fa0b9c3ce87d504c2058c1078c9d22ba031c75741b7836e295c0db8259005a53b4056802d29da02ec08480091ca106de01694ed01760d0c1df81b705890d0e01694ed09fa0d0c196890b09da13d43cf879d102e1f5431586b519d2547227ec33d005a53b4056878e845313f428182290a0e3862278c6df0ec108ce2788393070e3cb20e3c1c70465097e118825f046902b605680a904c9102e0f5840a8c5307ac27680a91561188e311812f025636ca311ce4d025a36c230dc5f1268e19e22fdc5fb184515ae2b5816a8c332a3c3708aae8c1b3a04728812b1cc917e6276863b01522a822e4cc8b01fa2b322bec57d1dde3c041cb8efe8afb15f4784837f1de915f61c5857c8b873a7c74583811d29133626689a50cfe1a0480e45bd825a0e8c0978eca8b5f3eb43b98f9c8b33)) (q (ReplayFast.packedGroup 6 0x2d415482f3197208fc970816302e608341a481d524e2047207fcab3029203f433d8193027653b415381710406022c05580771b7e375402dcb99184d002e0cf800b1a72016c69b81470606040c0058ab706521fd442f87f1209a1e6c559906f2486303c830935b013e03cc2ff86b525362eb4a0582211669016e1a681470eae03fa005c34d02060594005867b00b634dc0a3830315660b8419487f30eee14c42549253017a1b742cf87290b5a469424e405ba5aa10da005c05b06420d34081814706062acc17083290fea217c0c288b70866002c27d87490e9e09b415b4185916e10cc27d8511224e45dc00c870901ae19343438fb50bfe1d2410a8f2b08e647f47d2405b80b60d320a3cab302ca040c0a38c1f06561fc4826879b20de490c607954720c24d6c5b5809f01e62fac35a85ff2816244c5824147863e05941a684fb043217445598b6b1d7a2faa081c1471a7234d40d98d37030a0c0c55983a509ee040c170819f224e32e492980bd2876476438387010c9a198c637809f0152007c5d6945303aa0c0c3f787c9277d051e0a381039a6a040c1a6819f03661324484418582ca305a0a3c19f224e05945fc8ab305c20c8c3f8879b1a6a0d340cf8ab305c2040c0d984572906051431988490bfa0b3438f9327293a051a081cab30366040c0e38cb903ae086c0c28d308437075c0e38cb905c251fc3cd87f110fe06cc0b28103030a30820ebc8dd038e32e40d98d3702060d346988d4d0a220c643b2864d03ae34bc94c88b7060e54da0ebc165182a031c18181031a62236427b92dd207a04f463683391755071e1708301038d06ce0b2834d033e1be45fc8ab305c206cc0e3d48b1a5506ce0cf8d35069a1d5c4844185a24e13220b2c19f156606141a688fb02ca06cc9e38d42836706140b293b51a7106161a68165063a174419587f10f362acc16f80a90e3e04e20b2cab3175a067c0b2818520da31ba0c2cab3033e059465c81851a6e0c0410d83330fe241343cd87ef104a1f641a6831b0aaa23ec2898321038e035c0d982cf28c208cc30b881109ba075a119cab3059e075c0ef823283af32e418081d68467530c12589ca838f08cc0e394c284671b8c63a894d2486303c9ad90610a12045c07a84b3014a0284300860b0d6e0d84241421b869a23ec69a41c7847a49da0c2ccb906424c2c06b81c72066043c1a6831b0a261d8c36e81df05c22c9c0c28230838f32e40a094fe82cb0d3418d855511f605946a189d103de0c0469b86f91971059619081c701ae0d3418d855503be03f41958b2f119a1fbc3f984d3099e13dc43687950886059465c86f91a6e12cca8a81371676033c4cf92de838f0d3418d85551b4634dc46c8d38833f34ec081c103175a0b24182939d0fe21e6c9dc8ab282072acc0e3810304360b140e3810318ea08cc6a18607156e52e460f4103956600a43f8879b033e0d34190824d19721fbc825927901ae040c69b84c10a1e08cc9cf8d34849b0d3412682f105ee091c01487f10f3641349218c0f26b6418404f80f30bfe1ad413a819f0afe42da178c2e3058a071c18283290fe20b3e3cd83c8858b0b14164c1c71a710b164ea8ab2838f0c1455981c7058a0c1c48c8d2a858b0d345598233060a4a647568d4c838f2d84119834d038e115c69a41c78466071c3198d34838f0d3428981c7049a013c264939e849b08cc69a41c784660d34290824d063634d4559830506420514a41871f05a200a44f182bd0fde133c5b281c6849b0d342908753049a05144249327247a19e434d424d846630742568bb0846723c4559421b860a3ab469741a99e263c5438e8f10834b184c2258686833f51fc695419789be138a037c50f0ded013e39f867b033e04ec0a6804f0e7e19ec0cf813b09f6131a027c73f0cf6067c09d92d5009e4a640cb8849268a13b48c886210c5a02ec15a85df06a61c7c0378733116a035c94884b10b8501be39f867b033e04ec96a8197056a177c39e873f0cf6067c09d92d5056a01bc2988984809f1cfc33d819f02764b5403782b50bbe013c298869c809f1cfc33d819f0276065c8c886210c5a212496a82b50bbe1cf445a804f06a64ff414e84590337270ca15404f809e1cfc33d819f0276065c8c8862d0c424b5415a85df0e7a22d4084806f09f61d348ba8849036a3bf439f867b02764a6405d92910afa0c1c7298e5f1cb6393c72a8d3b0aba1984a9d404f8e7e19ec0cf813b032e4644316862125aa0ad42ef873d116a042494c8849017606d403781c50932261477e819b0466013a0cbc19f0e7e19ec09d92d5056a177c0da929900de1ce40848197038a1a5c4c28efd0c66066c86e80bb05e21c7c027c3071ca6396472d8db1009e39520cbc73f0cf6067c09d92d50d860ad42ef806f032e129434b41978e7e19ec0cf813b00de1cbc27d873925aa042436186c9056a177c0da92990e36150c2d58513273e14cc05d845906a606a40d28197010a00141f284e9092a086c126828f89da2aec142c0a9176509367298e591c9a396c7308e4f072e436a10dc0bb04364d14111c4ed1d41086e095854d1cce39ac1a58e6c832f1cfc33d813b09f6144c2a1891124924a6405d85ab0b0604240da82230282050c24a81a109d20f94002809b261a0b643a381970e3e01e410d8de50c5e382c7168db91c6238bc1f782408437) (q (ReplayFast.packedGroup 6 0x184c22f418783ba1d8a0c2c2e105be295a0bdcad101fa323a0b9c17314ad05e6809830d1ff9053e2008fd71ffa0e0c71a413b80f204d2083c05b2829032620980c906be0ddc80941059c560cf47f340f98d4e220a075d06126b64ee42f240db83be0bdca0980ea819338847f38ff30a620c647f540b985fa05e2059c4c5273d02b66fd833d1f2902361cc8395066e0e347ce4065859a46ea02dc45908aa06cc0a7803100b60194046873f04de03e415c9439006202e411b82590426099417486bd00ee4f649558786811b19ec09d824f042202cc0824065806201940468289017602b40bd81850425023633d813b04de02e41ff4065861e00c439f826f05e64e4c0ef80c9017225c411b825900ca241a02dc14f0bba013c22a8459006206cc13782a900b6027c2918077011a37f406d88e9055d036e10883110a4601dc06d8deb24624d7414b8df71bae082c70184790161036e03b867b027650e40c381b90156069c5098279074d02360a7845908aa06cc027826f00b6027c18882f30552177401883cb076e4d5408393f723ca10d4046820f0d1e036c28b90b10332154a06dd53d0162535c004866e811b023401c81810e7a47bc29e85392a061c6202dc14f08b211540d9804f04de0aa4219867b027600c410882a722be016c1578077040a084c06d8311017e10c418942af8012371a153c2f300620cbc15380771b6a4d54a9e81071ca24fdc07e81871ce90a9e10282130792036c72888e9062509be01880bb015a08440bd820504260abc935890a82f7084403b8db526aa54f40bd8e5107a60f1a053c0a70ed906ce22c81b308aa02ec0568e868367116422a867b029e0bcc153830f03be0a249c982a10566010409d80c9a87209bc108928906861e7c40b80c90bfe06ca137c2cb078208dc137888b04b10a9e0a782a7029e0acc22a8459086619ec09d873f01f2031c1a1823701b60fca0a7c459029d0abe172820527ae0aba21ad403206600d401c91df12fa083a1dfc22f077d107e18d8513083d10c605d81df1dc510be70a83231c4110b671e8427871a385220dce3b071a384a209ce351c7a0d34710440b88163a7c74b83231d19102e2058e8b066e3a52205c34d071a3a22204c48b04990fee28e8663003106560ca834d06463f620cad011066e3f5207cc0f90329059e1fd923502ce3812200c40106fe08a46fa44019bf2002c7c943fb9f4a0d7c70243ef87de37e41af8f9a87df0d141bf8df687db018c8de43e9832e229a1efc01104fa20121edc00306b10e9622c83a487b31984721436b86d6023a1eac4b3275d040e08180cc879303f410943c781fa295a1dfc66512d90ed62628996874b12fc1f641f98b721b7c30484b3058e1ca40fc87c710ed0bb617782ed14ad0e8e1c38d1087430b8423e439f93ba0caa0eec1dd0ec90e76411820e8737112c30792a487333e5c7cf839786463eb21cacf95069a3e421bdc37b0b810e4e1bd83e887230dec29a400b8732002a1c7c39b00150e361cb800a871711140054389887a002a1c3c4bb00150e16227800a87070e5400543818726002a1bfc39f00150df6258800a86ef0e3c005435f871a002a1a6c38b00150d2e1c4800a86930e1c0054345870a002a19ec38300150cde1c0800a86470dfc005432186fa002a18cc3a300150c361d0800a860f0e7400542ff8b62002a178c5b700150b3e16e877c838f41e40e342c989e60bfa162c3b509710136602804c84f715c41e3424d897a00c211fc5d10061067e0cf875084734b54018423381321d2a114c391001505860b0874e8443035c97a80b0843b1bc449c421b8e4211cc2388f28842b3c8439084751f4508360ef82f3061e0b62101c61325ed07ee11c84e883af194c5a9407980f2002a086c5b902190496a0b82b6810f26f4382912d03f60f8c092406d8b5201b404341c3838648720e3c40b177d06ee99390e4835f12cc09a408f811e0f6c00541a3835e2a320cfc4fb0061064e1af800a830b0844082c0fd015a02ec018827a817302e405940f9834610b205cd4ed0552084407e8031021210c407c40b385e6084407e819f29b21e743ca81050c6a02e405989710aa6064c6ae800b030a5454153821c830b12a425980b106d22e9205cc1050c6a17fc10880fd033e53643ce87950552043c09180b101720fcc4ae841a817312cc8d740b3830a078408286350bfe084407e819f29b21e743ca879f102e02cc154830d026e02e40d9c0b507e502e610880fd006212cc05c80b0820b084407e819f29b21e743ca80b305520bcc1868031030a03240f08137037602e62ec821f012e033405c810500ba36c40558344833f13ac27b84f5033d069e10880fd044a04c43c9879b29b2242c275819f9f4210020c9c2a90166061410883f3032a242c3cf878927b10616153807704390326919820c81670bcc18681df12e202cc30f81df0c62069c0649072816718dc059417381fa2e0a0b8cd890d7a32420b2c44906b505260ff90d2828f327c4f280b680fb01f4005411d87b208a4005406b80d6462a081c4e90132052a07fc3d509ae002a016c48309aa1202005c02d001633da016c14d005902d6055849a805b00c40168ab3029203fc0f78d37016a0aa465c40b5805a052407f8ab32a8e1e640f78d3701fa12ac2ff879d0faa02d427b91e90566080a05acab305ce) (ReplayFast.packedGroup 6 0x13c4189402b8c82121a005c023001600ac70e8e27069238da015c02b061a0d2c7f6402b9ffe0ddc7f1402385e6002c7208ff506be4052005c0231c8204a4005802a82530844803402b85e64052011c34500560cec86e8fdd0376008c2bf8e70804743747c682372a8645e479f902500221ecc3d3819508021214094840f0afe3c347518f692432008c2ab853902d6439412a82c2846f43747c68367201e0dfc7ff83f7046e409413e925d044211d479f427d8b26100427484951e7e09f400887b5105e04a43768f0d2312406a0ddc1bb1fb90d164678fdc867700ac7078e37037715c41ed87ae805701e4707802b1c5e0c1c71383451c7e46246e9833b06ce0fdc11b9025037610042748495025637821a2c02b1c5e0c1c7138345204a0d5611b85a521ca000c1aa423786ce0fdc11b4345805638bc1838e270b5a233c1b383f721ba37c40dd846f080215fc2748e71092a07dc6f041bb8442497423a8de08057233c0ca857f1bce157c2478de1091a409424283ff080211bc2d6840f1b7a43740158df11ce200443d987a702d609540fb8e3f20be06ea0fbc71d09a506561b983710a720f6a0b3c3c52a7100e6254837d02ce00e40fb838d1fe20d140ca841b20050e36254834d071a0c1c7e38fe5083700ec1ab808500be128c0588395044107de0fb8e1f069a38ea0fbc35f06323fc201cc16700720c6481040399c8e138c0b380630b9e46e404291c9007210dc27c812b038a137c20d8591095e07dc4c68697098e439c6a644af882e0f248c38141046a131c5e28c31018e3aea20dc41b02ce12a42e78063239213e409584df092a02140028401029a12bc1ca84e907820fe447244df9e820e3479944af8b9e059c03191c909f217fc27184af0256137c15882ab02f6189c27d8a8115a62a4c18287be89f7189c07e892f192113e6787838d1df1137e1c38acf1b12361c49783a2886f3a941c68e8e8837437c1be80b101ae10dc42c84e302ce137c20d936703a5138e04580791c8d137e26f9003063238a226fc30706fe38ea0b3d1c502cd13767f9830d1c41135e32082b689ab061481f43ef862a097a159c3ef05663ff2269c6a3049d131e2638fb8899702b491a8088898f3edc33e8fba898b165c16f44c185e609921fac07122c20c3428d432f87ea18743de832e848f091c7cb8fad001637f225ac2bb096a0ada214c429041e2eca114d0fd06a654e41aa853926ea0472048c229012112fe1e583c0882b0d9c20a84e50781025605b80bb012a122a114c229060e12fa114c4c1068a08a47e244c189823f32234c469072e0e347f94397866e0e5a234cfc908d2130e1a68fda89830c8c7f044bf81220d341c68fc0897b0d9c84344bb8876110c6a644b98aea431a048c0911f963f0c1a48fd2812302447ef83371ff5024619083811fd100260488008852f0a5c004421b84360022137c26f001105460a880088963430c004425984b200221dac3b50011107e20f800887d30fa400443fb87f60022059c0b300110e961d28008895b229c00440c981920022255c77b001101b603680088937268c00444978fae0022245d1710011121e95c80088907265c0044197832e0022037c06f0011120624b800888fb141400441e383c6002223dc8e7001111ce28a800887870f0c00444718aaa0022234c77500111196439800888bf2214004445ba4a2002222cd3050011115e484800888ab263c0044453916e0022228d5370011113e4b18008888b5504004443da73e002221bd2ff001110d695d800888634a64004442fa2b60022216d1730011109e86580088803143c00443ff898200221f9c4bf00110f7e262800887a7144400443cb8a2600220a6c14d00110f2622b8008878f114c00443c18a6600221d3c52f00110e662968008872b13ec004436789f20022123c2471f2a0e3c6fd426584ca0022123c319084d005e537865d00724a9c12380168033002400c85f10a390d0e2948008867f074c1349166867b002427c859706cd0cbe1fa8313141a1d82189cdaf0dd633ba179c53100110ba6004811d08660322172c6811f750b7e2f582130bc50b4e03088608597175c28f42b98aee023a159cdfb06963e72103c05b13d10266a878ce28123026404890ca80a7014c8cb406980d24a6417d84fb16c21d3c67f85ff04323454103850d154602d4409881b20961e8c9c182bf0eb50abe0638c0a855340bc92142a780d2144c087811702960c5c658429788d2229a0ebc1d71699099613282970eea0e3c80942978632002c7ed4265885a38d20d9c5eb042642aa082c1b3020908fe18f823e84374a64027902c83f73f5c7f5833703a2404a0fbc1f704520e347d441f79f260c1c7cb40318a160c92004c031001207da056c2650159069e0d381fa842b086c10a42898c2a0c9a13cc899178909be27c91ea82a3165c2f585e724da1cc40a84105820a3f4212cc25904cb10bc1af800b1f9109663bd8775067a3faa127c59307bd084e2b881d10bb6093c20082131f4e3e4c6fc810523063c8c0948ee10a724654872424f849e07442ed81671f69093e29885d72a4902b60568f9c846f124c9484151867e05448e042138bb60e22108c3831c81082e36f82d2840b1a7419a80fe83bb061484441b7830a2f5a0d9c1b306420d2c70a41b39c420e0c7e441a7836e13a20ccc45b14ae))))) (q (q (q (ReplayFast.packedGroup 6 0x10c1e3842d0916271c01f820507c606040bf81670036098c4b280f105220c4415d4059836a07ec1e382230452007c2bc842d00b20eec1f984990cb9016602c820484470d9c1114229878e0d9c2cd83af0ae6007c111c3e10a4e474424b421d85c60b8454d421b800a1a720fdc1b5011607ec86e865c83f706d4a72859b080207ec2b9821a83f717a40fd85e684370dd486e94a2842715dc47b420b80c647e2103c331228108168de808e82770e1c09d41fb82ce10f20f0c3f307d1073e8448d52836f3eac1728fb681f307b425880f8833706cc26293e2830f166c16f41038416040a0accad10daa2a02081ccc70dd635aa02dc07b0cf1013e1e58482800b016c002804f05e60dcc02d804f000a0bcc12c83c900b643f2027c00505e60f2402d808b1416013c08181590d2626720acc05b079254e4234410380b60f24505805b01160f24081820f0d26061a081d0ed039e0dc2027c05b0792282c00282f3029a013c92d90ed0816040c0ac8370809f0014179814d0792016c027819b0d220564a9c8370833705341798005009e016c1e48a0b02b2066c34982230851066e02d8697030f0d5c1b8415980b60f24045953902b2177c2344159870e361c5e383a3108e353a027c05b0792282c1d38159009e44cc01d81031cfa3a041918e7a8207016c04583c9020505661e4805b0d1e114410d838709da10a2027c05b0792282c04580bd009e035c0ac869306ae102c10d85f9036e071a0acc1d10d2d013e027805b01160f2c24f846702b21a5c109816082b3016c1e495391416022c349840b0207086c1c381fa800b0e9c179810300b6437c1e583c9083a00148fb854307ca13a424a80370b31040e02d83c9119e0e9c17983cb0792016c08182c521d248d48bd94e50b360034001821f02b2124c1f2854b0e621c420acc4a128be132a081c05b09810366218804101b20ada07bc229011d00e601c8e32819b539405640b9a46a02b204bd34726a21c3a03dd253012e012403d814d0535025e07b80bd0d1a199c331831f24a601ec0a683d32726016c0a580970172007c47586ad043a203c102839927ea040a05cc0bd063e494c9c983d30c5a18c417e868505b20a3405c407b81ee0f4c9c9805b040e0fcc05e9253063e1894346807b07f615dc07f82a3053247940a5407b830e0f4c07b804902b2494c05e868d0cce081c1f98625063e12a40a6939300b6503438a826104961ab41b384e9081a12f4a1180ff05b601c49fa80cd2066043c09a87930f361e5403d82af1546344ca638ba080f71fcca1d807b172a4ee466a418787a603dc0249253017a199c331820707e60c7c31b82f70aa6061c35681e1033509861e983fb26a24d1c7a2871527c50876206835a840f0f4c02d83c101ee081c05e897d0cce1a340594207a4a6115c02d845301ee4d1c1e983c1272602f418f868d1e8a02cc22485d907a2023c9b1837901760a3c30641a19e261c8c78540f781ee0f4c2ea83fb0bc201240a682ba83370f4c1f28320822b04540638a74822b295c555811514e903de02d869e8093016c0b385dd0092368c1e18465040e02cea1590f11ee10126059805b02ce065c18b86ff01ee11541558299009103de07b80b30556066a07bc5dd02ce016c05983cb087a065c37f853901ed01262ee816700b60f2c0a584030091066e02d8167032e177402783cb0dfe0f040cd942b0a8a1bf422a82a50db1066e217836a820f32bc6658a91125e3322059c05b02ce013c0cd81a10166126c13e84eb0802087413082070bfe041c0a682b4820f059c02d81070936100410e826101760c6ca81822b0c1a0cd68d98108856b17e427686c513f23542059c19b034202cc29d85dd02ce016c40781ff28560e32059c5dd02ce016c22a82b5016650aca558167009e02c402d82070822041c1b7833504290dbe6c983b1042902ce2ee804f00b6151433482610d2a4d1c1e580b2856b17740b3805b03fe3dc20d0c19b0bba059c02d8141056a27941e5843d06de1154a5580f703420daa1b7c53b07b6203a15ac1410bba059c02d827d056a0de44eb83d1089210ba15ac05b02ce065c2ee845522ae0da41bb808f056a15d410342b582ce016c1d5849b009e053418d836f056a1b64040854b040e08c42a081e10c910dde0b3805b08aa177424d857b053a52ac7928d9286df0dbc13688c8833717740b3805b03360dec1cb837702390f6e4f2838c872f11542bd805b02ce00ec1c6c42f097d0dee2ee816700b60f441bbc3770b42041a1bbc5dd00b6281a0cdc5dd00b6066c37d8a06833717740b3805b0a76203c1e5843d053a066c1ad437186e23faa1b9c43301910dc61cb84c31fad0d7e0b590ef06f50d2e20484b08687059c23d433b8b0e16fc426801085ab0bcc80241958796052a0b3c2f30e760f7c1ff816705aa0cec8028e2b071e06547e8433b86760654108433b87060e0471e42119c2a0c347ed416787be0bcc39d831307fe0d0c108834b02ce00ec29e808523ce003c19d879686970c4c89f821085ab0ffc16a434585e63f9a19dc46d081d0c861cc84e884fb10041f983c08423084413e832107023fca108cfd10422401219bc3d3030d0c4e19b84dd06260d2c71e4337a00a3f9c1bb8e2a86270d2426e427d9fa23f241a48fda846f2c0c57d8aff141a2bd2108c3371fcd06ee1ca856e8253) (ReplayFast.packedGroup 6 0xe403191b9004e05043cb406d80da0ac4017806f2a7e22a4005806323922634002845d06ce0f9c86e8401092a13a41fc84c71eaa17247748ee51daa39441208ee680df00bc0b3800500de1172036c08b007300bc0b3803900da01be20083670782002c1328495247101b622e80f6805f1cc4036802f02a24f8c508806f08ba00fc8e2815100f2075c721406f82ce4714047406da38a00e60b38005011d00be0e681b5238a1cdc398800b02ce1c6c03c80391c8a37a4351802f1baa238405c4061810201fc00d4053862a2352025d45f09590116138824c80570adc36b802a80770b8403640338abe0d7a010c23714ad004600583b700c60ec41de8f2b008e01bc00891c306d6485c8de804b004247b401d812b1ffa3f5c7b38ea100663e2a01dcf071df63b4c7318edb006712ec1f5858b037219ec2d340119f6a3cac00583b7077a011c13e8fb700221c6c1ca806f06d204ac39180331e0e068425d84b908e500ce084864f252e00cc25d900a806701ec0e5826b054611cc5028a0711be17b4324401180160edc0238369077a3cac0089005009612ec327807b00923a9c81681cb04d600ea008c1b500160edc13e839500de011c1b4846f07620ef40088ffd1fae12ec33d8391109e1ffc3d388791d4202ec0f5937303963d9a008c00b036a3cac09580111e0e3bec8f681cb097611cc76d8ed3009212e42c580330aa23c4a008c1b50212193c0088fd11d2212ec0e5826b056240b403d803b91be281a008c55d0022533c1c8858b0cf612ec8f68f86802321444148392801700ec0138011001601141798598809724b47884045806e1074068403ba38a002a013c00b011607447d580111f6e0e047cc401180160044011c08b0b9e07447d28fb706923eaa008c00b2a72002c01d808500c2012c04581b523ce173c179835707ce1014008844506b2008c80a8feb1d8a3e2c8098ea11ece16240b487a50f62014a011c005041e3edc1a68279069a0bfc74c8f831ebe3fd40b482410f4a3fdc3d8936d2381004613d800b80460bcc0118f2b001616b41898011004e38ac1c08e150b5a0c4c0b384c90afe11bc2468e4721ba4394a578df320be07dc72240279e560e3c1868fd122f2403401391e12015009e186838f1fa215fc7b081bd02ce132423790dd03ee3e1a008c00b0b5a0c4c0118f2b0a7200441c7830d1fa248641fa40118b5a0c4c2d285a90b4215147158e431be6391c1c086811c2a0044722855b0e3a0cec01f90ed295d004629c854502ce4c9c36884c906a60e5425883fd0911002e702802300164014008919b22c10046011810522f2403486e8f870f5e3f440138f2b00fa458400882c30f6648dc12a87a70ad63d82005c00b008a0e0c7cc40458046466ca83400b87060844005910d07e9002e1c182110046059c79584c9062610042468485081e15fc810840d1d4e3dac86e80450015008e011808f8566053c04780ad019a40141bf8e3c819b0c641838e2a815b0acc0a7808f02f238d2047d4e508020f041b390fc808b3e3c2b281f102b5008e0568247000a3cac0449189008a03341be8387025a023c71e84131c8a10042bf83552696156c6f48e470e7a128401181ed02a6161c3518d811b0e042c3008255064d033603c8e34815b03341ae817501590336795817f02fa033400190e882ff3faca72846f000a061c38d8e351e5601f439887372032405c35190dd049e3e2a066c005283e02b40c380cd08020224398945f094105f60968e20807b00f4a5a80b682eb238404440d185e60232047c0d7089e02c2043c401010d01661be80d6808f0f1c068403f80ee38140da803f079647940a6805902960c5c02381670575011e0da804680b306d402c803f23ca47ec3cb408381ae53b4058406d85de349202fc1670991011e027808a807f011c036803b036a00fc02c808b0b8a020ca8483c5069e08d402f854f10ce034406b808f042903461b3827c811f0fbca4c4047861e01b401d81b5007e011c02c836701164d542e280832a120f141a780cb100e08d402f817f10ce0b5c58f825f0946085411080d108224d8c306406d829a06d402c806d082e173420f406d836a01648e5803f008e0f44036816705760c5400b406da39600fc0da8059008e0f440b38061237a125c272806d05760c5414a814a80db06d402c8061237a472c01f804707a2059c909822700da47b421f826d1f7a3e647db8fab1d0e3efc0db85870e3a06c2036c1b502ce0af2023c059216a011a02cc3c70115011e036804700b208d40e4859d062a06aa02cc5cd092e139402c808a80db022c2b68aa500b30f3c24140478a9e219c19e403f83f600fc1d6804e807f07ec02381b500da023c01f8059078e0d9c13e8498811f166c1d78427085a0f8449e920080db011c0fd83c700da0ebc1dc841480db023c0fd4059a95e109c27283bb0905011e0da83ed03f6016401f804700d9023e1e3807b0d3a16840658a0680db00fc0fd848300da528a02cc1fb077200fc02c806d090501661ba94a2808f0fcc24c94ae807f06d401f81fb0452082c0e1865c80870f2c274403f836a07ec11483c700b20db401f9217011d00fe0da853906da00fc02185a1078e059c0ba817d008e0f1c34e8180840b4c045694181849a11820bac1b523a2109c1f184e7029a0af415d8175290e0a442e3801a807f)) (q (ReplayFast.packedGroup 6 0x1b410d8005003e167c33480c100b73cac23c900d08463b1a00fc3cb0022000c1ae80d3002e0524036810501660e6403d8049003e054c235825109d203c406581630e25000e069806d043600447d285a10006003c86940038796034c7d280b30732016c03e80031275016e069806d04361684082805a82cb095c23640cb81a6032c086863300da012400b800509ce0f8c1fe80ff00c24f4c128864b01e20ab4151889e828b034c03d804902c900e6069806d00f601244248145247a00e20b4c3170329059612b929282c70a8c084416187961ac2059c3cb016600141e0801101a601b4086821b02b6084c2d08f7082b7034c036800507a2275c87840b38796151400283c101a6004403680b3021900461e5800501a60fcc0cb84a100221abc38281e106d20e94023806d00f60124086815326a20834a6182b68023056c069800503c20da402383f3074a01b400b801f021a086c0a58011005d056e069806d0209034e002800b02821e5c46b80d2807301243198849028a00e4993867882a7001450340db863a036a0a8c39502c1053e0b38364829700141654149800a118a098c3c7079904b600281fe82570a8400b4059829a0162009c049002504760248bc4821b11cc00b410b83fa005a082c0051409040e1ca821881ef005c52240eb802e2cc206ec017169903561ca913c81a3005c2f540cd959e3ab46a740498092008a064c3cb155e14343298191087229a405f831b0296043c06680c9058e0c24547821f01ae20c444788910f821e5442983d514ae136c51c40c987962abc329850d087202e4556819114d20c6c05f814b021e4ab40868891112628e43ee885f034a295c4d581df09b608f406440cd87962abc0c88a690636194c2868439017e052c08782bf05824ab40868891112628e43ee885f034a295c0ef84db019308c45478619050d02e6329844b0c1e425c15f911681332aac40f877910da2054826889310b602640648aaf0ca64ab405c82bf25da2ab204cca690132195c05c8aac81930c740648a5708e22ab4164839b1b4e027c51c80d514f903260d2864d08b102e61ca886d10b6112c0d28a57219244f2056d3b126f502664628a688123120c005408f84e60932036c5e1002d019e04c813080bf2a4c66a8cbf19463342012c017053a01bc920800310d5008608183a8802f0534047805f008e005c0128049057a0aec18a806700da4e4c0488021147e02a45a88b5304762cb2048c08f00be011c06b8017004a012415e82bb062a019c03693930122295c5d38ba117962f5c5e340918796023c02f804701ae10f4254806d0122344c5518077298e4ee405f879d054e50b2048c05f011e011c06b8509000a005c0128049057a0aec18a806700da061404884d517ae0c1432686950bfe361c3de8ace81230cac3f8879b002e01b49c986c11b15023e00b805f004a012415e82bb062a019c05d828f1d0d01b600b805f00920af400281ff0695019e00293ad03fe28144b64025804a01b4847840100ce017c1dc85d50b96012400b800507820c6c0a0897b0576469c382896907e101b602f80250772005c02483bd000a0c6c0ca84ef043e0aea012c05f002e01b43468085045608b418d804905760af419a826904ee095401281410b31009600b821722fa38147dc8f731eaa1594012406d800a01b2045c633090e08cc8964085800a037203ec00504fa0522037c00502c901b67d58fbb08423e9201cc0050d29005e0a68039002e2d4c00b806d160e4a3444b87f900522cb200bc06f00ee01b4042832b0fe21fd43cd904d0f7601f400b81ef2486303c9dc90610142029407980f50d6a1c8c0df81c102aa058c0b687a5000206340c48bfd16de111c5f7401780720f2c002801708f6362c042832b0fde412c1e58005002e11ec045407d810a0cac3f7904b00720f2c002801708f601f46c5808ba51a30d203ec06d00de021419587f30f2a545407993af021e1fc43cd947f209a1fbc170807700fa00e400b80050cf6490c9dc906126b6027c35a86bb0d6e17fc0458367007e105c0f991eb011a2f2c0b882f7049650f413a80f105760a4c879819500ba37ea046d04b060a14343ad81570831022e6a994bb18450216037807700da00e41e58005002e11ec042888f11261e243e5867b1816031c9ec8d150cee1d040aa818b03b6344c826879b20c21adc07540858072302c9468d1480df01f401c806f1a2101f6024805e80db2a8c19587ef209600e4569928d14d9005e00b806d1545005e0368b2d00fa01b401c8077181634541858085002e344c045808d19fe14ac9c182a90f320e2c82583f32552035a046c03f04ae0f62045c4f701160f141f980d72552223c3cd904d270604fc9ad8cff013e17fc216401780ee0014218801702823814a448796810b0bbc1758d1308622e8203ec06d02ce3442037c32b0fde30cc3598d8880db12a401c832b0fde1fcc825879500da4ebc087801780ee059c002800b1c0a0fcc1b282bb0d3a1a7c18b82d3002d01b6583928d16a5017e0458005011e002c0b3805f02460aea01cc00500f6494c045808f0016124402f402f800a3d1434682b8804f3ec4774812b1e4d008e0b3802f004e00e408e8023012101666d180588073059c01780270072018e0468875001500e62198027005e059c0644027804e4974005402780da) (q (ReplayFast.packedGroup 6 0x33c40ef88e3195500262218acf00be022c0158d6909ee2cbc64080cd18520c0c063813d207a0ce400440cd89ee2cbc640906d198e0c04066402b80be022c651882701560e840158c4f119a01dc020906d1635022e8168253065a02bc5f1405f863e08fc238902d119a32040578b8a80370c7c22d808b0b3e006c7d54017821a005a001c00300bd00ee001803a824f0f2c25e41258006131208cc003097504561e58342821b000c0cd401987960062085c3cb0769041e00181b2820b000c2e440f180060662077c00309b103b61e5848081d3000c0f1401d80060072072c00307ad03661e5893a81a70f2c47740cb800641aa060c3cb049102ce1e588708163000c437409d879644b204dc00319d9025e0018dac812b000c6c240918006232a045c3cb0ec9021600186448107000c323407d800633aa03dc0031a1d01be0018bc480db000c668406b8006360a032c0031861018e0018acc80c3000c6c0405b800635c202bc003191501560018bde80a7000c5544049800629ca022c00315d100e60018aea8067000c33a402f8006353200dc00305e60f1c16f80178036005a004c4f7165e208404f902d198e3204180833313f240f467187f10bfe1ad403b879b00122d0a015caed137233ba010c0031d5a2bac4868af0803f000c2fb8670803712dc007401780c60ba2008c19306fa3faa007c3cb0121003646987bd23b21fc435a85ff013e1e6c004d5552815001e087800a800b011c005400381a601b400b80050006001c086821b025a00241a5831b028204ac00683f3008e09f408d802f0176138448e8060801b034c001814100da086c035808480130024024814d056d002600380d300da086c0018017000a06740a081230232498403581e5023e01840988650800f0f2c00680090006050c069806d002e00140078057000e02ec5cc814b024e043410d9207041243dc2ca846d0be60c82003c0050006034c036800d001e015c0048007079610f41b3800301a601b403590d3068e15148a184e8800f000c0a6800901a6042c0a3811906ce003c0a1800700da005c0028131012a17cc903816105b20a8c17e400f81a64e14086400d80060504002879680130014069827d07e601b403d810d02b60da40a94007829a034c086800301a600e40028141086202ec00b80070102364a003c0070006050c06983a5028200e421880bb00da005c00280e527fa015c093828b00360a64151818300120b6404e82db0e8e139c4b584a504360f2c2188039001a001423d84a90006043c069807b002e1934a998071026a1e4c3ca879b0fe6003c0b98627268a51fc121400f81a601b402481a902720452006c0d300da0124816854d035100261ca82d1013603b424340078006050c2188049002a001c0078119056e12c417c862103d225d2001c3cb01a601b403d8017036a0124002867b002202cc1cc821b020a000c0048015000e003c0378b9907ca462c07f81cb038a00340a982571eaa160c29c859f004210c427481e901d203bc103913701ae00ac12a801e80430f2c069806d00f600340a9800901820054082800307ca2e64086821b01660e64024861b20fe13a4074814d009205a425a400d8012034c03680050006001c037800f0022086c8c580ff002e0714024807b021a04b4006814d010608ac06c809700a602fc0588b990c9a17fc0108f2b022e0a0c083843b1d350086058850901a601ec0248021025211341768914801b0d2c252810908d641c2004c3cb001a002400180d300da086c0598399002201ec0b4875d02ca13a2006c00901a604342ff801100f60124006843101620534026832f01a601ec0248011004b1c4c7df400d8012000c069810d00da086c03d861b0006034c036821b00120434316802500f601240088713002e06d433d800d059a121c0a680d701760adc44f8255069601142c185a11eaa44dc00fc03303cd00360ca800301a601b410d8009020a02cc1cc801100924fac3ae816105b20be417a82b680130f2c00180d3021a01b4082821b01660e6403d8049025a00241178a65115e00341a5862d094a022c43882f509ad0036069801101660e640868003001229940b0807b00da086c08288af045e012400b800d053e010404b400d8796004406980b307320434001800914ca058403d806d043604144578017001a50dc02a81d2801b034c036821b025a012400b814b077e083415b40098796034c0968003021a01b4082821b01660e640088049002e00241dd807d0932003403281d307ca15e443884e90a9e0574354848726a2201c092400981a6000c008807b0092005c002800908620104058871300b6007a041c3cb117d007e069807b0092004438980031ff2034c03d8049000a008421d8f9a8013034c0968003021a02cc1cc8049002e00240ae80830696129400f82b681070f2c00180d300da04140868017000a19242bb80ff00ab020449d401f87960c3c22782f50d5249240d3400981a6004403d804902d21c4a001c3cb01a601b4082821b01660e640088017000a042c0a4808300060d74098801f019604b4004805b00aa096c438400981a601b403d8017045e1a144578009078a0cfa065c3cb01a6007c008807b00da086c12b846d021a0514001835d0106001402d840d0013034c0368017000a03fc0048060803f000c06980110106) (ReplayFast.packedGroup 6 0xcac3f8904d0f360b84014804f008e0f1c06b8bd713e6362c27b9243181e1d14a52809f0142029407a85ff0c16180435b842d08860d841d68fe68053008c006832b0fe21e6ca3f82e1039d008e689800d194633fc004800b001a07bc0028023078e319401480d70056345436f815f08864024058900c8057002c0154029808e008e0058009001a07bc1c3803901a204940838c6527c60a8c68a815f204e32c2002c005001a344c9da8ba0800b00245d3800d06561fbc3f887f50fe620943cd87890f2a4e0c0118029015226bc05184cf09a23544016800501ae2f5c6c5831f24a61b7422180d308fd00b6006812f0886037a014cba71792008e004800d06561fc43cd9383276a2ecc27b904d294a1adc9ad86010c1617fc92180a1013e303c07a80fb0fe61e543f78825122e110c8448bcb002e043c09d83c7085a0d44137811f0a822e5406b84b30dc60d840164017801603cc8198017017e3684671400d804601ec006806b278e01ba006c0090046003402b81ef00d50036004800b03d6008c01d800d00d613dc19587ef0fe21e6c826938324864d6ca52809f0bfe1adc35d820f011a02540bb82ba801b008c01d806b09ee0a8c0368301001a50ea011c07b008200fc004800b020a015c1ca8103012a2834014830513c6016c3f787f31d5a2504267904b0f2a00bc04f92cd0046421431f847d0dc20fcc21686d700da0d44043403f80820bec11f809500520c143f78ead209600bc842863f0d8e00fc06e816f27564a340324041801201ec170804100ae01bc11f89af012a133c27a8a0d064a10ac017805b0dba01b40fa803f05460372020cebd00dd008e0048387004500e6004838505e20b548094031895638aa008c795000b002402380110009008e03c813680433a84009c2f31d390046087813a80171c6c004c14d00123444004800b0022011c011401180260534008814d004204640098239006201dc689852b055100c60758b2b19462cca010c013029a0ac4008c6270212319467f8011088201ea008c2e719fe02ac0088e630bfe02ec06a8d12802705345514011a70649ac05a400b80220534004800b1546004c6518cfe802733fc68980af001f01a45d0400b829a0024551814d0012003c00580ed1a25003e008814d01ae00240098c0f0c4e003c68a899900420a94658402184aa13dc1778443029a54d43758051111e4134158935b165a182c300909b007e16cc350832680271e8c444906100224d6c300860b0f32412c221814d01ae14240b380090016003c1e3815f13323454834875519621ba437282a505560c9c415862702122cb44178f0300ee1bb41124011829a002403d400b8712002a004c009002200240098119004202ec041803103ba00e46a8804101ca2f9c0d68af080834f341018b9b1372295a01cc03103ba06140a680390082071c6d180bd279a494c06b864d05061b7408b830113e22c9c12e87ef0fea05543ec885f0d0e1a24078860b0c020124a3940418082490c9da879b177e1fc49e683331725010604180bb01e23aa201cc3dd09da1602018c02f0062211c08e4031805e015402281ad084a0c1418080e5279a01f2010c0090026053402c80d700424f34018802f007201144dc807c8073494c37a86dd063e02f417193cd00720c04036403986521fbc03687d9022e09741408057047a032a018c0210012494c37a86dd029a0464009805901d24f3418f80bd01ae00e46a8804115220c0408b825d13e200c453f40419aa213fc92986dd017a19349e6831f008213dc82786010c162cbc194903d0fde1fc43fa87d902ae1e6c42f8c0f027e1a24079809f0092315413484a68093045c1228b26807319349e6928300723ab4020c301000500e654d8301022e09748148a8b00631fbc3bf80ca8043002400980310042422402f82dd05c60b841528a8a8043008401c8ac71ada13dc59782a5190900e601c80ad15e100e665180ab119a0a946564031805e00c446e8038806300bc0a680090026046402c80d7060a06440458ead008a024402482e309e6010415280f700ae4b44a0489f9006201dc3f886b90d7e18143748ce3073e038c41680c3018a029a045c009029a004c02c80d70a12040403640599b460164152808b005e025c182809b1d5a011204dc2a5005e01b46d182a5012e13cc171850d060a0954a1d88d31d5a0c9482187f1012216343738659209a0a243a24097807226e404d408b80be0086010808b1996328c54e408b860224346a9405fa11234f429b821c80b3368c02c40219ada33cc180802080b3016402f802f00ae022c0228477012d022e03189d50129017e02f84ff039d017e02f808b05c202ac84488cd1959022e5458dc115e1017e65180b915a50166082934502f6328c05c81a280374d14307817a802708e408a801b00b210d400980d50d6a017a030c08129e9017e2ff81090866017c96987851dd9017e0178057020a0b3c40d80b500c5016600d82390176042402c854d1d0d016605d828f1cc5006e0768022801f4f346d1816708be003c03c8a0100b238d2008c10b0045002603084430012006c008402b85ee0c7c1b39253097e03a419b84910009005e17983c7002d004656782e121123622005c00b01ae49740c983450021002656782e1211200246b58ead194602bc41380ab060236bc5f28c51119a)))) (q (q (ReplayFast.packedGroup 5 0x74009801b01ae00040068d1517421b7c054801f096217fc0fc8b2d0546009200fc00d0212189c2218f06803b000400e8b6100120bac17082e705820afc009801b01ae00345be8ba9255218244488af50fba49dc1518b90803b002417082e705820afc009801b01ae12cc08c803100ee00746848c6316564aa444887dd24ee0a8c657401d8012006c06b84b3023202ac01080bb05c20066034800080270024000801b000a006400e80d709660034081823f004602ec75081090026398c2258362803b002c1ca83c7017a494c2cf862501fe03e41fe834f0be202ca00cc00b000200740dd823f24a6007c00c82b6803f002c0f686a702a100762d6801b01ae0004006801d0012345436f84432135007600484b306561fd43f9885f0eee110c345872b0bfe1ad40f6401b8012003400d838700720074004800d003601e41c38385006100768e2801b8016006c00e814302820484091811b056e0aec00082f9049a12c4133857505b217d404289590402018200ec3f3003a0224000808f0211007600f83bd03a2464c00e401f80360fcc0008395001a009c01b804b28be0da41db804308a6007c266930f002a4d8a013c3f3003600741db811912b5007600583f30036000425684a308ce007415d915f02d21c34306805d0046485c1ce401d80360fcc14b8001039601fc04080d9003a183401182fb12dd00761f9801b000202ec0738103043e00cc026801d004d008e0558284803b007475680ee8037011c002c009001a0e1c1c28fb505e63eaa001cb61000300342218009001a008c016802906561fcc3bb87950fe21e6c3f787d905c200140f5802f0dba000c39387290b7216d400d83c7007627ac5a8803f00ce04cc09c807300ea02840208f61226a1e9400081110226335438580d6808305bc0848ee0807f2d444f586b505c203cc07e80fb01ea05ec151816f01b633547b091cd186a0ecc0b5823d04fe1e943c0818f03b2000201dc009005a0034011832b0fe61ddc01786dd00061ca42dc801b078e00a43ca87f1209a1e6c3f782e109ee490c6078745013e005c2ff867d085a09bc0878351026a1504067950101ad006e011832b0fe21e6ca3f904d05c2354427b8c0f00361d12001c0090052008c19587f10f3651fc3fa87bb209a0b8400284b301ae1c2c01d8d51000613dc0f79243181e1d14a52830118f2027c079801b025e1c8c51184a6807712a4027802c805f494c014401b81e6008c006832b0fe21e6ca3f80050036354459e82a309ee490c0b78003013e0c04253402d8012002c014800d070e043401c40298012008c19587f30f2a00a4003c007027500a6004800d0046) (ReplayFast.packedGroup 4 0x34081800500c6000452b80bd0c9a04241958eed0fea190c9a2400d800a000456980631b822a02001c003000b0004551400380122d84000800315a6295c980850101ae00443f940038016000411f925300c604242218eed0536005a000c009001a000400d80d7096600140098071003a0f1c001832b0fe61e5409b81af01fa045c007823f24a6114c62b85bb029e1272007c009001a000c00d80d7002601c419587f30f2a06bc08b810f05c22f5c66b8169017e110c67140038012004c038801b01ae12cc000800318ca03f409b87930f36028c0074003801200041ca801b0026007417c80d70966006400a8003001a110c0104015806a522401e80b7002a0f8c0938093018211b416c809d03964d62001c0a91742000c00ec0090036035c259800d003a02ec011801f0896008200fccff00120074011801300e2006c06b8001001a0b845eb83a1119a354c11f8c78803b002400980710036035c000800d00320b845eb83a10206354a009c0090036035c009801d003e2f5c19587f10f364e0c6a98009001a007c19587f10f821fbc412801b01ae00745eb8013096600045b08bcb01523af44d78c91099e13441a08cd711c6075407085ff033e1ad4151840716a5007e00c80090036035c259801f0176008c08c8020803f002c0048005078e)) (q (ReplayFast.packedGroup 2 0x40314007801200140058a25000d002e0048005001a00040058047040a035a005c00d001612a4027400b800a000c000800d078e002c004802b24a6056432a400d800600040028ad1157602b403140038002003c0018aa1001a08fc005800900a60264064400f801a08fc0008ad32676018a006c0030002) (q (ReplayFast.packedGroup 1 0x1c0008a570016001419587ef0fe21fd4825904d10be003400186110ed644e4343868b099e1c7432692cd017a2b4a001c00100062b42006c4430017) (ReplayFast.packedGroup 0 0x14d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31108 : (runProg 6 (evenMask 217) (s31108,get4 s31108 0) p31108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h39 h42 h64 h72 h76 h78 h79 h80 h88 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u92 := (R (R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88) u128 128)
  have good : Claims4 f s31108 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7805,(R u1 Z18 1)⟩,⟨Z1131,Z4684,Z1131,Z1131⟩,⟨Z1960,Z5527,Z1960,Z1960⟩,⟨Z2736,(R (R Z6825 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z183,Z3875,Z183,Z183⟩,⟨(R Z1383 u28 28),(R (R (R Z5120 u42 42) u78 78) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2213,Z5622,Z2213,Z2213⟩,⟨Z2846,(R (R Z6975 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z476,Z4306,Z476,Z476⟩,⟨(R u29 Z1554 29),Z5325,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5719,Z2382,Z2382⟩,⟨Z3037,Z7259,Z3037,Z3037⟩⟩,⟨⟨Z933,Z4491,Z933,Z933⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨Z2574,(R (R Z5847 u42 42) u106 106),Z2574,Z2574⟩,⟨Z3361,Z7598,Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z7842 u64 64) u128 128),Z35⟩,⟨(R Z1171 u24 24),Z4718,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1983 39),Z5550,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2762,(R (R Z6855 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z249 8),(R Z4128 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u92 Z1440 92),(R Z5139 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2238,Z5645,Z2238,Z2238⟩,⟨Z2893,(R (R Z7021 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z556 79),Z4346,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,Z5354,Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),Z5745,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3060,(R (R Z7334 u24 24) u88 88),Z3060,Z3060⟩⟩,⟨⟨Z969,Z4532,Z969,Z969⟩,⟨Z1837,(R (R Z5457 u42 42) u106 106),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z5863,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3456,(R (R Z7655 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1260 29),(R Z5082 u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5576,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2781,(R (R Z6877 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z303 8),(R (R (R Z4164 u42 42) u78 78) u106 106),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u29 Z1469 29),(R Z5161 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2274,Z5674,Z2274,Z2274⟩,⟨(R Z2970 u42 42),(R (R Z7144 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4406,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5385,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z5782,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7386,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z4595 u42 42) u106 106),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1857,(R (R Z5488 u42 42) u106 106),Z1857,Z1857⟩,⟨Z2651,(R (R Z6736 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3528,Z7733,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1333 u28 28),(R Z5100 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5598,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u39 Z2807 39),Z6915,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4188 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1503 29),(R Z5184 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z5697,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,(R (R Z7230 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4449,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1782 39),Z5409,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2527 49),Z5809,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4659 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5505,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2673,Z6774,Z2673,Z2673⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7814 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1141,Z4690,Z1141,Z1141⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨Z2744,Z6840,Z2744,Z2744⟩⟩,⟨⟨(R Z191 u76 76),Z3879,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u92 Z1388 92),(R Z5124 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2220,(R (R Z5633 u42 42) u106 106),Z2220,Z2220⟩,⟨(R (R Z2865 u24 24) u64 64),Z6992,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4318,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1566 29),Z5334,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5724,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3043,Z7272,Z3043,Z3043⟩⟩,⟨⟨Z942,Z4503,Z942,Z942⟩,⟨Z1825,Z5439,Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R (R Z5851 u42 42) u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3395,Z7612,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,Z4726,Z1187,Z1187⟩,⟨(R u39 Z1998 39),Z5556,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2769,Z6861,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z261 8),(R Z4136 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u92 Z1446 92),(R Z5144 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2242,Z5650,Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4354,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5362,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2468 80),Z5751,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7341 u24 24) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z980,Z4552,Z980,Z980⟩,⟨Z1844,Z5463,Z1844,Z1844⟩,⟨(R u113 Z2617 113),Z5868,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3491,(R (R Z7661 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨(R u93 Z1286 93),(R Z5086 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2045 8),Z5580,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2785,Z6884,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z340 79),(R Z4172 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1477 29),(R (R (R Z5172 u42 42) u78 78) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5678,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2983,(R (R Z7176 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4418,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1735,(R (R Z5397 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R (R Z5796 u42 42) u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7492,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z1025,Z4608,Z1025,Z1025⟩,⟨Z1861,(R (R Z5492 u42 42) u106 106),Z1861,Z1861⟩,⟨Z2659,Z6754,Z2659,Z2659⟩,⟨Z3536,(R (R Z7740 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1344 92),(R Z5104 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2122 109),Z5606,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z6924,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),Z4268,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),(R Z5188 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5701,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3016,(R (R Z7234 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z906,Z4464,Z906,Z906⟩,⟨Z1799,Z5417,Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z5814,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨Z1091,(R (R Z4664 u42 42) u106 106),Z1091,Z1091⟩,⟨Z1936,Z5509,Z1936,Z1936⟩,⟨Z2678,(R (R Z6805 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3595,Z7776,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,Z7821,(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),Z4697,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z5538,Z1969,Z1969⟩,⟨Z2749,Z6844,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1392 92),(R Z5129 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2225,(R (R Z5637 u42 42) u106 106),Z2225,Z2225⟩,⟨Z2872,(R (R Z7000 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z515 12),Z4334,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5342,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2411 109),(R (R Z5735 u42 42) u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3047,(R (R Z7282 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z954,Z4510,Z954,Z954⟩,⟨Z1829,Z5443,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z5855,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3417,(R (R Z7643 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),Z4732,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2002 39),(R (R Z5568 u42 42) u106 106),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2773,Z6865,Z2773,Z2773⟩⟩,⟨⟨Z272,(R Z4146 u78 78),Z272,Z272⟩,⟨(R u92 Z1454 92),(R Z5148 u78 78),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u12 Z2251 12),(R (R Z5656 u42 42) u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2939 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4364,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5369,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u80 Z2479 80),Z5760,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u92 Z3087 92),Z7356,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z986,Z4567,Z986,Z986⟩,⟨Z1848,Z5469,Z1848,Z1848⟩,⟨Z2634,Z6714,Z2634,Z2634⟩,⟨Z3498,(R (R Z7669 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3797,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1299 93),(R Z5091 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2050 8),Z5585,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u39 Z2793 39),(R (R Z6905 u24 24) u88 88),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4176 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1486 93),(R (R (R Z5176 u42 42) u78 78) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R (R Z5689 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2993 u106 106),Z7212,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z830,Z4435,Z830,Z830⟩,⟨Z1751,(R (R Z5401 u42 42) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2518 113),(R (R Z5800 u42 42) u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3209 u125 125),(R (R Z7505 u24 24) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u92 Z1035 92),Z4616,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1865,Z5496,Z1865,Z1865⟩,⟨Z2664,Z6758,Z2664,Z2664⟩,⟨Z3563,(R (R Z7747 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3857,Z141,Z141⟩,⟨(R u92 Z1348 92),(R Z5110 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2197,Z5611,Z2197,Z2197⟩,⟨(R Z2834 u103 103),(R (R Z6947 u24 24) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4288 u42 42) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1527 93),(R Z5192 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z5706,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3028,Z7249,Z3028,Z3028⟩⟩,⟨⟨Z921,Z4475,Z921,Z921⟩,⟨(R Z1812 u103 103),Z5425,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z5839 u42 42) u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3327,(R (R Z7573 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1114,(R (R Z4668 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1945,Z5515,Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6813,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,Z7785,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7832 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1161,Z4711,Z1161,Z1161⟩,⟨Z1974,Z5545,Z1974,Z1974⟩,⟨Z2753,Z6849,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3946 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1396 92),(R Z5135 u78 78),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2232,Z5641,Z2232,Z2232⟩,⟨(R Z2889 u88 88),(R (R Z7008 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4342 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1592 93),Z5347,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5740,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3051,Z7311,Z3051,Z3051⟩⟩,⟨⟨Z960,(R (R Z4525 u42 42) u106 106),Z960,Z960⟩,⟨Z1833,Z5449,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z5859,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),(R Z5077 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2033 39),Z5572,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2777,Z6870,Z2777,Z2777⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4155 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u92 (R Z1463 u76 76) 92),(R Z5156 u78 78),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u12 Z2261 12),(R (R Z5665 u42 42) u106 106),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2953,(R (R Z7112 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4387,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5377,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z5772 u42 42) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u92 Z3094 92),Z7371,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z993,Z4583,Z993,Z993⟩,⟨Z1852,Z5477,Z1852,Z1852⟩,⟨Z2646,Z6724,Z2646,Z2646⟩,⟨Z3506,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,(R Z5096 u78 78),Z1327,Z1327⟩,⟨Z2073,Z5592,Z2073,Z2073⟩,⟨(R u39 Z2801 39),Z6910,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4183 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5180 u78 78),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2306 45),Z5693,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2997 u106 106),Z7221,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4443 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1762 u106 106),Z5405,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2523 49),Z5804,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7525,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4652 u42 42) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1869,Z5500,Z1869,Z1869⟩,⟨Z2668,Z6769,Z2668,Z2668⟩,⟨Z3572,Z7757,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3866,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1374,(R Z5114 u78 78),Z1374,Z1374⟩,⟨Z2209,(R (R Z5618 u42 42) u106 106),Z2209,Z2209⟩,⟨(R Z2839 u103 103),Z6965,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z465,Z4294,Z465,Z465⟩,⟨(R u93 Z1533 93),(R (R Z5320 u42 42) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z5713,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3032,Z7255,Z3032,Z3032⟩⟩,⟨⟨Z928,(R (R Z4487 u42 42) u106 106),Z928,Z928⟩,⟨(R Z1817 u103 103),Z5429,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z5843 u42 42) u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3335,Z7590,Z3335,Z3335⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4672 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1953,Z5522,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3619,(R (R Z7796 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7806,(R u65 Z19 65)⟩,⟨Z1138,Z4686,Z1138,Z1138⟩,⟨Z1962,Z5530,Z1962,Z1962⟩,⟨Z2738,(R (R Z6827 u24 24) u88 88),Z2738,Z2738⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3876,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1384 u28 28),(R Z5121 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2214,Z5623,Z2214,Z2214⟩,⟨Z2852,(R (R Z6979 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z484 u42 42),Z4310,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u29 Z1555 29),Z5326,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z5721,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,Z7265,Z3038,Z3038⟩⟩,⟨⟨Z934,Z4492,Z934,Z934⟩,⟨Z1822,(R (R Z5436 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2575,(R (R Z5848 u42 42) u106 106),Z2575,Z2575⟩,⟨Z3370,(R (R Z7604 u64 64) u128 128),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R (R Z7845 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),Z4720,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1984 39),(R (R Z5552 u42 42) u106 106),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2763,Z6856,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z251 8),(R Z4130 u78 78),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u92 Z1441 92),(R (R (R Z5141 u42 42) u78 78) u106 106),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2239,Z5646,Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z7022,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4347,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z5356 u42 42) u106 106),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5746,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3066,(R (R Z7335 u24 24) u88 88),Z3066,Z3066⟩⟩,⟨⟨Z970,Z4538,Z970,Z970⟩,⟨Z1838,Z5458,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z5864,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3458,(R (R Z7658 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1266 29),(R Z5083 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5577,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2782,(R (R Z6880 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z4165 u78 78),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R u29 Z1470 29),(R Z5162 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2276,Z5675,Z2276,Z2276⟩,⟨Z2973,Z7148,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4408,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5387,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z5784,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7387 u64 64) u128 128),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z4596 u42 42) u106 106),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1858,(R (R Z5489 u42 42) u106 106),Z1858,Z1858⟩,⟨Z2652,Z6742,Z2652,Z2652⟩,⟨Z3531,Z7734,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1335 92),(R Z5101 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2095 45),Z5599,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2815,(R (R Z6916 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z429 u13 13),Z4254,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1504 29),(R Z5185 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z5698,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,(R (R Z7231 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z883,Z4451,Z883,Z883⟩,⟨(R u39 Z1783 39),Z5410,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2528 49),Z5810,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7546,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4660 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5506,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,Z6777,Z2675,Z2675⟩,⟨Z3591,Z7771,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7816 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),Z4691,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,(R (R Z5535 u42 42) u106 106),Z1966,Z1966⟩,⟨Z2745,Z6841,Z2745,Z2745⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3880,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u92 Z1389 92),(R Z5125 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2222,(R (R Z5634 u42 42) u106 106),Z2222,Z2222⟩,⟨(R (R Z2866 u24 24) u64 64),Z6994,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4322,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1568 29),Z5335,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),(R (R Z5732 u42 42) u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3044,(R (R Z7277 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z943,Z4504,Z943,Z943⟩,⟨Z1826,Z5440,Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R (R Z5852 u42 42) u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3397,(R (R Z7617 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,Z4727,Z1190,Z1190⟩,⟨(R u39 Z1999 39),Z5558,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2770,(R (R Z6862 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z262 8),(R Z4140 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u92 Z1448 92),(R Z5145 u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2247,Z5651,Z2247,Z2247⟩,⟨(R u113 Z2928 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4358,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5364,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2470 80),(R (R Z5754 u42 42) u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z983,Z4555,Z983,Z983⟩,⟨Z1845,Z5464,Z1845,Z1845⟩,⟨Z2626,Z5869,Z2626,Z2626⟩,⟨Z3493,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨(R u93 Z1287 93),(R Z5087 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2046 8),Z5582,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2786,(R (R Z6889 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u79 Z343 79),(R Z4173 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z5173 u42 42) u78 78) u106 106),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2293 u76 76),Z5679,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2985,Z7182,Z2985,Z2985⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4426,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1736 u42 42),(R (R Z5398 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2515 113),(R (R Z5797 u42 42) u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7496,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u92 Z1029 92),Z4611,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1862,(R (R Z5493 u42 42) u106 106),Z1862,Z1862⟩,⟨Z2660,Z6755,Z2660,Z2660⟩,⟨Z3540,Z7741,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1345 92),(R Z5106 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2128 109),Z5607,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,Z6926,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z446 65),Z4270,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1508 29),(R Z5189 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z5703,Z2329,Z2329⟩,⟨Z3018,(R (R Z7235 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z907,Z4466,Z907,Z907⟩,⟨Z1800,Z5421,Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z5815,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R (R Z7556 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z1095,(R (R Z4665 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1937,Z5511,Z1937,Z1937⟩,⟨Z2679,(R (R Z6806 u24 24) u88 88),Z2679,Z2679⟩,⟨Z3596,(R (R Z7781 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R (R Z7822 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1146,Z4699,Z1146,Z1146⟩,⟨Z1971,Z5541,Z1971,Z1971⟩,⟨Z2750,Z6846,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1393 92),(R (R (R Z5131 u42 42) u78 78) u106 106),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2229,Z5638,Z2229,Z2229⟩,⟨Z2878,Z7001,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z516 12),Z4335,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1583 93),Z5343,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z5736 u42 42) u106 106),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3048,(R (R Z7291 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z957,Z4512,Z957,Z957⟩,⟨Z1830,Z5445,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z5856,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3433,(R (R Z7644 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),(R Z5074 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,(R (R Z5569 u42 42) u106 106),Z2030,Z2030⟩,⟨Z2774,Z6867,Z2774,Z2774⟩⟩,⟨⟨Z283,(R Z4148 u78 78),Z283,Z283⟩,⟨(R u92 Z1457 92),(R (R (R Z5150 u42 42) u78 78) u106 106),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u12 Z2252 12),Z5658,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2942 u125 125),(R (R Z7083 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4366,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1659,Z5371,Z1659,Z1659⟩,⟨(R Z2482 u128 128),(R (R Z5769 u42 42) u106 106),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u92 Z3088 92),Z7360,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z988,Z4575,Z988,Z988⟩,⟨Z1849,(R (R Z5474 u42 42) u106 106),Z1849,Z1849⟩,⟨Z2635,Z6715,Z2635,Z2635⟩,⟨Z3500,(R (R Z7671 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,(R Z5092 u78 78),Z1304,Z1304⟩,⟨Z2067,Z5586,Z2067,Z2067⟩,⟨(R u39 Z2795 39),Z6907,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4178 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1489 93),(R (R (R Z5177 u42 42) u78 78) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R (R Z5690 u42 42) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,(R (R Z7214 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4436,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1759 u106 106),(R (R Z5402 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2519 113),(R (R Z5801 u42 42) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3211,(R (R Z7506 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z1038 u88 88),Z4619,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,Z5497,Z1866,Z1866⟩,⟨Z2665,Z6759,Z2665,Z2665⟩,⟨Z3564,Z7748,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3860,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u92 Z1349 92),(R Z5111 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2198,Z5612,Z2198,Z2198⟩,⟨(R Z2836 u103 103),(R (R Z6958 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z459,Z4289,Z459,Z459⟩,⟨(R u93 Z1528 93),Z5314,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5707,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,Z7250,Z3029,Z3029⟩⟩,⟨⟨Z922,Z4479,Z922,Z922⟩,⟨(R Z1813 u103 103),Z5426,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z5840 u42 42) u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3328,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4669 u42 42) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,Z5516,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R (R Z7786 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3679,Z7834,(R u65 Z31 65)⟩,⟨Z1167,Z4712,Z1167,Z1167⟩,⟨Z1975,Z5546,Z1975,Z1975⟩,⟨Z2754,Z6850,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z239 65),Z3963,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1402,(R Z5136 u78 78),Z1402,Z1402⟩,⟨Z2235,Z5642,Z2235,Z2235⟩,⟨(R (R Z2890 u88 88) u128 128),Z7014,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4343 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5349,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2435,Z5742,Z2435,Z2435⟩,⟨Z3052,Z7322,Z3052,Z3052⟩⟩,⟨⟨Z962,(R (R Z4526 u42 42) u106 106),Z962,Z962⟩,⟨Z1834,Z5452,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z5860,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,(R (R Z7652 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,(R Z5078 u78 78),Z1200,Z1200⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5573,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2778,Z6872,Z2778,Z2778⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4156 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u92 (R Z1464 u76 76) 92),(R (R (R Z5158 u42 42) u78 78) u106 106),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u12 Z2262 12),Z5666,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2957,(R (R Z7113 u24 24) u88 88),Z2957,Z2957⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4395 u42 42) u106 106),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5380,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z5773 u42 42) u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u92 Z3098 92),(R (R Z7376 u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z999,Z4584,Z999,Z999⟩,⟨Z1853,Z5478,Z1853,Z1853⟩,⟨Z2647,Z6725,Z2647,Z2647⟩,⟨Z3512,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1328 u28 28),(R Z5097 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5593,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2803 39),Z6911,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4184 u78 78),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1500,(R Z5181 u78 78),Z1500,Z1500⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5694,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R Z2998 u106 106),(R (R Z7226 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4444 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1763 u106 106),Z5406,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2524 49),Z5806,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7530 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4655 u42 42) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1870,Z5501,Z1870,Z1870⟩,⟨Z2670,Z6771,Z2670,Z2670⟩,⟨Z3574,(R (R Z7758 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3868,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1375,(R Z5115 u78 78),Z1375,Z1375⟩,⟨Z2210,Z5619,Z2210,Z2210⟩,⟨Z2840,(R (R Z6972 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z470 12),Z4295,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1535 93),Z5321,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z5715,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3033,(R (R Z7256 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z930,(R (R Z4488 u42 42) u106 106),Z930,Z930⟩,⟨Z1818,Z5430,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z5844 u42 42) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3337,Z7591,Z3337,Z3337⟩⟩,⟨⟨(R Z1121 u24 24),Z4677,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1954,Z5523,Z1954,Z1954⟩,⟨(R u113 Z2726 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3620,Z7797,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R (R Z7807 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1139,Z4688,Z1139,Z1139⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨Z2742,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3877,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1385 u28 28),(R Z5122 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2217,Z5624,Z2217,Z2217⟩,⟨(R Z2863 u24 24),(R (R Z6980 u24 24) u88 88),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4312,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1557 29),Z5330,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5722,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3041,Z7266,Z3041,Z3041⟩⟩,⟨⟨Z936,Z4500,Z936,Z936⟩,⟨Z1823,Z5437,Z1823,Z1823⟩,⟨(R u49 Z2576 49),(R (R Z5849 u42 42) u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,Z7606,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R (R Z7848 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1173 u24 24),Z4722,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1987 39),Z5553,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2764,Z6857,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z258 8),(R Z4131 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u92 Z1443 92),(R Z5142 u78 78),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2240,Z5647,Z2240,Z2240⟩,⟨(R u49 Z2902 49),Z7025,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z558,Z4350,Z558,Z558⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5357,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5748,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7336 u24 24) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z972,Z4542,Z972,Z972⟩,⟨Z1840,Z5459,Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z5866,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3488,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1267 29),(R Z5084 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2043 8),Z5578,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2783,(R (R Z6882 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R Z4167 u78 78),(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u29 Z1473 29),(R Z5163 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2285,Z5676,Z2285,Z2285⟩,⟨Z2976,(R (R Z7157 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4411,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1712,Z5388,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z5787,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z1023 92),Z4599,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1859,(R (R Z5490 u42 42) u106 106),Z1859,Z1859⟩,⟨Z2653,Z6744,Z2653,Z2653⟩,⟨Z3533,Z7735,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1336 92),(R Z5102 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2096 45),(R (R Z5601 u42 42) u106 106),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2817,(R (R Z6920 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R Z5186 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z5699,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R (R Z7232 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z894,Z4456,Z894,Z894⟩,⟨(R u39 Z1784 39),Z5411,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2529 49),Z5811,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7549,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4662 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5507,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2676,Z6799,Z2676,Z2676⟩,⟨Z3593,Z7774,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R (R Z7817 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),Z4692,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z5536,Z1967,Z1967⟩,⟨Z2747,Z6842,Z2747,Z2747⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3881,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u92 Z1390 92),(R Z5126 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2223,(R (R Z5635 u42 42) u106 106),Z2223,Z2223⟩,⟨Z2867,Z6995,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4326,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1580 93),Z5337,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5733 u42 42) u106 106),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3045,Z7278,Z3045,Z3045⟩⟩,⟨⟨Z944,Z4506,Z944,Z944⟩,⟨Z1827,Z5441,Z1827,Z1827⟩,⟨(R u49 Z2586 49),Z5853,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3399,Z7618,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z4728,Z1193,Z1193⟩,⟨(R u39 Z2000 39),(R (R Z5566 u42 42) u106 106),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2771,Z6863,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z263 8),(R Z4142 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u92 Z1450 92),(R Z5146 u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2248,Z5652,Z2248,Z2248⟩,⟨(R u113 Z2933 113),Z7049,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4359,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5366 u42 42) u106 106),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2474 80),Z5756,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3081,Z7353,Z3081,Z3081⟩⟩,⟨⟨Z984,(R (R Z4563 u42 42) u106 106),Z984,Z984⟩,⟨Z1846,(R (R Z5466 u42 42) u106 106),Z1846,Z1846⟩,⟨Z2628,Z5871,Z2628,Z2628⟩,⟨Z3495,(R (R Z7667 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),(R Z5088 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2048 8),Z5583,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,Z6901,Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4174 u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R (R (R Z5174 u42 42) u78 78) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5687 u42 42) u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2987,(R (R Z7203 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4429,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1737 u42 42),(R (R Z5399 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2516 113),(R (R Z5798 u42 42) u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7500 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u92 Z1030 92),Z4614,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1863,Z5494,Z1863,Z1863⟩,⟨Z2661,Z6756,Z2661,Z2661⟩,⟨Z3542,Z7742,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1346 92),(R (R (R Z5108 u42 42) u78 78) u106 106),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2133 u106 106),Z5608,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2828,Z6930,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4276,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),(R Z5190 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z5704,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z908,Z4468,Z908,Z908⟩,⟨Z1801,Z5422,Z1801,Z1801⟩,⟨(R u113 Z2549 113),Z5816,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,(R (R Z7568 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1101,(R (R Z4666 u42 42) u106 106),Z1101,Z1101⟩,⟨Z1940,Z5512,Z1940,Z1940⟩,⟨Z2680,Z6811,Z2680,Z2680⟩,⟨Z3613,Z7782,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R (R Z7826 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),Z4704,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,Z5542,Z1972,Z1972⟩,⟨Z2751,(R (R Z6847 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1394 92),(R Z5132 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2230,Z5639,Z2230,Z2230⟩,⟨(R Z2887 u128 128),Z7002,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z520 12),Z4336,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1590 93),(R (R Z5345 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),(R (R Z5737 u42 42) u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,(R (R Z7292 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨Z958,Z4515,Z958,Z958⟩,⟨Z1831,(R (R Z5447 u42 42) u106 106),Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z5857,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3434,(R (R Z7645 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1197 u88 88),(R Z5075 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2031 39),(R (R Z5570 u42 42) u106 106),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2775,(R (R Z6868 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z292,(R Z4151 u78 78),Z292,Z292⟩,⟨(R u92 (R Z1460 u76 76) 92),(R Z5151 u78 78),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨Z2259,Z5660,Z2259,Z2259⟩,⟨Z2946,(R (R Z7095 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4372,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5375 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5770 u42 42) u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3092,Z7362,Z3092,Z3092⟩⟩,⟨⟨Z989,Z4576,Z989,Z989⟩,⟨Z1850,Z5475,Z1850,Z1850⟩,⟨Z2639,(R (R Z6719 u24 24) u88 88),Z2639,Z2639⟩,⟨Z3503,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,(R Z5093 u78 78),Z1307,Z1307⟩,⟨Z2068,Z5589,Z2068,Z2068⟩,⟨Z2796,Z6908,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z366 8),(R Z4179 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1490 93),(R Z5178 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R (R Z5691 u42 42) u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2995 u106 106),(R (R Z7215 u24 24) u88 88),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4441 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1760 u106 106),Z5403,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2521 113),Z5802,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z1042,Z4620,Z1042,Z1042⟩,⟨Z1867,Z5498,Z1867,Z1867⟩,⟨Z2666,(R (R Z6763 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3566,Z7752,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3861,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1358,(R Z5112 u78 78),Z1358,Z1358⟩,⟨Z2199,Z5615,Z2199,Z2199⟩,⟨(R Z2837 u103 103),(R (R Z6959 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z460 12),Z4291,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1530 93),Z5316,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),Z5708,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3030,Z7251,Z3030,Z3030⟩⟩,⟨⟨Z926,Z4480,Z926,Z926⟩,⟨(R Z1814 u103 103),Z5427,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z5841 u42 42) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3331,Z7588,Z3331,Z3331⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4670 u42 42) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1948,Z5518,Z1948,Z1948⟩,⟨(R u113 Z2714 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3617,(R (R Z7790 u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z7836 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1169 u24 24),Z4714,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1976,Z5547,Z1976,Z1976⟩,⟨Z2755,Z6851,Z2755,Z2755⟩⟩,⟨⟨(R Z244 u77 77),(R Z4125 u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1406,(R Z5137 u78 78),Z1406,Z1406⟩,⟨Z2236,Z5643,Z2236,Z2236⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z554,(R (R Z4344 u42 42) u106 106),Z554,Z554⟩,⟨(R u93 Z1594 93),Z5350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u64 64),Z5743,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3054,Z7323,Z3054,Z3054⟩⟩,⟨⟨Z967,(R (R Z4527 u42 42) u106 106),Z967,Z967⟩,⟨Z1835,Z5454,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z5861,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3454,(R (R Z7653 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R Z5079 u78 78),Z1254,Z1254⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5574,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2779,(R (R Z6873 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z4162 u42 42) u78 78) u106 106),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u92 (R Z1465 u76 76) 92),(R Z5159 u78 78),(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R Z2263 u42 42),Z5671,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2959,(R (R Z7116 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4396 u42 42) u106 106),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5383 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z5779,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3099 u128 128),(R (R Z7382 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,Z4587,Z1005,Z1005⟩,⟨Z1854,Z5479,Z1854,Z1854⟩,⟨Z2649,Z6726,Z2649,Z2649⟩,⟨Z3517,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1329 u28 28),(R Z5098 u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5596,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u39 Z2804 39),Z6912,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4186 u78 78),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u29 Z1501 29),(R Z5182 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z5695,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R (R Z7228 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z5807,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3237 u61 61),Z7533,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z1065,(R (R Z4656 u42 42) u106 106),Z1065,Z1065⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5502,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2671,Z6772,Z2671,Z2671⟩,⟨Z3575,(R (R Z7762 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3873,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1380,(R Z5116 u78 78),Z1380,Z1380⟩,⟨Z2211,Z5620,Z2211,Z2211⟩,⟨Z2841,(R (R Z6973 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z471 12),Z4296,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1552 u78 78),Z5322,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2363 109),Z5716,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3034,Z7257,Z3034,Z3034⟩⟩,⟨⟨Z931,Z4489,Z931,Z931⟩,⟨Z1819,Z5432,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z5845 u42 42) u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3339,(R (R Z7596 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1127,Z4682,Z1127,Z1127⟩,⟨Z1956,(R (R Z5525 u42 42) u106 106),Z1956,Z1956⟩,⟨(R Z2731 u125 125),(R (R Z6823 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3632,(R (R Z7802 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7811 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1140,Z4689,Z1140,Z1140⟩,⟨Z1964,Z5532,Z1964,Z1964⟩,⟨Z2743,Z6839,Z2743,Z2743⟩⟩,⟨⟨(R Z190 u72 72),Z3878,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1386,(R Z5123 u78 78),Z1386,Z1386⟩,⟨Z2219,(R (R Z5632 u42 42) u106 106),Z2219,Z2219⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4314,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1564 29),(R (R Z5333 u42 42) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z5723,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3042,(R (R Z7271 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z941,Z4502,Z941,Z941⟩,⟨Z1824,Z5438,Z1824,Z1824⟩,⟨(R u49 Z2577 49),(R (R Z5850 u42 42) u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3393,(R (R Z7611 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7851 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1186,Z4724,Z1186,Z1186⟩,⟨(R u39 Z1996 39),Z5554,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2768,Z6858,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z260 8),(R Z4132 u78 78),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u92 Z1444 92),(R Z5143 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2241,Z5648,Z2241,Z2241⟩,⟨(R u113 Z2921 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4352,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5358,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5749,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7339 u24 24) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z979,Z4546,Z979,Z979⟩,⟨Z1841,Z5462,Z1841,Z1841⟩,⟨(R u113 Z2616 113),Z5867,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,(R (R Z7660 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z5085 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z5579,Z2044,Z2044⟩,⟨Z2784,(R (R Z6883 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z4168 u78 78),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1474 29),(R Z5164 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5677,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2979,(R (R Z7172 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4416,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1734 u42 42),Z5389,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2513 113),Z5788,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,(R (R Z7489 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u92 Z1024 92),Z4607,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1860,(R (R Z5491 u42 42) u106 106),Z1860,Z1860⟩,⟨Z2654,(R (R Z6752 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3534,Z7739,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1337 92),(R Z5103 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2121 109),Z5603,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2818,Z6922,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z440 65),Z4266,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1506 29),(R Z5187 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z5700,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3012,(R (R Z7233 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z897,Z4458,Z897,Z897⟩,⟨Z1789,Z5416,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z5813,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3263 u125 125),(R (R Z7551 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4663 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨Z2677,Z6801,Z2677,Z2677⟩,⟨Z3594,(R (R Z7775 u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7818,(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),Z4696,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨Z2748,Z6843,Z2748,Z2748⟩⟩,⟨⟨(R Z218 u13 13),Z3882,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u92 Z1391 92),(R Z5127 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2224,(R (R Z5636 u42 42) u106 106),Z2224,Z2224⟩,⟨Z2869,Z6999,Z2869,Z2869⟩⟩,⟨⟨Z512,Z4333,Z512,Z512⟩,⟨(R u93 Z1581 93),Z5338,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R (R Z5734 u42 42) u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3046,Z7281,Z3046,Z3046⟩⟩,⟨⟨Z953,Z4508,Z953,Z953⟩,⟨Z1828,Z5442,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z5854,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3403,(R (R Z7622 u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,Z4730,Z1194,Z1194⟩,⟨(R u39 Z2001 39),(R (R Z5567 u42 42) u106 106),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2772,Z6864,Z2772,Z2772⟩⟩,⟨⟨Z267,(R Z4144 u78 78),Z267,Z267⟩,⟨(R u92 Z1452 92),(R Z5147 u78 78),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u12 Z2249 12),Z5654,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2934 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4362,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5368,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u80 Z2476 80),Z5759,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u92 Z3082 92),Z7354,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z985,(R (R Z4564 u42 42) u106 106),Z985,Z985⟩,⟨Z1847,Z5468,Z1847,Z1847⟩,⟨Z2633,Z5872,Z2633,Z2633⟩,⟨Z3496,(R (R Z7668 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),(R Z5090 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2049 8),Z5584,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2792,Z6904,Z2792,Z2792⟩⟩,⟨⟨(R u8 Z354 8),(R Z4175 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1485 93),(R (R (R Z5175 u42 42) u78 78) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R (R Z5688 u42 42) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z7208,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4431,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1750,(R (R Z5400 u42 42) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2517 113),(R (R Z5799 u42 42) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7503 u24 24) u88 88),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z1031,Z4615,Z1031,Z1031⟩,⟨Z1864,Z5495,Z1864,Z1864⟩,⟨Z2662,Z6757,Z2662,Z2662⟩,⟨Z3543,Z7746,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3855,Z139,Z139⟩,⟨(R u92 Z1347 92),(R Z5109 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2189,(R (R Z5610 u42 42) u106 106),Z2189,Z2189⟩,⟨Z2831,(R (R Z6931 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4280,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1510 29),(R Z5191 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z5705,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z7248,Z3026,Z3026⟩⟩,⟨⟨Z920,Z4472,Z920,Z920⟩,⟨Z1811,(R (R Z5424 u42 42) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R (R Z5838 u42 42) u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3326,(R (R Z7570 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z1102,(R (R Z4667 u42 42) u106 106),Z1102,Z1102⟩,⟨Z1943,(R (R Z5514 u42 42) u106 106),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6812,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3614,Z7784,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R (R Z7831 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1148,Z4708,Z1148,Z1148⟩,⟨Z1973,(R (R Z5544 u42 42) u106 106),Z1973,Z1973⟩,⟨Z2752,Z6848,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1395 92),(R Z5133 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2231,Z5640,Z2231,Z2231⟩,⟨(R (R Z2888 u88 88) u128 128),Z7003,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4341 u42 42) u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5346,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5739,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3050,Z7307,Z3050,Z3050⟩⟩,⟨⟨Z959,Z4520,Z959,Z959⟩,⟨Z1832,Z5448,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z5858,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3439,(R (R Z7646 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),(R Z5076 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2032 39),(R (R Z5571 u42 42) u106 106),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2776,Z6869,Z2776,Z2776⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4152 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R Z5155 u78 78),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u12 Z2260 12),Z5662,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2947,(R (R Z7110 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4384,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5376,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z5771 u42 42) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u92 Z3093 92),Z7364,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z992,Z4579,Z992,Z992⟩,⟨Z1851,Z5476,Z1851,Z1851⟩,⟨Z2645,Z6721,Z2645,Z2645⟩,⟨Z3505,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1316,(R (R (R Z5095 u42 42) u78 78) u106 106),Z1316,Z1316⟩,⟨Z2070,(R (R Z5591 u42 42) u106 106),Z2070,Z2070⟩,⟨(R u39 Z2797 39),Z6909,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4180 u78 78),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R Z5179 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),(R (R Z5692 u42 42) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2996 u106 106),Z7218,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4442 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,Z5404,Z1761,Z1761⟩,⟨Z2522,Z5803,Z2522,Z2522⟩,⟨(R (R Z3233 u61 61) u64 64),Z7522,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4651 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,Z5499,Z1868,Z1868⟩,⟨Z2667,(R (R Z6767 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3570,(R (R Z7753 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3864,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1360,(R Z5113 u78 78),Z1360,Z1360⟩,⟨Z2203,Z5616,Z2203,Z2203⟩,⟨(R Z2838 u103 103),Z6962,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z462 12),Z4292,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1531 93),Z5318,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),(R (R Z5710 u42 42) u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3031,Z7254,Z3031,Z3031⟩⟩,⟨⟨Z927,(R (R Z4486 u42 42) u106 106),Z927,Z927⟩,⟨Z1815,Z5428,Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R (R Z5842 u42 42) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3333,Z7589,Z3333,Z3333⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4671 u42 42) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,(R (R Z7793 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3682,(R (R Z7839 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1170 u24 24),Z4716,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1980 39),Z5549,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2757,Z6854,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4126 u78 78),Z247,Z247⟩,⟨Z1412,(R Z5138 u78 78),Z1412,Z1412⟩,⟨Z2237,Z5644,Z2237,Z2237⟩,⟨(R (R Z2892 u88 88) u128 128),Z7016,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4345,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5351,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2457 u16 16),Z5744,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3055,Z7326,Z3055,Z3055⟩⟩,⟨⟨Z968,(R (R Z4528 u42 42) u106 106),Z968,Z968⟩,⟨Z1836,Z5455,Z1836,Z1836⟩,⟨(R u113 Z2612 113),Z5862,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3455,(R (R Z7654 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5081 u42 42) u78 78) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2038 39),Z5575,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2780,Z6875,Z2780,Z2780⟩⟩,⟨⟨Z300,(R (R (R Z4163 u42 42) u78 78) u106 106),Z300,Z300⟩,⟨(R u29 Z1468 29),(R Z5160 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R (R Z5673 u42 42) u106 106),Z2273,Z2273⟩,⟨Z2964,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4399,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5384,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z5781,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,Z7383,Z3158,Z3158⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z4594 u42 42) u106 106),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1855,Z5480,Z1855,Z1855⟩,⟨Z2650,(R (R Z6730 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3527,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1330 u28 28),(R Z5099 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5597,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u39 Z2806 39),Z6913,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4187 u78 78),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1502 29),(R Z5183 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z5696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3005,(R (R Z7229 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1770 39),Z5408,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2526 49),Z5808,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4658 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5504,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2672,Z6773,Z2672,Z2672⟩,⟨Z3578,Z7769,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨(R Z1382 u28 28),(R Z5118 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2212,Z5621,Z2212,Z2212⟩,⟨Z2843,(R (R Z6974 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z473 12),Z4303,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1553,Z5324,Z1553,Z1553⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z5718 u42 42) u106 106),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3035,Z7258,Z3035,Z3035⟩⟩,⟨⟨Z932,Z4490,Z932,Z932⟩,⟨Z1820,Z5433,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z5846 u42 42) u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3341,Z7597,Z3341,Z3341⟩⟩,⟨⟨Z1128,Z4683,Z1128,Z1128⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨Z2734,(R (R Z6824 u24 24) u88 88),Z2734,Z2734⟩,⟨Z3633,Z7803,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31108 ok31108)
