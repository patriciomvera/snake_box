import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s37942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 8707538824106122330132) (lf 57349)) (node (lf 53330676293663) (lf 98966247473176) (lf 8781623057767711047736) (lf 53330676293663)) (node (lf 8389140541) (lf 1134999473396236328) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 1130533261190987832) (lf 1925283) (lf 1925283))) (node (node (lf 40133315338245) (lf 3359103) (lf 118757322850326) (lf 40133315338245)) (node (lf 128104447402149) (lf 83570400542744) (lf 1153051262549065832) (lf 128104447402149)) (node (lf 12027736542807803314182) (lf 7084369478396991160372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 107212987547678) (lf 1062977062656868384) (lf 6420178585566483398790)) (node (lf 12282388627) (lf 12214403126) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 8781478916191355863048) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282224791) (lf 684626313029550096) (lf 9002902911963730853926) (lf 12282224791)) (node (lf 1515577) (lf 810734801861902366) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1130511268676403222) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 666610812324053006) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3440975) (lf 7969741118750436147220) (lf 1597579)) (node (lf 29140078370853) (lf 8264852997332330070040) (lf 8560181070686570725444) (lf 29140078370853)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 140754334285892) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325701) (lf 774708756306296856) (lf 1153040261929697302) (lf 92919001325701)) (node (lf 3020251147) (lf 10603839518) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 9298077846437966217268) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 8559964864919107715080) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731940489) (lf 864785697394393132) (lf 107763145932836) (lf 9731940489)) (node (lf 101716973740181) (lf 14227767368) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1130512367248523272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852466233) (lf 8707836055084459556872) (lf 7852466233) (lf 7852466233))) (node (node (lf 48930482233365) (lf 138548129792016) (lf 135252279214136) (lf 48930482233365)) (node (lf 3825639449) (lf 918821192918990878) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 127553751547936) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 7231871352502177021966) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 7969885233938512265236) (lf 10000343173)) (node (lf 1368103) (lf 9297933715856727310360) (lf 8781713136357328388164) (lf 1368103)) (node (lf 1441187619047669792) (lf 7822230230848925761582) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6912794663) (lf 140754334449752) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 13087703092) (lf 13153894432) (lf 1155085)) (node (lf 130303739125901) (lf 138549740404776) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 100063074959414) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662171752) (lf 6125057697579801018376) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516071190675) (lf 878301994975412276) (lf 1153029267752779812) (lf 99516071190675)) (node (lf 1499191) (lf 15033303136) (lf 1499191) (lf 1499191)) (node (lf 16577519767) (lf 1044920335097200652) (lf 16577519767) (lf 16577519767)) (node (lf 141304224719085) (lf 8559928838321111941132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280507017) (lf 7822194185559232315408) (lf 17181491270) (lf 119307280507017)) (node (lf 864792845495992488) (lf 774711502401011752) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6375989279) (lf 1130522264866586662) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 8560117990604973473806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 1153055654958497812) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 8264961083723387158552) (lf 1153052359779008582) (lf 8486322021408760414342)) (node (lf 1728707) (lf 954858784151896110) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 1130538762775740532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891648401540) (lf 15033983072) (lf 140749836845088) (lf 918828891648401540)) (node (lf 11142328850567594819598) (lf 112161863598126) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1835212) (lf 1008922871206674504) (lf 1835212) (lf 1835212)) (node (lf 7852679221) (lf 1153012773199069192) (lf 7852679221) (lf 7852679221))) (node (node (lf 10256524826167014998022) (lf 105564055650368) (lf 118758396592166) (lf 10256524826167014998022)) (node (lf 135802102669491) (lf 774706002561171486) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 882790749048438804) (lf 6510288921) (lf 6510288921)) (node (lf 17249042624) (lf 7969822179145682452492) (lf 17249042624) (lf 17249042624))) (node (node (lf 1302559) (lf 954842291477479440) (lf 134156391448686) (lf 1302559)) (node (lf 1548443) (lf 819747496393097256) (lf 1548443) (lf 1548443)) (node (lf 141302345474265) (lf 16846225512) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424567) (lf 9002983963562884136974) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 882786895388737556) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 112160387203096) (lf 8781695115361749106744) (lf 53330676293649)) (node (lf 12953559221) (lf 1134999473396514856) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 140754334187576) (lf 1876069) (lf 1876069))) (node (node (lf 40134926082057) (lf 3473791) (lf 17181098006) (lf 40134926082057)) (node (lf 101716168319113) (lf 9298113859841822457880) (lf 1153055660595642472) (lf 101716168319113)) (node (lf 48933166964805) (lf 9297978767246163886132) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 81372987424776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206245908614) (lf 774711505823563816) (lf 140753326932000) (lf 783713206245908614)) (node (lf 31339638579237) (lf 123157516910646) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771155) (lf 1130481580922486792) (lf 134704738771155) (lf 134704738771155)) (node (lf 974903) (lf 8560172030501967134728) (lf 974903) (lf 974903))) (node (node (lf 18143619768341) (lf 9297843639466133225488) (lf 1153040263003439142) (lf 18143619768341)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130531059885998102) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 882783596853854222) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3391829) (lf 118757188632596) (lf 1089541)) (node (lf 99517413531813) (lf 7084306412609045069848) (lf 1153030369411907652) (lf 99517413531813)) (node (lf 516127) (lf 954857684640268332) (lf 516127) (lf 516127)) (node (lf 15906676901) (lf 1130531063107223622) (lf 15906676901) (lf 15906676901))) (node (node (lf 756683911430455428) (lf 107212584845336) (lf 11006148640) (lf 756683911430455428)) (node (lf 15772000427) (lf 138549069316126) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 8265096207105371308084) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 738665108095631368) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 94568939372588) (lf 129753378816036) (lf 10134659219)) (node (lf 103916265447589) (lf 13690847308) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352199) (lf 1130531058946473992) (lf 14564352199) (lf 14564352199)) (node (lf 1693418338862694456) (lf 8707908112678497615880) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31338296188937) (lf 711647910793822224) (lf 127556503011396) (lf 31338296188937)) (node (lf 3825541145) (lf 86868935426078) (lf 3825541145) (lf 3825541145)) (node (lf 8389369933) (lf 17181925408) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 107761669537806) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 8707836061681529323540) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 783709903281045528) (lf 1153056757691367492) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 819750794525327406) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 1099005862830047336) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270329483274) (lf 12886237248) (lf 15838576672) (lf 9887797121270329483274)) (node (lf 1062952877763674276) (lf 105564659515436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832738445) (lf 105560633049152) (lf 14832738445) (lf 14832738445)) (node (lf 202317723697256) (lf 7969732104954111623176) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 117108257235077) (lf 954870335466537012) (lf 8560262117887677497380) (lf 117108257235077)) (node (lf 30239992635415) (lf 6420223629252828135454) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004269683425430) (lf 16845488142) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445872513900345131228) (lf 1044912086343483404) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007061) (lf 783705504831881232) (lf 134154915053656) (lf 119309428007061)) (node (lf 864792845361676440) (lf 783718699374067752) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826975) (lf 1130537658029604902) (lf 1826975) (lf 1826975)) (node (lf 3391789) (lf 1153022669206519822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3473785) (lf 882787994900365334) (lf 9597689991)) (node (lf 22542605918217) (lf 864774696573861912) (lf 8781695132953935151192) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 7822338317239982850094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 140754334695542) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43432789811215) (lf 16912769148) (lf 1062957271447273504) (lf 43432789811215)) (node (lf 131404458746023) (lf 11677859886) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 1135030259721961544) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 118756383326216) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893331) (lf 13086867528) (lf 135251071254566) (lf 10268893331)) (node (lf 101717107859607) (lf 9297933719155262193694) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 1044920335634071572) (lf 14564368537) (lf 14564368537)) (node (lf 141304157438144) (lf 8560172032700990390284) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572064459407374) (lf 9298077826646756917264) (lf 17181868148) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 8265006128515753967656) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 15973179502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473723) (lf 9003056021156922195982) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1062930883167911956) (lf 1335429)) (node (lf 10625756967207516176400) (lf 10201464856) (lf 9003074058645175894072) (lf 10625756967207516176400)) (node (lf 16980091061) (lf 783720900679024684) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 1130522266879852612) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869319544422404) (lf 10939924496) (lf 7305793441184017317910) (lf 79791760605869319544422404)) (node (lf 828755251310133384) (lf 92369580261406) (lf 9076897093423981297774) (lf 828755251310133384)) (node (lf 48933166964745) (lf 8265006135112823734324) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127590605) (lf 8707529810309797806088) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143082831885) (lf 819747502097350696) (lf 91270471270436) (lf 18143082831885)) (node (lf 31339638464533) (lf 112163071557696) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 1130485978969063432) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 1153029265873731592) (lf 7986913385) (lf 7986913385))) (node (node (lf 18143619768329) (lf 98965710602256) (lf 1153052357631524902) (lf 18143619768329)) (node (lf 31339772715033) (lf 864777995108745246) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1269792) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 1107963581577822222) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 99517413499013) (lf 6420241640352802766872) (lf 9002983993249698086980) (lf 99517413499013)) (node (lf 12819292335) (lf 918828889500385324) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 140754334302278) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 13087522846) (lf 140748494503968) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 100066832859176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153092) (lf 864791189248278582) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449731119) (lf 882780298318970888) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 17181212708) (lf 14161207443)) (node (lf 134702591025301) (lf 138552156323916) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967054487) (lf 1130538755527983112) (lf 14967054487) (lf 14967054487)) (node (lf 2056435) (lf 8781713103371979554824) (lf 2056435) (lf 2056435))) (node (node (lf 84628054144109948558278664) (lf 6346436645261274316816) (lf 135253084520516) (lf 84628054144109948558278664)) (node (lf 101717107974297) (lf 9298167906335885885470) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 882795697320525860) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 129751902421006) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8707908119275567382548) (lf 13221798021)) (node (lf 100616656707719) (lf 6715425574329711493144) (lf 9002983994349209714758) (lf 100616656707719)) (node (lf 140750441922744) (lf 819750797209681966) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781959) (lf 140754334580840) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743109) (lf 13691543628) (lf 2097184) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 116559775957036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 954868681635692608) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 100066497462326) (lf 8707908128071660404772) (lf 954846693886673028)) (node (lf 65424633159703) (lf 756691604051656734) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 140747891392526) (lf 53332287332425) (lf 53332287332425)) (node (lf 9335178535360133824700) (lf 108861046964236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850667668) (lf 7822230214356251344912) (lf 130857453863016) (lf 972878684850667668)) (node (lf 499739) (lf 7084360464600666636328) (lf 499739) (lf 499739)) (node (lf 12986944728738600517664) (lf 16845832248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457327) (lf 8781532962685419290638) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 1062931982679539734) (lf 10134610055)) (node (lf 57727112241161) (lf 954846689523990552) (lf 8781713147352444665944) (lf 57727112241161)) (node (lf 117111747289221) (lf 95665028448302) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638233256) (lf 6051171642093026263048) (lf 15638233256) (lf 15638233256))) (node (node (lf 81605370723237347941498886) (lf 783715955963707422) (lf 1044943972181000224) (lf 81605370723237347941498886)) (node (lf 1071952929991475342) (lf 12080185396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1990867) (lf 954875278705459276) (lf 1990867) (lf 1990867)) (node (lf 139104664576181) (lf 134149546344456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834823) (lf 13087146062) (lf 8560118003799113007142) (lf 100615582834823)) (node (lf 135802505322647) (lf 783713201815928862) (lf 135802505322647) (lf 135802505322647)) (node (lf 778333) (lf 140747891441684) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 8707836057283482812428) (lf 3260675) (lf 3260675))) (node (node (lf 999903581552459926) (lf 1134986279256702992) (lf 8560172056890246201400) (lf 999903581552459926)) (node (lf 2056371) (lf 954855485617012776) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 16510050422) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 1153052356020912142) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 7231862348601457147924) (lf 1335431)) (node (lf 1368227) (lf 7084261376612771282968) (lf 9076897063737167347768) (lf 1368227)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 1130534361507938372) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454791) (lf 819744752043212816) (lf 8560181045397803286550) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 100066161770526) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259970569) (lf 98963563282484) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598572) (lf 6124994647185017716744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1224996691971784716) (lf 783720904101576748) (lf 8560036937906308562980) (lf 1224996691971784716)) (node (lf 93091568025198314593337380) (lf 12885819456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 16845438984) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815033) (lf 8781541966586139164680) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945346057) (lf 9664315408) (lf 127555697705016) (lf 48929945346057)) (node (lf 35737953542169) (lf 86866653675550) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 108862053597216) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 7305649321597894688782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 7527046284777389129752) (lf 8781695121958818873412) (lf 8412526040113757855906)) (node (lf 1581121) (lf 954857686519414828) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 1130534362850115672) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 13087637548) (lf 1044926379994693664) (lf 11476787339)) (node (lf 59926403915789) (lf 11274928168) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480331) (lf 100063074910262) (lf 15906480331) (lf 15906480331)) (node (lf 16040935598) (lf 1062924286098145288) (lf 16040935598) (lf 16040935598))) (node (node (lf 46732801155093) (lf 1008901984982138926) (lf 8560118002699601379364) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 16912449614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577618119) (lf 738675560435449868) (lf 16577618119) (lf 16577618119)) (node (lf 1711436585663037500) (lf 1153055654153191432) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84122774184073) (lf 9297915697060171284496) (lf 129755660517446) (lf 84122774184073)) (node (lf 106115288703145) (lf 774711499716657192) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338127) (lf 16845684774) (lf 6510338127) (lf 6510338127)) (node (lf 3162407) (lf 17181032462) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1153049057888632852) (lf 1543577607)) (node (lf 127005875364007) (lf 819738699897421848) (lf 1153049061244076102) (lf 127005875364007)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1108016360619688046) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 1597518) (lf 1044936275599491104) (lf 774698310208405636)) (node (lf 11142112669538808283150) (lf 98967723868206) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322848423038629232654) (lf 112157702848584) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880243) (lf 7969741112153366380552) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 100066497790006) (lf 1153055656032239652) (lf 954862087250813060)) (node (lf 93696104703966975552176150) (lf 6420241643651337650206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972287513) (lf 1130494775867523092) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014103650366) (lf 134149814779916) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 253979) (lf 819734302253563920) (lf 130857722298476) (lf 253979)) (node (lf 11584834534455200006170) (lf 810740299420041256) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321433) (lf 16845946950) (lf 15101321433) (lf 15101321433)) (node (lf 3424565) (lf 1153030365788028942) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 7305649325995941199894) (lf 13355901063)) (node (lf 57728185999369) (lf 918817894384107544) (lf 9076897081329353392216) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 9298113871936450363438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 7969633025762309292040) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387271) (lf 878301993499017246) (lf 1062968266563715104) (lf 96216999387271)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 116555749425230) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 7305739390291907379208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546515) (lf 6346364587667236257808) (lf 8560172046994641551398) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 9297942726354516951070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 1130494776001740822) (lf 778267) (lf 778267)) (node (lf 3482023) (lf 9003056020057410568204) (lf 3482023) (lf 3482023))) (node (node (lf 35736342749209) (lf 86871619387416) (lf 8560181064089500958776) (lf 35736342749209)) (node (lf 9224227824150015983770) (lf 9298077839840896450600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 675621310113693716) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 1153003977911222292) (lf 90117)) (node (lf 35736342700049) (lf 100065759117336) (lf 9002983986652628320312) (lf 35736342700049)) (node (lf 4094074925) (lf 954855487496159272) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 1130534360702631992) (lf 1990851) (lf 1990851))) (node (node (lf 22541666230281) (lf 3383707) (lf 127553416003606) (lf 22541666230281)) (node (lf 101716168335497) (lf 1134990677303214104) (lf 9076870068527682142312) (lf 101716168335497)) (node (lf 12027736546106338197510) (lf 819754093060210740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930637) (lf 666607513789169672) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 711647915559436422) (lf 954870333990141982) (lf 1071984262045827104) (lf 711647915559436422)) (node (lf 16308953267) (lf 112162400469046) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 1135023662652325972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 1153022668803866632) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159239) (lf 684626313432203280) (lf 8560262118987189125158) (lf 12282159239)) (node (lf 35737953558581) (lf 7084369466302363254814) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 82472901722126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3457359) (lf 8560036929110215540756) (lf 1335443)) (node (lf 29140078338053) (lf 9297870665461944008728) (lf 8707755023276515573828) (lf 29140078338053)) (node (lf 516151) (lf 819749697698054188) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 972886381565771846) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 783715955561054232) (lf 8781695096670051434518) (lf 92919001391241)) (node (lf 7181033515) (lf 116558836432926) (lf 7181033515) (lf 7181033515)) (node (lf 5302231115) (lf 954862082686828596) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 8707538817509052563464) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 107213927022636) (lf 108862657576996) (lf 79724123619464)) (node (lf 134702591025331) (lf 15033172040) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 972862740790706184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 8781623031379431981064) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759285257) (lf 6198817656675055681552) (lf 17181376568) (lf 31337759285257)) (node (lf 35737953443865) (lf 9298077834343338311710) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389402717) (lf 138004279394336) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 7969741115451901263886) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 8560181044298291658772) (lf 11074084997)) (node (lf 30239724216359) (lf 7084333434206809341976) (lf 1153051260133146692) (lf 30239724216359)) (node (lf 1441187618913452064) (lf 8264952088618760306734) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 12215148598) (lf 13288128544) (lf 42334217707533)) (node (lf 130304812884133) (lf 95669054717996) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738501) (lf 954863184077553718) (lf 14832738501) (lf 14832738501)) (node (lf 1657386792662171752) (lf 90169080578056) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117108257235091) (lf 107214463893556) (lf 7969885242734605287460) (lf 117108257235091)) (node (lf 31339772698647) (lf 138553498501216) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621060294) (lf 1130531059214909452) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 141304224719037) (lf 81373255860236) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 119309428007063) (lf 774698308261478416) (lf 127557845188696) (lf 119309428007063)) (node (lf 864792845495992472) (lf 9297933724652820332584) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778271) (lf 1130531060959739942) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 8781478919489890746382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3408249) (lf 1153056754470141972) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 9297978751853001097240) (lf 1153055658313941062) (lf 8486322024707295297670)) (node (lf 1613893) (lf 1008901980485648430) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 140753864188020) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171471) (lf 1335408) (lf 891820483057057824) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 11677581358) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1671312) (lf 116555749425224) (lf 1671312) (lf 1671312)) (node (lf 68727329415253) (lf 101164197019656) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256632912558071889926) (lf 105564055928896) (lf 127554489745446) (lf 10256632912558071889926)) (node (lf 105015777091751) (lf 7822194193255813709854) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 1130511268542185492) (lf 5973286937) (lf 5973286937)) (node (lf 141304157438144) (lf 8560117989505461846028) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 18144022421519) (lf 79172353982480) (lf 135255903092846) (lf 18144022421519)) (node (lf 2056381) (lf 8264961092519480180776) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 15838961772) (lf 17248821469) (lf 17248821469)) (node (lf 3277113) (lf 9076770939857856561166) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 891794094777696276) (lf 1106053)) (node (lf 10625612834976808763408) (lf 10201186328) (lf 9003056044246666379320) (lf 10625612834976808763408)) (node (lf 12953559213) (lf 7084333445201925619756) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437))) (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 7305739397988488773654) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 1008889886931681304) (lf 1153056760107286632) (lf 128105521160357)) (node (lf 57729259987013) (lf 864790089333997620) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824868412175078228012) (lf 6789068426640514777096) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 783713206178758790) (lf 783718705078321192) (lf 140753461166112) (lf 783713206178758790)) (node (lf 64325255864371) (lf 12214730806) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 698139315229851656) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 8707745983091911983112) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 86871082516496) (lf 8707908129171172032550) (lf 13745439023113)) (node (lf 35737953558569) (lf 819742001116659742) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 1130534358420930582) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 972855590743441422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3424597) (lf 130851816718356) (lf 872488965)) (node (lf 95119098552453) (lf 756688305114120216) (lf 8560262135479863541828) (lf 95119098552453)) (node (lf 12953575607) (lf 94565516771372) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 1098987171132375110) (lf 16443547845) (lf 16443547845))) (node (node (lf 756688309476966532) (lf 1134996726496591896) (lf 828752495148040224) (lf 756688309476966532)) (node (lf 11745452171) (lf 94569274638376) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 9298167918430513791028) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856700463) (lf 747672307484590088) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013707411) (lf 954857689941966892) (lf 130852890460196) (lf 12013707411)) (node (lf 103916265447573) (lf 116561923440716) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577667283) (lf 1130533257969762312) (lf 16577667283) (lf 16577667283)) (node (lf 1693418338057388088) (lf 8781695088973470040072) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48930482233353) (lf 711647911196475408) (lf 129755526299716) (lf 48930482233353)) (node (lf 94298575369917379513745432) (lf 1134993975838097438) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101305045) (lf 11007123492) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 108861181181966) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 8781623037976501747732) (lf 13221601413)) (node (lf 100617059377319) (lf 7822203197156533583896) (lf 8560262136579375169606) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 819750794927980590) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 1130537662458789992) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270329483268) (lf 13087801408) (lf 15972810784) (lf 9887797121270329483268)) (node (lf 1062944631225090188) (lf 11543314476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480269) (lf 918839884616663104) (lf 15906480269) (lf 15906480269)) (node (lf 1990771) (lf 8560027915313891016712) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 1008905283517022260) (lf 8707836070477622345764) (lf 117110136316053)) (node (lf 65424633258023) (lf 6715371534432717832222) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568620961942) (lf 1130512367651176462) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 9445872513900345131196) (lf 1062926485121400844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119309428007049) (lf 783705505234534416) (lf 135254426697816) (lf 119309428007049)) (node (lf 516157) (lf 8264925063722461151272) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 140748629696550) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7305793436785970806798) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 891795194289324054) (lf 10134560903)) (node (lf 57727112241189) (lf 7822284261949826400280) (lf 9003056061838852423768) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 918829989012013102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542568) (lf 76974940848136) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863553039) (lf 16913031292) (lf 1098986069003108384) (lf 43433863553039)) (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745107) (lf 138546787516488) (lf 1745107) (lf 1745107)) (node (lf 7852433461) (lf 127552476479496) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301511) (lf 13087146056) (lf 17181229094) (lf 87421443301511)) (node (lf 135802102669479) (lf 6715398556030482104350) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 1130531059751780372) (lf 15101272217) (lf 15101272217)) (node (lf 3187075) (lf 7969885229540465754124) (lf 3187075) (lf 3187075))) (node (node (lf 105014031999119) (lf 954842291477528592) (lf 17181884534) (lf 105014031999119)) (node (lf 2056383) (lf 864783494948585512) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 16846274670) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 1153049057485979662) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1071938082556870676) (lf 1597573)) (node (lf 303139) (lf 138548666662936) (lf 1153051259327840312) (lf 303139)) (node (lf 16980091053) (lf 7084360466799689891884) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 1044942876092203076) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869320014209030) (lf 13087408144) (lf 7969876227838769135638) (lf 79791760605869320014209030)) (node (lf 1044936279962468516) (lf 94568603549726) (lf 1153055660998295662) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 8781316786604770230280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143082831881) (lf 107213658587176) (lf 6789149506826970382372) (lf 18143082831881)) (node (lf 64325255864357) (lf 12885540928) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 85221278220296) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913369) (lf 7969885227341442498568) (lf 7986913369) (lf 7986913369))) (node (node (lf 31338296188951) (lf 100065222246416) (lf 107764488110136) (lf 31338296188951)) (node (lf 3825655849) (lf 7822284265248361283614) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 2056224) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 140747018076174) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 7305739396888977145876) (lf 1409392645)) (node (lf 125906229502117) (lf 6641602569237720039448) (lf 9076770969544670511172) (lf 125906229502117)) (node (lf 12819292319) (lf 1008900880974069804) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 1044953871208480856) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 11275624488) (lf 11140382752) (lf 9597722763)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 8265006136212335362102) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040935654) (lf 891787497707929608) (lf 16040935654) (lf 16040935654))) (node (node (lf 14161436819) (lf 878300895061114926) (lf 7231952429390097743908) (lf 14161436819)) (node (lf 134702322458773) (lf 14227767374) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577667271) (lf 140747891343368) (lf 16577667271) (lf 16577667271)) (node (lf 2056427) (lf 9003074032256896827400) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252200188107210772) (lf 6420223621556246741008) (lf 17181474884) (lf 84628054252200188107210772)) (node (lf 106115288719529) (lf 1134993975838375966) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353237) (lf 891802896575283236) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 130851414065166) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 8781695095570539806740) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 7084360455804573614104) (lf 1153040265150922822) (lf 127005875314855)) (node (lf 140750441906360) (lf 9297978763947629002798) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781927) (lf 140754334613612) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 13691805772) (lf 882806686598234144) (lf 112709673787525)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9298113881832055013440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 6789149491433807593480) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087250813074) (lf 100066497511478) (lf 9003056033251550101540) (lf 954862087250813074)) (node (lf 93694038668630720082395158) (lf 8264898036627138740254) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 698140415546802196) (lf 6510288981) (lf 6510288981)) (node (lf 210014640652382) (lf 118756651761676) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7969822186296669536392) (lf 9297969740255699828752) (lf 134155988795496) (lf 7969822186296669536392)) (node (lf 516147) (lf 810740296735686696) (lf 516147) (lf 516147)) (node (lf 1585320401457348640) (lf 13154607172) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506479) (lf 1153029266276384782) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 1071939182068498454) (lf 11208351879)) (node (lf 31338833158153) (lf 1008889885857742872) (lf 9003074076237361938520) (lf 31338833158153)) (node (lf 1026937276964839618) (lf 1135002771931119662) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 6124958618387998687240) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 878297595452440606) (lf 1062958370958917664) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 112162266251316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728659) (lf 1008918474234003532) (lf 1728659) (lf 1728659)) (node (lf 139104664461525) (lf 135249057988616) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893319) (lf 138549404860528) (lf 8707691956389057855526) (lf 10268893319)) (node (lf 135801968320663) (lf 7822203200455068467230) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 140754333892628) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 9002983962463372509196) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459918) (lf 9298113855443775946768) (lf 9076680890955053170744) (lf 999903581552459918)) (node (lf 1400987) (lf 1008898681950765096) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 16846340214) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 9076897040647423164430) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 7969732111551181389844) (lf 1597575)) (node (lf 1400995) (lf 711652308840333336) (lf 1153055657374416952) (lf 1400995)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1130537660042870852) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325703) (lf 10939990040) (lf 8560262110191096102934) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 105563719991326) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745161) (lf 1135006070465953844) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 6789077433839769534472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 8707610890496253411364) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 138551351017536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 9002902895471056437256) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846103) (lf 116557896908816) (lf 129754720993336) (lf 48932092846103)) (node (lf 4362543157) (lf 86868935376926) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 138001997414432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 7969732108252646506510) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 1153022669609173012) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 774702704026288152) (lf 9003056050843736145988) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 1008900882047959084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 1130537661385048152) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 11678277678) (lf 1098969576328445984) (lf 13624270987)) (node (lf 11068532865973856059428) (lf 116559507521576) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980237) (lf 1135007169977581622) (lf 13758980237) (lf 13758980237)) (node (lf 16040902830) (lf 1071931485487104008) (lf 16040902830) (lf 16040902830))) (node (node (lf 10182981059645284720658) (lf 107214061568046) (lf 7969876235535350530084) (lf 10182981059645284720658)) (node (lf 9002839869819446395028) (lf 123159530176596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14161600663) (lf 10403020812) (lf 14161600663) (lf 14161600663)) (node (lf 1711436585662906428) (lf 1153056753664835592) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094462613) (lf 6420241635954756255760) (lf 130855172161606) (lf 101715094462613)) (node (lf 106115288703129) (lf 7527046293573482151976) (lf 106115288703129) (lf 106115288703129)) (node (lf 794719) (lf 1130504672680280102) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 7231952417295469838350) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1153051256911921172) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 7527091320773662916632) (lf 8781713137456840015942) (lf 6715398561535624495238)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 7584161895) (lf 1130538762373087342) (lf 7584161895) (lf 7584161895))) (node (node (lf 918813498284261508) (lf 14228414548) (lf 1071957873766367264) (lf 918813498284261508)) (node (lf 11142328850567594852390) (lf 100067235512366) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339945998) (lf 123151745400904) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 8560036922513145774088) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 101166210285606) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 10403086356) (lf 5973385241) (lf 5973385241)) (node (lf 1720439936224313406) (lf 135249326424076) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1302683) (lf 864770298527350800) (lf 134156257230956) (lf 1302683)) (node (lf 1564861) (lf 9297969753449839362088) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 14496784472) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522869) (lf 8560262105793049591822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 91269531746326) (lf 13356032135)) (node (lf 10920940896786378440740) (lf 9298077831044803428376) (lf 1153055659521900632) (lf 10920940896786378440740)) (node (lf 8412670172895966150788) (lf 1008901981559586862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 8559928836122088685576) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938927759) (lf 864780749256523806) (lf 1071975465952673824) (lf 96217938927759)) (node (lf 12282405043) (lf 12080513076) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1135023662652096590) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 7969822176946659196936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 6420151563962208682000) (lf 1153029267886997542) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 6715425577628246376478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 10403102742) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 1153049057351761932) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793625) (lf 92369177608216) (lf 1153030368606601272) (lf 53328528793625)) (node (lf 1548349) (lf 954855485617061928) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 9932374036) (lf 155653)) (node (lf 53328528744465) (lf 105563317338136) (lf 9076770962947600744504) (lf 53328528744465)) (node (lf 8389107765) (lf 9298113868637915480104) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1130537659237564472) (lf 1990819) (lf 1990819))) (node (node (lf 40133852274697) (lf 3408255) (lf 129752439291926) (lf 40133852274697)) (node (lf 128105521160359) (lf 8265096191712208519192) (lf 1153052362060709992) (lf 128105521160359)) (node (lf 15503777927) (lf 8264961099116549947444) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930605) (lf 6051198663690790535176) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783705509597364358) (lf 1008895937332641822) (lf 1099005860212703264) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 12214452278) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 1135030259722092640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 7822104113566684741648) (lf 8707836071577133973542) (lf 6715326495144419672198)) (node (lf 31339772813353) (lf 819741998432305182) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 1130522263792844822) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 9529720846) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3490127) (lf 107762072190996) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 6641584554839210524696) (lf 8781541999571487998020) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 864785693971841068) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 1130522267014070342) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 810737553325326360) (lf 1153049058022850582) (lf 6198790635083801870468)) (node (lf 11745468587) (lf 123155906297886) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1008905279020580916) (lf 15772262603) (lf 15772262603)) (node (lf 62129856897071) (lf 8781325793804024987656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 918828892922937388) (lf 118758262374436) (lf 1204243)) (node (lf 134702322573477) (lf 917576) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1130522262853320712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825560) (lf 9002983960264349253640) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48929945329673) (lf 6715326490739862650896) (lf 108864805060676) (lf 48929945329673)) (node (lf 4362543145) (lf 954849988058923038) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 138004682096672) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 8560036925811680657422) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 8707754996888236507156) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 783709902878392344) (lf 1153052359644790852) (lf 88859811084653856798556166)) (node (lf 141300197744825) (lf 810743597954924590) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577798375) (lf 1071984265065775208) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 12214362166) (lf 14496235552) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 1008906379606097974) (lf 15906480325) (lf 15906480325)) (node (lf 202317723713644) (lf 6789140484234552836104) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 117110136283283) (lf 98966985883700) (lf 8560181053094384680996) (lf 117110136283283)) (node (lf 65424767508519) (lf 16912449648) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917878626533526) (lf 140747891376140) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 141304224653533) (lf 9395503116) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101715094446217) (lf 9297933711458680799248) (lf 129756868477016) (lf 101715094446217)) (node (lf 833265998702641304) (lf 7084333443002902364200) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843423) (lf 1071947981182058534) (lf 1843423) (lf 1843423)) (node (lf 3375401) (lf 9002839848374808018958) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 10066591766) (lf 4764917767)) (node (lf 1384489) (lf 864774696171208728) (lf 1153056757825585222) (lf 1384489)) (node (lf 46734412161093) (lf 95665028399150) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807456308923179341512744) (lf 140754334679156) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43431850270731) (lf 917571) (lf 972885277557686304) (lf 43431850270731)) (node (lf 96218744414351) (lf 116559910174766) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034056848) (lf 1135023662652096584) (lf 15034056848) (lf 15034056848)) (node (lf 8389566549) (lf 107761266884616) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421443301523) (lf 1135012670153392192) (lf 129753513033766) (lf 87421443301523)) (node (lf 105015777091735) (lf 8264916051025648255006) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210304249880) (lf 1130512368053829652) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304157438144) (lf 9002839847275296391180) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572614550798358) (lf 1134986279256653840) (lf 17181818990) (lf 86441664369572614550798358)) (node (lf 1564851) (lf 9297978760649094119464) (lf 1564851) (lf 1564851)) (node (lf 17248821465) (lf 16846258284) (lf 17248821465) (lf 17248821465)) (node (lf 3359035) (lf 1153040261392826382) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 972858889278324756) (lf 1138821)) (node (lf 10625756950164884619280) (lf 116558433779736) (lf 9076843020541638803512) (lf 10625756950164884619280)) (node (lf 16980123837) (lf 783720898397323308) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 8560117995003019984918) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 9298167903037351002136) (lf 9003083094431732973676) (lf 128104447385737)) (node (lf 40136939708425) (lf 7527136372163099492404) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639757) (lf 7969660047360073564168) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 878297596123529256) (lf 140753863868448) (lf 1187857)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 8781532959386884407304) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 92368640737296) (lf 9076843010646034153510) (lf 31337759301653)) (node (lf 35737953558553) (lf 9297978755151535980574) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1130537656955863062) (lf 2056415) (lf 2056415)) (node (lf 3260685) (lf 1044913185855111182) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 134150351650836) (lf 1409359877)) (node (lf 125905692598437) (lf 8264898033328603856920) (lf 8707836088069808390212) (lf 125905692598437)) (node (lf 12953575599) (lf 7822338316140471222316) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 1130537660177088582) (lf 16443547813) (lf 16443547813))) (node (node (lf 756688309946753158) (lf 10940039198) (lf 891802890870751264) (lf 756688309946753158)) (node (lf 15772016811) (lf 95668786282536) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1135006070466281524) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 9127067656) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 134151425392676) (lf 14161191059)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352151) (lf 1130534357481406472) (lf 14564352151) (lf 14564352151)) (node (lf 1693417238545760312) (lf 9003056017858387312648) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092911641) (lf 7822131135164449013776) (lf 130855037943876) (lf 48932092911641)) (node (lf 106115288719541) (lf 954849989938020382) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 16845668388) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 118756785979406) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 9002983966861419020308) (lf 11074183301)) (node (lf 96218610196615) (lf 8264925054926368129048) (lf 8707836089169320017990) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 7822239238048180518958) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 1130538761970434152) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 1335368) (lf 16375513120) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 112161729380396) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 1008911876090347584) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 8707601867903835865096) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 98966986162228) (lf 9076770951952484466724) (lf 117110136283269)) (node (lf 65424633258007) (lf 7084306415907579953182) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568218308758) (lf 972862741193359374) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9445872513900345000124) (lf 101164465455116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828746454143238280) (lf 783705507516235792) (lf 17181638744) (lf 828746454143238280)) (node (lf 499763) (lf 783718701655769128) (lf 499763) (lf 499763)) (node (lf 53332555800609) (lf 140754334040102) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359023) (lf 7969876223440722624526) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 972859988789952534) (lf 11208302727)) (node (lf 31338833174537) (lf 8265006119719660945432) (lf 9076843038133824847960) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 954858784151945262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542568) (lf 8707493781512778776584) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863536647) (lf 756694358199435294) (lf 140750642249760) (lf 43433863536647)) (node (lf 855780147877691534) (lf 100067638165556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 1008918473160114252) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 129751499767816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 138551552344136) (lf 7305739406784581795878) (lf 100615985504407)) (node (lf 135802102669463) (lf 7084333437505344225310) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493337) (lf 1130537656821645332) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 8707754992490189996044) (lf 3195139) (lf 3195139))) (node (node (lf 855771350710796430) (lf 1008885487811280912) (lf 7305793459875714990136) (lf 855771350710796430)) (node (lf 1466539) (lf 918826688061177896) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 16375832692) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 8781713106670514438158) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1098959680723746836) (lf 1138823)) (node (lf 319523) (lf 6346391613663047041048) (lf 9076870042139403075640) (lf 319523)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1130531062973005892) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209028) (lf 774708755769425936) (lf 8560172038198548529174) (lf 79791760605869320014209028)) (node (lf 1044928033423917192) (lf 95668115193886) (lf 1153056760509939822) (lf 1044928033423917192)) (node (lf 57730333745221) (lf 98961281581108) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127393965) (lf 1153002877594271752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 18143082815497) (lf 1008898681950502947) (lf 7305658340891777351716) (lf 18143082815497)) (node (lf 64324987297813) (lf 116561118134336) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 1130494775062216712) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913337) (lf 8560181037701221892104) (lf 7986913337) (lf 7986913337))) (node (node (lf 48930482233367) (lf 105562780467216) (lf 108863999754296) (lf 48930482233367)) (node (lf 3825655833) (lf 8265006123018195828766) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 107762541953056) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 6125057700878335901710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7969822183543728963604) (lf 2483134469)) (node (lf 125906229436549) (lf 7084324427007554584600) (lf 1153040265016705092) (lf 125906229436549)) (node (lf 12819226783) (lf 94565516820524) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 13087604776) (lf 882796790993436704) (lf 11476770955)) (node (lf 24741897609229) (lf 11274879016) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 864791191529979958) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131407344877742) (lf 972852292208558088) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7305739405685070168100) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 15033172046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564253847) (lf 140754333794312) (lf 14564253847) (lf 14564253847)) (node (lf 2072701) (lf 1153051256106614792) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 6715371526736136437776) (lf 118760544075846) (lf 84628054252200188107210760)) (node (lf 106115288719513) (lf 6420241649148895789096) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353229) (lf 140754334023716) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 134149948997646) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3408241) (lf 9003056024455457079316) (lf 1105927)) (node (lf 127004935774343) (lf 8264952076524132401176) (lf 8707908146763358076998) (lf 127004935774343)) (node (lf 565315) (lf 864786790799114286) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1130537662861443182) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 1335374) (lf 891813885987192864) (lf 112711552868493)) (node (lf 61026049810471) (lf 11543642156) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 954875276826345544) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 7231871349203642138632) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 954863187500105782) (lf 9076843009546522525732) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 756691606333358110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332377) (lf 1130485979774369812) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652350) (lf 127552744914956) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972878684850667656) (lf 7084369458605781860368) (lf 135255500439656) (lf 972878684850667656)) (node (lf 516139) (lf 7822230227550390878248) (lf 516139) (lf 516139)) (node (lf 1585320401457315872) (lf 16845930564) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522863) (lf 7969885230639977381902) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 1107967979624333334) (lf 13355835527)) (node (lf 57728185999397) (lf 83570400493592) (lf 1153051261475323992) (lf 57728185999397)) (node (lf 954875284410613892) (lf 8265096203806836424750) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 878300893987373086) (lf 140750776483872) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 12080234548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 9298167931624653324364) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 17180983304) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282175639) (lf 83572547584016) (lf 7305793449980110340134) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 8264925058224903012382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 85222217744406) (lf 761883) (lf 761883)) (node (lf 3416479) (lf 1153040261258608652) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140077751713934) (lf 1008885488885170192) (lf 1153029269094957112) (lf 8191210140077751713934)) (node (lf 2056363) (lf 1134999473396187176) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 2097307) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 1153055654555844622) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 8560027921910960783380) (lf 1204363)) (node (lf 1466531) (lf 711652309242986520) (lf 1153056756886061112) (lf 1466531)) (node (lf 532543) (lf 810742498443296812) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1130538759554515012) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 13087473688) (lf 8707836062781040951318) (lf 84122371432581)) (node (lf 1400875) (lf 10603790366) (lf 1400875) (lf 1400875)) (node (lf 12101532526851584983048) (lf 8265060178308352278580) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1135037413930401964) (lf 7305586267904576503816) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731956877) (lf 878300894926897196) (lf 1153012775078117412) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 13690830920) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 1130511267736879112) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597337) (lf 1153030365385375752) (lf 7852597337) (lf 7852597337))) (node (node (lf 18143619751945) (lf 123154966773776) (lf 130854232637496) (lf 18143619751945)) (node (lf 31339638497305) (lf 1134993975838048286) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 118757658394656) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 8560027918612425900046) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 7969876226739257507860) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 8264916047727113371672) (lf 9076843027138708570180) (lf 8412526037914533249156)) (node (lf 11806208975238779568160) (lf 9298167914032467279916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 13087653934) (lf 140748628738080) (lf 13624500363)) (node (lf 11068532865973856059404) (lf 123156577386536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 918834387058524214) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 1098953083653980168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840614172431630340) (lf 1135002774548742190) (lf 8560172045895129923620) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 14227996756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577618071) (lf 882790748511567884) (lf 16577618071) (lf 16577618071)) (node (lf 1711436585126035516) (lf 7231763265011608305676) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119307280507029) (lf 7084324422609508073488) (lf 134153707094086) (lf 119307280507029)) (node (lf 101716973658265) (lf 774711500119310376) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338079) (lf 1130511269750145062) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 7305739393590442262542) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3391859) (lf 9003083046053221351444) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 819738700300075032) (lf 9003074066341757288518) (lf 8486322024707362447522)) (node (lf 1630403) (lf 864786793483468846) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 140753461534830) (lf 7584161865) (lf 7584161865))) (node (node (lf 918828891648401546) (lf 14228676692) (lf 1098979471933243424) (lf 918828891648401546)) (node (lf 11142328842320922066958) (lf 105564793733166) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920488879339913230) (lf 7516831816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 8707610875103090622472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650343447) (lf 105557948629027) (lf 107763280150566) (lf 30238650343447)) (node (lf 101717107957927) (lf 774706002158518302) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 16845537300) (lf 6510288969) (lf 6510288969)) (node (lf 141304224555201) (lf 17181016076) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269907) (lf 7822284257551779889168) (lf 135255768875116) (lf 1269907)) (node (lf 1548467) (lf 7084369471799921393704) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 16846094424) (lf 17248821471) (lf 17248821471)) (node (lf 3359031) (lf 8707836058382994440206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333195195957270) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 954846689524039704) (lf 1153056759033544792) (lf 101716168335525)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 8781289765007005958152) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 107212987498526) (lf 1098997064119549984) (lf 96217938911371)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 123152819290190) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 8560117987306438590472) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985488007) (lf 6715299469142098378768) (lf 7969885243834116915238) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 810734799580200990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 16845553686) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 1153051256375050252) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749201) (lf 94568200896536) (lf 8560262128882793775160) (lf 35736342749201)) (node (lf 4362575925) (lf 1008898681950814248) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 1130522266074546232) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 7305586274501646270484) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 828743699054985236) (lf 90119)) (node (lf 53330676293657) (lf 10201137176) (lf 8707908139066776682552) (lf 53330676293657)) (node (lf 8389107757) (lf 1008898683024703528) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40134926016521) (lf 3441023) (lf 135249997512726) (lf 40134926016521)) (node (lf 128104447402121) (lf 954846691403137048) (lf 9076897090125446414440) (lf 128104447402121)) (node (lf 126457193447558) (lf 819754095744565300) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129722466349) (lf 6124985639985762959368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 1134996726899245086) (lf 140753058463776) (lf 783713206245908618)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 2056219) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896951) (lf 7969876220142187741192) (lf 7986896951) (lf 7986896951))) (node (node (lf 1253401) (lf 684626315713904656) (lf 9076770953051996094502) (lf 1253401)) (node (lf 31339772813337) (lf 7822239229252087496734) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1044920335768289302) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 828740400520101902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 108861583835156) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 6715371531134182948888) (lf 9002902928456405270596) (lf 88255274414891845003001860)) (node (lf 516143) (lf 94563235069996) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1044943975603830854) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 819744752580083736) (lf 747687700647411744) (lf 684626317392527492)) (node (lf 11611234443) (lf 10604118046) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 98963563331636) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 1153003977105915912) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 127554355527716) (lf 1543675923)) (node (lf 134702322573461) (lf 16912449608) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 1044920334828765192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862825528) (lf 1153040260990173192) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846101) (lf 7084261372214724771856) (lf 118760409858116) (lf 48932092846101)) (node (lf 4362543129) (lf 1008893184392675358) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 17181138976) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 1153012773601722382) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 8560262109091584475156) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 7527055291976643887128) (lf 1153055658179723332) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 7084369475098456277038) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 13087719478) (lf 15570108448) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 100067101294636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758931085) (lf 105558351347776) (lf 13758931085) (lf 13758931085)) (node (lf 202317723713640) (lf 7305649318299359805448) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 99516071190661) (lf 107214463942708) (lf 1153030367264423972) (lf 99516071190661)) (node (lf 65424767508503) (lf 6346436652957855711262) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568621060246) (lf 10403037198) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 141304224653501) (lf 891789696731185164) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119307280490633) (lf 7084333429808762830864) (lf 130856380121176) (lf 119307280490633)) (node (lf 864792845495894168) (lf 783718698971414568) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101321375) (lf 1130534359494672422) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 9076626824669780443150) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 828744798566613014) (lf 4765048839)) (node (lf 31338833174565) (lf 7527136356769936703512) (lf 8707908156658962727000) (lf 31338833174565)) (node (lf 97926090784102505085681668) (lf 1135002771931070510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638249700) (lf 140753998405750) (lf 15638249700) (lf 15638249700))) (node (node (lf 25840603766799) (lf 1597552) (lf 1044942872669356064) (lf 25840603766799)) (node (lf 131403384971431) (lf 123156980039726) (lf 131403384971431) (lf 131403384971431)) (node (lf 1835152) (lf 123152819290184) (lf 1835152) (lf 1835152)) (node (lf 8389566517) (lf 108860778528776) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615582834835) (lf 112163272884296) (lf 130853024677926) (lf 100615582834835)) (node (lf 135802505339063) (lf 774706004842872862) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272277) (lf 1130522263658627092) (lf 15101272277) (lf 15101272277)) (node (lf 17248813248) (lf 7969876222341210996748) (lf 17248813248) (lf 17248813248))) (node (node (lf 86441664369572614550798350) (lf 918813496337596432) (lf 135256305746036) (lf 86441664369572614550798350)) (node (lf 1564843) (lf 864783492666884136) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 15972810779) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 8781695092272004923406) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1044916484389994516) (lf 1204357)) (node (lf 87046201075363972919787536) (lf 123155503644696) (lf 1153049060304551992) (lf 87046201075363972919787536)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 972885282054144068) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605864921497911300) (lf 734170311808974864) (lf 8781478923887937257494) (lf 79791760605864921497911300)) (node (lf 128105521160329) (lf 1134990677303492632) (lf 1153052362329145452) (lf 128105521160329)) (node (lf 57730333745223) (lf 7822284277342989189172) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 8559955857719852957704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 810740302842593320) (lf 140753998102560) (lf 9346855575561)) (node (lf 64324987412517) (lf 12885491776) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007239381) (lf 698140414741495816) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259766) (lf 9002893888271801679880) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346069) (lf 95667175669776) (lf 1153049059096592422) (lf 48929945346069)) (node (lf 4362543159) (lf 864777994706092062) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 137999849668640) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 1071934784021987342) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 17181081620) (lf 2483101701)) (node (lf 99517145063557) (lf 9297915701458217795608) (lf 8781623064364780814404) (lf 99517145063557)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 140750777180230) (lf 15369543845) (lf 15369543845))) (node (node (lf 756688309946753156) (lf 10603749406) (lf 1044925280483049504) (lf 756688309946753156)) (node (lf 15771984011) (lf 98967321215016) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 864791188845625398) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 828737101985218568) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 135250937036836) (lf 12013723795)) (node (lf 134702591025317) (lf 13691125836) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967054535) (lf 1130537656016338952) (lf 14967054535) (lf 14967054535)) (node (lf 2072827) (lf 1153049057083326472) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846089) (lf 8264852992934283558928) (lf 134153572876356) (lf 48932092846089)) (node (lf 101717107974313) (lf 1008893185466564638) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980386013) (lf 828752501791981604) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 127552879132686) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 9076770943156391444500) (lf 13221666949)) (node (lf 127005338443943) (lf 9297942723055982067736) (lf 8781623065464292442182) (lf 127005338443943)) (node (lf 140750441922748) (lf 8264961095818015064110) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911015) (lf 140753058881640) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787531) (lf 1597512) (lf 16509747232) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 11543363628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 105560633098304) (lf 121509793800333) (lf 121509793800333)) (node (lf 13651122103080490516530) (lf 1153011673687425032) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 810731505810817156) (lf 1135006073083625524) (lf 1153040262869221412) (lf 810731505810817156)) (node (lf 65425170161703) (lf 756691603649003550) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 1044920335231418382) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 107761535320076) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972861642219094152) (lf 9297942718657935556624) (lf 129757942218856) (lf 972861642219094152)) (node (lf 499755) (lf 6715425583125804515368) (lf 499755) (lf 499755)) (node (lf 1585320401457348696) (lf 12349300792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408175) (lf 8560172033800502018062) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 1044917583901622294) (lf 13355786375)) (node (lf 57728185999399) (lf 864774698855563288) (lf 1153049062452035672) (lf 57728185999399)) (node (lf 125908377247941) (lf 1008901980485697582) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249640) (lf 639585916024897544) (lf 15638249640) (lf 15638249640))) (node (node (lf 43433863667727) (lf 774708756708950046) (lf 972886377069330464) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 105565196386356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 112157702864972) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 130851011411976) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671562903) (lf 10939662414) (lf 7969822193439333613606) (lf 10671562903)) (node (lf 135801968418967) (lf 783713201413275678) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866671256) (lf 1130538756333289492) (lf 123159866671256) (lf 123159866671256)) (node (lf 3219847) (lf 8560262104693537964044) (lf 3219847) (lf 3219847))) (node (node (lf 999886538786652302) (lf 79172354031632) (lf 7969876246530466807864) (lf 999886538786652302)) (node (lf 1466523) (lf 92364211814440) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 16846323828) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 9003083042754686468110) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 140747420729364) (lf 1204359)) (node (lf 1351843) (lf 6420178589958019465240) (lf 1153052358839484472) (lf 1351843)) (node (lf 4362592311) (lf 810742496161595436) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 810737552788455440) (lf 7969885235038023893014) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 98966650126366) (lf 1153056760912593012) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 954862082686779444) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413930598604) (lf 675614713043927048) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1224988445433233416) (lf 1134999476013858856) (lf 7969741127546529169444) (lf 1224988445433233416)) (node (lf 93089501971846011145191444) (lf 123158187999296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 10402988040) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815065) (lf 8707754990291166740488) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759301641) (lf 9664266256) (lf 118759604551736) (lf 31337759301641)) (node (lf 35737953542185) (lf 864777997390446622) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 138001863180320) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 90169483231246) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 8560117993903508357140) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 774702703623634968) (lf 8707908145663846449220) (lf 6641602578041397330052)) (node (lf 864796144030826654) (lf 1135001672419491884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274535) (lf 1130533263338471512) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 11544059948) (lf 972868784883023904) (lf 13624254603)) (node (lf 59926403964965) (lf 112161460944936) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980293) (lf 100060793208886) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877742) (lf 1044909887320227848) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 107214061289518) (lf 7969822192339821985828) (lf 1220629)) (node (lf 9002857885867424759972) (lf 917582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577667223) (lf 1130484879725854732) (lf 16577667223) (lf 16577667223)) (node (lf 1711436585663037532) (lf 1153052355618258952) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84628054252200188107194376) (lf 756683909751963664) (lf 127556637229126) (lf 84628054252200188107194376)) (node (lf 101717107875993) (lf 7084324435803647606824) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826911) (lf 11141341222) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 135249460641806) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3441009) (lf 9076843000750429503508) (lf 1006706695)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 9003056051943247773766) (lf 100617059360903)) (node (lf 581699) (lf 864786791201767470) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1108016358136594459) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 639043) (lf 972878680487821344) (lf 112711552835717)) (node (lf 61026049777679) (lf 138550008840236) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 1008918473160097864) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 7305658325498614562824) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 1008906383028650038) (lf 1153049058962374692) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 9297915704756752678942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 85222083526676) (lf 5973385289) (lf 5973385289)) (node (lf 210014640521278) (lf 130851279847436) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972878684850651272) (lf 819734301850910736) (lf 17181769832) (lf 972878684850651272)) (node (lf 417835) (lf 8264952085320225423400) (lf 417835) (lf 417835)) (node (lf 1585320401323098144) (lf 13288824902) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3391797) (lf 8560181040999756775438) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 90170020102166) (lf 11208417415)) (node (lf 57727112224777) (lf 918817892102406168) (lf 9076870059731589120088) (lf 57727112224777)) (node (lf 1026932878448541828) (lf 954858786031042606) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726091) (lf 6789041405042750504968) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 819744752982736926) (lf 1044953867785797664) (lf 87420906365063)) (node (lf 8781505959233624260750) (lf 116560312827956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1135019264605814860) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 7231952413996934955016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488019) (lf 5829855753602429288464) (lf 7969876236634862157862) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 783713204097630238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 738675561106538518) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 8707908114877520871436) (lf 3449251) (lf 3449251))) (node (node (lf 18144022437905) (lf 1134986279256981520) (lf 7969885253729721565240) (lf 18144022437905)) (node (lf 2056347) (lf 918826690477129768) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 2097403) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 1153056754067488782) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 7231871355800711905300) (lf 1335435)) (node (lf 1351717) (lf 7822131139562495524888) (lf 7969885260326791331908) (lf 1351717)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 140750642962500) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 756694357796782104) (lf 8781623039076013375510) (lf 92918464454789)) (node (lf 3154485291) (lf 112160789856286) (lf 3154485291) (lf 3154485291)) (node (lf 12101532535098123517960) (lf 918833287546896436) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9298226494919463764140) (lf 7969669054559328321544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956873) (lf 819749701120606252) (lf 101166076067876) (lf 9731956873)) (node (lf 101716973740197) (lf 639048) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 891797947497889800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 8560262102494514708488) (lf 7852597305) (lf 7852597305))) (node (node (lf 31338296188949) (lf 9664593936) (lf 134152767569976) (lf 31338296188949)) (node (lf 3825639465) (lf 7822338308443889827870) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 138003205521440) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 91268994875406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9076680871163843870740) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 774702706307989528) (lf 1153049061109858372) (lf 8412526040113556504708)) (node (lf 1441187619047702560) (lf 1135001672419770412) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7986798631) (lf 140751985139800) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 12080930868) (lf 12348489760) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 11275206696) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 1008906378532208694) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 140746615422984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645284720644) (lf 819754099167117364) (lf 9076680879959936892964) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 138552693194836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577716423) (lf 1130512367516958732) (lf 16577716423) (lf 16577716423)) (node (lf 14020088509751603462204) (lf 7969633027961332547596) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101715094462601) (lf 7527046280379342618640) (lf 135253218738246) (lf 101715094462601)) (node (lf 106115288604825) (lf 8264916056523206393896) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 1130512369261789222) (lf 778319) (lf 778319)) (node (lf 3260711) (lf 7969822180245194080270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1153052356423565332) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 7822239225953552613400) (lf 1153051260267364422) (lf 8486285992611741450374)) (node (lf 1663171) (lf 95662746697774) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 140754334629998) (lf 7584161833) (lf 7584161833))) (node (node (lf 918828891447050372) (lf 15033720928) (lf 1107986671322202144) (lf 918828891447050372)) (node (lf 11142328850567594852366) (lf 11677532206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101173905) (lf 138546787237960) (lf 15101173905) (lf 15101173905)) (node (lf 2007157) (lf 9002758780282980319240) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 105557948653632) (lf 108862791794726) (lf 30238650327059)) (node (lf 101717107957911) (lf 7527046288075924013086) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 1130504671472320532) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249042656) (lf 7305739392490930634764) (lf 17249042656) (lf 17249042656))) (node (node (lf 1269899) (lf 79170072281104) (lf 17181802604) (lf 1269899)) (node (lf 1548459) (lf 819747495990444072) (lf 1548459) (lf 1548459)) (node (lf 15101305049) (lf 15570526312) (lf 15101305049) (lf 15101305049)) (node (lf 3408183) (lf 8781623034677966864398) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3539325) (lf 101165136543766) (lf 1122313)) (node (lf 92919941079177) (lf 1008889885857792024) (lf 9003074085033454960744) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 1135002771931398190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1152999579059339272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 89620801503262) (lf 140751984590880) (lf 96217938911367)) (node (lf 16308936883) (lf 105565330604086) (lf 16308936883) (lf 16308936883)) (node (lf 51132995510293) (lf 138546787516494) (lf 51132995510293) (lf 51132995510293)) (node (lf 1103514964915290292) (lf 8707691939896383438856) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546503) (lf 7084234350616960499728) (lf 8560181054193896308774) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1130504671606538262) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 1153052355886694412) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793617) (lf 95667712540696) (lf 8707836081472738623544) (lf 53328528793617)) (node (lf 4362575917) (lf 92366493564968) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 1130531062167699512) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 7969669061156398088212) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p37942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0422483e10816265c58f8b2715964c8c35389df12ba03a454e5321971e177426f81170efe1d74986932126514c8e4cb8b1f164e2b2c50386a713be07dc0719322a65311241d983b50cde265c55a8a070cbe07dc6ef8a9d030207c2993c65f0442449a992c65f01063baa991c1f315394c862058447163e2c9c56586a70d0a46748cd9301263719d434c4b8f8efe1d742f2931b0816111c58f8b2716022b2c990919708461c242df8b8f255e1d5a98dc1170efe4c6c1c08448a6432bc41c48b00a637045c3bf931b163e2c04384930713c62ad298fc709260d4c6e26f89970bba045c9868b1f15e2281c58085bf0d4e07dc211870905f21d4c98d8a9ca63b2204362531b83b607c4443815b0eee1f841ab53198c964c0c38753178c961aca98ac2a505dd4c463228666a61b1dfc3ae81170bca431498692a72622431c98990cd0e26433c32286670bde1c8438783b3217d4c4e30f86fb0bee199a988c71d0e2e1c8c86690cf217e1b441d986fb261f17ac387530d964a19bc863865f15694c2e97f8b1ea613156c67146718ce21c7438f90d68ce3436439090f68cdf19bc2f58670a60f197c97f5305a1ba43f43919104a60717dc2fe86b2a60317ac2f686b290eb16fc96548558c961c3a3bac8750d0a1dd442a86c8a5ff1a9c97992fd8d8e2206440888310a54bee321866ea5f3020c75648598ef2216297bc75725eb4abc43952f38b7e1a9c3a952f188161122977c40b13c70efc224484587764a923bfc11709be17744228b0f164a1dfc0ed89e28eff265c58f89d7083a07f42df86a7153a1d640f8895d1102221c0ad8b010efe1ddc384838f0fde1f84976c43b25d70f341ab52e9873610ea422c5e5161e211459252e786fe0fb417b4845963e16fc20e86a70eb2220442290c4a5cb086c10e83f8a5c74b7c21e52e1854a0b3296fd29d0eb14a8635392a0a5bb129c2cd52db87be0bba96cc72f08261a543a852d78cbe1b1a96ac7130e2243da969c0690152003408152cd8efe1f741ab49a9882e26a23c9c9e1087904663bc879302313e464f0843a9f1f08a420782c68faf21dc3eb4cc988be11842cd4cc7863e27925c7c87310a6101c34287390e3a1b225c2c2fb13c92dbe2008b2693cb0a9420783f893c7265c0fe8a9c93c34af43f849df880e1a14362885310aa1dfc3ba881d10ea1cf42b892a893af281c10189969393090c85949a985f20d5a4afc3b703a925760ed816d03e11ee630f86668f4f18ac23c477b8f5e0a8e43787b8822f137c2f281170546265a345c0ef0f4d0a8e20a85ad095a0a8c3bd8433086a257466e8cb9071e16fc35d868a92bb1ae44ae8c5f196e1aa4384838f0d761d524aec6a70b7e1d6487d8881108b1dfc3f7885308821c8c363477b882a1dec422843112ba2e645c286a70b7e0e3c35d875892bb042465b85c310bb1c241c7884f8eae1aee94e84408d731ae42fa86ba8f4f1aac7c7477b882a33745cd81d901d217040f387a70ef6222c345c4150eb21d5c358870918ca10c465c42a38546332466e842f085610b45cd8cb9020e319435880e90e123e3c7c8864b0d750a8e151868b085a2112151c1e1085e10cc1518cae908b041c4228b6f173203ac7c248458212317c0738f848d17331c5c7810981d24ad2083c107002a042208bc4df0bca177408b89970d1607f4587468b8d1610cc54e468b8d162c923fcc88d08761f563be87f88d171a2c58047d18efa1f52345c5ad0bca137c2ee8117132e105425689a905460e3c21d87ef0efe22043e8843517321a9c34547d18b5a105425682a3071e10ec3f7877f110210542bd8c5f0d9f1aa4345c7090ea915ee35385bf0e121d4a151c41507d60f6c663895d12be2e3c21a8c550ec203ac35585bf0e121cd43ac8881110a22243bf87750ef2214c42e87d110461b1436382df09b61a04305865b053e0a8c1eb857b0ea21a2c36f884f0d9e1dae3b588450bd126a626f8997079e105454e8b1f086a2b7c07586ab0b7e4b224c0c85b1111045e20a83eb07d216b43ae842f088a10ac216811713c627944ef89a913ae27242e086a703b203bc3ac888911161de43bd88230f4e136c26e81e9094211f40ad815d0b3626040ea854b09e213ac38789e10bd6192c37286f91fde01a40844117882a045c1e78a9d164a2c7c56f85c101d21a9c964c759173b0b7c5a7c8890f23216c3e84117882a0f9c1ed92c917362dbc5cc8b9d01d61aac2df875911022224955877f0ef21a04342879110a61f445ae86c705c20b3432c865f048203045a7811700fe0a62964c1f7164a105459392c90efe22049668c5f25a31aa4967c5c30eb14b362e092cb8d4e1d62964cb1f0d4e03a42e08873082a1d642e081d9082a222444587790ef6208c3d384db03d215cc0ad873b0dca1b9c5908a0715e2052c0e852c785be214c3e6c8830f994b160948026a587076c0f952c189d6148295fc6c50e7a215495ec87710e94aee0ec841b087e079c95cc7ef256f220c3cf52b58b82076435384290eb2079c959c88b256321043d352af91062202956c3dd06ed4aae44088890efe1de443988230e7a4aa62b984daa54f0ee4952c40908914a8e20782c8a54310742df8759253f10fc94ec88111061fba221c5b90ba5110622183cb08814a6e0ec85bd083607922ebc6ab0d8d17562eb85710ba94a6633f83f30b35) (ReplayFast.packedGroup 6 0x50ec34b54558da21d0437c53c5855a0fe23ffd3c50ffd514e018854aa8a3085431f8351048d513e0278478a89b08543208246a6eb19249ba544b9016510c122485f88ae217a437c00b003618ac2888478900f201c0cb886f0f020242a24c51302a1511e9978808a88b14541988154a88720d43e054418c9621542fe86bca87f14c4296859aa87b1a64a1dc5fd0df1152e22a861709f211aa2a4c5490b12152aa1cc07b269550de2b4943589d6151aa19c6d10c56181aa18c4fb08d550be315851127751e9e22d87a690bf18f42404785906a1e121bec1c106f701ac055416186f60f941be405f80be078c0b0478f90be1e3aa16c00f00160612a15c63700c6091aa14c215024e06341a18247284f058c428c7bf0f3321443cc433f80ea121a19dc33f07ba0ceaa12c1d90b7610a43ab92b303c94cb603d932ca84705bc2e48546a8431884333541fa83a401c0d290d6a83b068c0d7900ca837506ca0e90af04e64362a0ec27704f242aaa0dceb71d5e09d47545419a21a42c418a9016a82f085c0248236a82b106c2de938c8e070ea41d28a528337066c80690d7031a41b20cdc703200e066c7fc4703834e063c83346fd8252053a350c7030bde1bf234ec6a10bda1a72a09c87b0f97216c3e54cd38dce1bac6695411853e0b7aa07c62f047d5036286859aa81719d435a49df8d4e277a7f4c6d10df53f06368862b0df507ce1f083db0b8e07ca131c433086a098a7b9c43106e93d967f48fc09ec73dcc7b08f651ec550262f594078bda1ad27e0cfbf1f821c747e24fe99fd21c8c38f8fe09fd33f6c3908fe8a80b154c5064f73a80a3dcc38f8f6ea80b1c8c3908f789ecb1c747b24225842600d415c8224a80702cc08054018e5e1d8a9ffd3030dfd4ff634a875ea7f708649fcc65304c54fde216933ca7eb1aac9c453ed87ce0b229c2d38527d94fce44687eb87b21fec3f553f186ae4fbe44387e190ce1f829f6ca0f03ee2a929f5c5eb0d694fa638783730a894f9e1b68544a7cb10b435a474f8e9e08241028a04a7c74f8c10181fd13f14f8e50281f715354f8605980da8dbb077c06d44ed89da1b729efc0b302054dee17686b8a6f34de49bd53dd84360a9c01353c380ba4f0a9edd2a7077e053a9ecc345048d49e6216844888ff115c23f5205a4f21c7c38e9204a4f348643919278a7af193435953d588ae019c24053d385f60fe29e8c7150e2647f29e7c2190c9e181a9e6c21503220d44045824727970a8c3c053c9833a25d29e3c2830c9e01b412f49f385120b1a4e9c9f313a61b944e849f38dce1bac4f947b1811e1ec49e2c8710f054f0e22b847f011e4f06403886f0f014efe00b801d02054ef615282ec9057219c41553bb88b6011423c46d78c0e1cc436b859aa7734e1c4cf53b78c8619a265ac3a7072a32d29dac395074e32ba9d9c4190875219643c87290eef1ddc43253b188021ce29d7c45508d14eb64378806a75742a4863826b21654ea654a81fb13fd4e9e1098224a74b2c3c54e81f9140d3fee03580a69ad306740c881a91ff5354e17686b69a1f36846b4819d0312349c0358d869a17354c68781891a15354e0ce81911aa54e8e2028738a743190c333539f8432193c303801b04c14e76398939c8f671e2c3d9539d8da6166a9cdc2a5017204029ccc6f70e990386094815081bb037400680e092bb10cc4ae538da71a17429cbc1d9084205740f2539583b2109407781e6a6d310649b453938de61bbc3035391880e1a2439e538f8ba64e3621f938b907e21043fb41f183b607c22a8c59f0aa2173a9c4c5a90d064afa9c3ca1103ee2a9a9c2c20503fe27e23a7ca0f04062c5a229c5b50e9d0566397874d0e9e1b44312860682a7054c007815888a3085c021862d065e0a2411e40af88a60f6c22840ad815e002c0565383809e11d23b7c4f3004a005c2a385450ca2121a3b6c0090ede1db29c0c5d326ff1d649bed2af106d1e6e433879aa6f7470c8cc871b23a94de69bc91970e32472a9bcc7230e2e46829bbc62108e54dd610c8369050a09829b8c05d022a4dc486153738c2208929b8c11500b601549a590b2a6df0de42a382fb09d6055a28bc50b0a2e166a9b6c61f0cd1463618183f8a30f461c8c1871b2319461e3918719230d4dae17d8376a6d3100421f5367a6ce3f6c38c8fbea6cf1c6c38b8fc08fc721443f1536588b6085c0288026a6c713ac2cd5361854a0b1a9afc62f00a211da401c83510054d7643887b0a6b7191c9aa535982560fe23dbc04d066605523b9c7730f6d02fe0ef80bea6af02ec081535588ba121a9a9c64d26a31954177534b88ba4d2a9a0c22b004d1e7e9a0879ea69f1a8c17949818ef21e92411c98110454d3633a86b2a697195424353498ca609829a3c21904c54d160978184a68704a40c25341910620da99fc1430292009a99ec2a505e54cee2d8851ea6734cac2e9533784321954131533589d614923c5c85f0f152076441881c8f2b21443ca47db8da21be23bec77d0fb54cce2d7841126631cbc3a7532f90e21ffa996c65504c11de63bc88228f9321dc3e4532ba57a20e2994c803106a1ed2991c5b509a54c8620592e0905b1ffc438882ca61b076c0ef8102971f197c8e8477f8dce101439d4117964a045c3bf8b8f0812112495383ad163e2c0498f8ab4971f177426f81170efe1d749868b8f2642)) (q (ReplayFast.packedGroup 6 0x198c5924ed788560ed42264e9da0fa3a7403380651d313a7683e8ed700c63a7283ec05900b6017483e552580b61244320952381224f069e0848092f7260c4bd80ef12ed5486021823aaa3f188c9d052c580e24b12a8ec641048952ee03994ba8f6f14543db551b825a053aa8cc5c903e14dc6048937100010f6616f879107b11ffe03a8b848a971ffc2a554a78a02529a9b9c07326e50af63f287c70579545e0e48152aa2b01e42a355038c5e540aa89c5c92585025604a81568dab1b541825511808e055aa87c07706d2516aa86c04d0c5a0ccc11e550b809611d2a84c42b1089541e0188090aa0b17f42f686feaa07014423c452f8a5e14a42cd55018a264e0aa7fc62f10cd53f63108866a867013ca1948678096219aa7dc32d047918661898618a9f301e49ad54f78c8e0cfaa79c63b0056043ca7946198c32089aa7ac2fb06f153ce16b808f27960912a78c2650cdd19b6323866ca9df195412f54ed8c9219a2a75d3c1011953a603680aa9ff707047fd54e780860a341be54e580c60d0c12354e38c5a08f2a70c2fb08620de2a6fc57f0a8d53762f59354a9b7103c97054d982964b02a6bc1690269535603581bf0155534e21692a6a9a320143b98226a99f0a3c05554cd8c5e08f2a65c40b089253261f382cca98f18bc11d54c580d606fc05254c3808608daa60d35d044d52fe02280a8a97b18dc1388244861b1e0c3c0935d0546089c9d38245048e100c186829f083e1dc43ef8356a91b016c138948ca9770bac3279346a6e70bac9b942c1876a112205ac2c10cf202d2a5cc42b089552de17d833489db194c12f4303860613b2a5ac2ad0c0d146e28d847a856317d434b40b5816a0ac2a59c42f089d52c62c4851ea95f190ca56c61d0cd152ae2d78748a8cf018ca3354a98b56147a0a2c1450269529e30b846aa94b0f6c1bf54a3808a527e3108476a8eb10bc0f65399a732447aa25d447090151162e381eea867146c3d35431894e02fa973c43125cd509e0fc8a0aa83b510ca2654158c3a199a9f4c62708ed4f4698093a0a79b171c9615399a24e09bc88853738c9e097a004c79500114c1632993e8a57701649e65299840250524d4c1fd257500de22a8036910718e4a25487780ce509a438c733253119c6338930490cf116ca4f485b83925112424c45b286521060339474907f1c449e8483584264dca419c1a9283920c6397939883cf07640f342278426089a233c45508cd11b622a846c905f0e0c4d441e983b207a20f2c1d903c9092610a82488903115c2404245842a0912241c45709051fee24a94308f531fec3d44825908220fa40dc84110491fb6420881a8f3b21043ce47878fda1e1a405c8351015206642d88189023216c408480f90ce203a3ecc8670fb11f9e43b87e68ee321dc3b8481590ee20523f4c8830fd11f7644187dc8f1321c43c445e9909217a22bec8330af91fa6417857c8fcf20c42be43d98fd20f623b8c7e707b100263b88008a87b1d04312943ca89b019ca26433f88ba0cfa131c21904c5503e10b940e89db1cc427642258c2a0892229c72f08a54e562e09394a707116c9c154a1885a4bc29bbc45b26ed04d60ee81348563086c158425f8432097a12ec21904b912ae22f84aaa537080494d423f842e08fa11ec217047908e610b82388477085c11d425b8432096a23ac45b08e911ee22d847a8cff1ccc33f474d8e5e1d323a5c72f0e951d263978748860b08741824237842e08da0f7c1db03dd07d60ed81f483db076c0f647518e5e1d4223bc45b08ed11ce22d8472a69301dc9a4537580ee4dd299bc07b266d4d7e22d935ea5b316d496c549f898e11daa4ec3ed07ce0ddaa4dc709132550ae1e28409078d2146275854285a3059401342cb85960f7c168416380c608540b18851285550c601d9430a78f01bc5c2c64d26a9133e33a869685d3189c26742e788622e12130c28300da08649e3864f05ce0ba4130549980da0a0ca2c47c38fda1f0aa33c26f28cd525e2c08542a92b0104070426184c211a61ae83f8806f00dc0618468a92702ec08253818b764e02a48c0a5001a04129a4c21906e64d22a47c21906d6194c12e545984325162414c877105150c622a860f28615036096859a8a331464a065477842a0b5c122446b88aa11aa123c215048d519e10a863728cd512e10a947705ae512a9fcc07704320dcc9fc54558c4a5152996c2192659523601681a501214cb61b4932ca8b3194ca2c548b8cee166aa44c04f01c1521e3a086968fff1ffc0484163824e063c0b1547d838a51f2a2fc53f28bd50a60319428a90b16c429054838c8e121e22e806f090d520602e818b024e509e1a89427289951fe0e3947d808202aaa3dc6210a26513a3f2c8830fca0f62a3cc647284151de31c84d508fd51d61a1944ca8e7071ca38c041014d51be368870e8a4f086499645238a461604293546d88160b1a23cc45b08f151ae3228668a8d310ac1ba83dd0891519e1a18246899f116c267432b8662145437f432186560c841fc4093842a024aa32c12702c5518e2fc85fb004d51861af83f8a887510c40544cf8096134423b44bf899e12fc2cd545f8a72166aa2ec17503a9211e43888470bd1516e10c8260a7b3191c310866c812b007406f40938c7e4f62000c09300020252a2cc36b04c1515e22a803108d5513e22d944ea877) (q (ReplayFast.packedGroup 6 0xf461e880af07720adc2058c3f0cde1ae483e9285102f205c59b4e5797fe1ac45e64c6b8cde41f493743d190320f4458545038eb2208c26d43d1aa720adc20584df103217942ee83d1166e128c2d485bf2a9e221440a882918d62c9459e84650aae1b9425885030d0213a42598e111c1e03042cd8ce3859a336605e867d09550f461e88b3699730cf43f3c3ed05910f4658584a30b52102c2df954f110a205495e8c6b19721b7c39b873b0d020f443f384e90a3e0cc41998cc3a7da1122635c46318d61a042584cb989d61472635c46326be12cc06082ca856f206426f82b70eba2d146358b2e98ff169c372873a98d716a456a939110e64abcaaa8b36856f0adc618c5ab25ed2fde26d88230eb521963849294902f1ac457442b789be0adc40b85df0b5e54e443280ae947f31dc2328c6490cb0eec1dc8a750cde1a7483e92672a7a2b5240bc4df10320adc2048c3f102e17142f3854f0ad6219465e8cef186233dc6358cf108461c242df84070d62169c372875b25ea1cea432c865168a1a246118c35147e30e421187090b7e54cc1ca86e50eb62a1e3948a818eee221a432c69d0d724a3c41585a9150e330461a8cf915021c249c886e5072a2192543c5a90b7e1ac4a998c5127224bd4aa7482b99fe1ac463f47ed8fda222a40bc4090e5e1d3499886f10dea1b7c340869b08e617d433b86750e1e199c2e285e70a9e15ac40b8cb919b23374671955b08461c2425185a50b7e395c72c875b0b36221427487e6902f205c6608cef19f22a043848465072a48f48f9952707722ffa40bc82b102e32f46358a790e121ac41ca9283242a0ee45fb48178946205a415cc7719862a1c3588709072a4a0c90a83b92a95205e2d284650962205c415850309d2387c2cd42b7856e1d7420684df0b5e1d3499886250d3617f437f82b70eba16bc97b555b99ba1ac46324c3f885a113a39fc42d05e51426284859a856f206426f8c3f0e7e32f46778c9f19ee16fc211840305f20e24373954f110a1f5c95e83190e761ce42ba82b70ee11cfe5a28b37187e2bec20386890b522064373873f10e64abcaaacb0b2aa716fcaa7c4232a831c243ab52f78b8a4bdaa9dc0fb279954d62b685ab0bcd4c4e1df80aea5ef159c2f34c3f9032137c6188c23186a30fc60e85a90b7e108c38492f70efd311607d82f28fa31f444134bd98eee21e240cc4df085620645ec85e5089e02bc205840d076631127f6c0430155311634e8ad520fa2cbca9e928097b310ac7f693cd2a86206426f95410eba178c2ee954f08920f741ef83e107c6102c597869d2aa64c4c5088bd923fa5554a9a8c2b2a752f661d483a117b22e046158c44aaab47fca9ec68916894c4e26f842b1032550c7f693cd2a821d742f185dd2a9e11241ee83e107c6102c1ef8b2f2aa61a74a9e955510e64c4c34491c4aa63028c0915313a55e4adc61a8b670b8210a49898759269e54c2aaac5a927221dfc60e553d976633ac0ba81d52a8e028ca9e55538d3a554caad955519d62a3c2ab8d0302ea13ac2a283792abf0754aaec651090d55565088ad50b521a249c895592aa9556e25084a30b3633742ab84eb19f1555625a84b10182048c5928afb0146125455f839f240d553e1da95552a9d55663f6887caaaf18b411c55559422554e2b18b24aaa321e43bb872caa9f20641d991c320fb41f455f55418856113c057840b081a0ed41d985c50bce16ac53a9540aa8f3f6c87b81e32135550634e8b45165e49bc93a86892a6954fe255859a9fdb550c40c842b09be047408f95392a821d742f185dd1fda102c22483b50766551ca9f554d858e0aa434b554b99c6198c60155498a421474984c04f27d129d69848a750aae2a1a984c5632611546e026951aaa8f551416682cb01720aa431683f309564e7437d55458c4a1bec2fe8696aa7f2c9455f8b4515f6284404486630dce3cb27f6c4df1032047ca9c95410bc61d742f295430d3a54fc1d982990536092c9af95450d722b5459b8fed15f55516350862d047e1bec02686d30a3d550e21583ad254954feaa0875d0d3a54fc1da945caa8310ac22780af081610341da83b30d3a54fe5928abf15aa2d1450880890cc61a24794553d8cc63022a9cc4df165d49760268236903310ac26f9537015e11242f2875d0bc6177433783dd07be0f841f184090816206408f94f724ba2cba989c4292a714976989869d15aa2c945a28afb0d121b9c799927309224972a9cc1e90eae4a360ad870506f13fb65748fed1689206698984df0d3a4f34a9c80c1024253f45978c2b0d7220645bb8ba916ce2e045d98fed8d621a24373928c90332064622c6b9188a30746568ca701de1ac43448fec9857092c1764819903230d467f86890dce476a40cc6b903b21704251881919d631fca9786b11fbe3f4424b8e7c903316a43bf887310f61fa440c84e9096612d428e86891856119461c5539a626048c143809f0146528c1ba837705da1bf4291853d0b361284a9d9539174233bc6358cf7193e29e407783a10dce3f12a9dc6b9186a2d9ca989533183a28fc1d08fc2aa732d1459286890b524e4443d88190962119459e5537876619ba5fbccd90cc62fdaa9acbc10cc630aaa99c6b1182154c660880ef186954be67f80ef18fd54b63118238aa5708e411b85eb0016097aa94c0ef1799549e3318cdca0fb) (ReplayFast.packedGroup 6 0x1084ad74bd98b4e1ca45ec873aab5f2c7c2e095ad88761fbc9579540ab57278439e55a9ab160e04ad484df163a2c9458f84a30b82108438486a70eae221c44487e10ef20d5c0f184daab53565cad155a78d4e321aad2c8810d81568e1168b0eab4309041aa559f8c5611daacec64f04b9566e2e195998e121d5c5408726ab2f07f44cb5595a74a2c041d88af0ab1708b49d2958b161d564e1349162ab23095cac7c0f905d9563609082ccab170e0458083b115e2561e1fe9586ab131f54436558788362c7c2e08b2508761fbc95792caab0b4af439d5583961e0804591558190e61dfaabfd5772adf08a414d82910c921ee2ab4c5c101de07a2ab2c2c727f318a411e482b8cbe1b221a9d3f9053108b61a9956f081655a41a98b25089210ac1f383e5015e1d7c2e1842910562c043848757110e1f84ab2957d15e20e2417c822d06aa196412082990146265aabec2292aee55ee3a082c8845b102c5929569294211241f3842b16022b7c35485c308521c243ab888910b208b4ab2557784520cda116c6c30d020b24114822d15e20e248ce93a1233155963379565156955a641583b5160220ac1df8381164a0d4cabb9568aaf3102c61f55778b8610a455a865f0e121d5c44387770e4e1b7c96c84e0aaeb13ac2a25571a7de0d52ab4c353105655a41da83bb160255c45935569964e55a4205844908562c04ab8c5c32a9e221495e8b230b461dfc5785569881611242158b01164e102c22483e50b8610a4aa78709110a221c95e87e10eee55c4ab48b230b462c840a58339066a1b7c114873b156a0f341c9957384860d52ab8c40b08920f9c37285a70e6e1a0416482291646154c3948393156955be0ff8b2286a70d4c592553b85f21c2412183550fc2221caa74353881620aca9d8ed7015e2c041c083bb077e30fc5788ab515be0be41a9556d8b8a15ac2f3553b8b8610a4415953b076a2c94ab687590eae1a9c3848cb6aadb1d74415953b076a0eec59283bf0702221c3bb8b2716022bc455a87090dce5552ab5c65f110e1ddc3f088850852076438482f90ee20d4c1ab83550e561c9c14e8c6702b609042a786eb05de0bb467285c509d61ffc2a2553b964a52842e184292a7654bc3ac553baad21aa4a9d5569a9422b7aa9dc75d2a762c9aab2c65f07264662ab1c4a309b554eeab28885257a102ca9d844907ca558cab3c4df163954ee4448791110a4af4214840b2a76265c07382df053a112416683e50d025582ab2c885257a5284205844907ca10acab18b1d01aa222c95888890f22170c21489971602039c0f482e106861ae48ce55618e7a1ce42d386df0dce5582a9dc3cf2a76265aab1c5a90d061dfc39b86df0dca55865908af12ab7052c19c43538b8610a435482430eb2221c44487e10f220d4c0f182e0aaab197c393554b80e6009aa9dc0e705bd54e63548c86aa5f1aa43538c5eaa4f1b943738c96905720ac50353ed90fa20942e7528f8e122a1caa7482b830e07ec4158c6b251e4e9298ec3950e12553c372855b150d3fb61448feca5ef0354166528fa51e137c59152eb8b4e1dfa947cb1d16462c9467b85c308521d64442888711164af43f092b1251e02bc224875d08562c9c58085a90d0605741ca870925d61cf2947c42907024a3c3ae8b270b521a0c3bf873d15e20f34aa18b0102ba1c241ab528f8b8610a42278c3f08562b7c580815d03d233e60778b1e99ef1a9c58f4ceb86621a8266dc0ef19b532f603c9342990f4c743ac4c6b83ee265a5cdc98109b520ae20593a49033171c4ae44e9881a30fa258c4352a750f4621487572566079a15bc81916160f4441584df09d20adc97b8b2f0b4a2cf215bc2b708160f4426f84b1105630fca59844f082a31ac67c8cf118ee2eb425185bf01de2e6a635c3d109d220ac97b4bf79046135a5cdc7090d622fda258c2b708160f44258844f10571d745a244b1885e10b420a83d109be12c43ae8cff19ee2ecc415952f14eb16fc409c4a30a0512c6217842d082a0adc20584e907a2137c40b8a7517662e845cd8ba92662128c23285bf0d02204c2584a75966e170c15b80af081610b435c841507d20f9c27a84e907a2137c53a80c1023a034423a8b2f0946321ca9793310d0212d4409c813255e31aa643c4a31fa2136c232881f19d620549988681096929d62e184f5058e0b343148a75190e12842518cf70e9a1714197939d0dfd321e26d8779111231ae384875a94eb038ca97812308a21d32274c3d1056e102c26f859d0bc616ac2d794b3187e113c6818cff19ee33ac5d9882b07ce16fc25184652a5e136c40f8815096229d425943d1856e102c40c83d10b3a178ca598aa709d22c2c2e1928e94eb030434082cc89d30f442f180af0b56177c1dd83b914ea31aa1e8c2b71032137c1e893ed0bca177427495272a72330465e8c87171616fc251877f085e21cc9e6881d01c603ec26d86b118a154e6a9384230e1254e42df8ca717520be43bf8389085e07c4439815b25991fa6358875889d3076421485c32a4e54e46608cbd190e128c3bf8873255e1fa43ac875709d21a8c358870518a2151c2a1842d054a0bbc03c9355049e149aa9cd527251f4a3caa753ed87a20adc20584df187e52cc205844f082a549c9f655338bea199aa93c5a9165d4fb655388170b861d64947cafb20fb221472cd2bd0efd)))) (q (q (ReplayFast.packedGroup 6 0x4ebc40088050f161e1cb138007018b04546c84007811a001c0625627809a356c0218d172c4b06746c856238b0e166423184d31a76378c25783e107e60b345665621a6b6375ab0fc0590316022ab0ecd9909163682b0dc7b50f0a4dc2b0cc6432841585e31186669b5f0da4a164d7783ba076c0c381a3031636bc6bb8369030958462de958ea8cb01640c59464a6cb077c0ed9610925314cc1bc49258216351a477c3e107e60b342cc81dd0b0e077c0ed8de31a764d946d582b9124a134c22d8027043217ec4778db72c2e09949aa82251bae1ebc320806705460914169810b125203bc6a35617843236dc2fd85f3121209ac3358dde924b36ac15c81dd03be24942578dd308b6009c2f98476a6cb34ec6f1859903ba161c0ef821726ca009c2698dd3095e234ab0ac1dd03be08ec10b85f1004d249e20d843c924b07740ef8925124e009ab09c11f2619584608f8100ac1f17fc35948318b6610444184c4984123122b06c6270c4a1472b05c7330cf6166ab04c20712e9581e0bc817f004d5816129829499330ccc64c560385560bcab00c5a1096957fe37886f50c0d57f62dd957f26fa1742afdc29f01d657b2afcc4330b9206040f855f78bee17ac37f55f5886605b40f655f38b9205bc0f755f18b9205bc0f855ed884e1ac4964417d886605f40f655e98f3e1752aeec5910b16151aac7c1e7274b1e7c2e84c4983fe2a6a116cc49045a4e92ac1c67709554e4621495dc845b312454e822d2b0545461ef83db049a563a88dcecd22a209c488d4c998c5a08fa17ac24d052109461db825105210bc617a83e705e11f662d093ed272108b63ec8c49153a08b464c55c984960582641c39b071e320aacbd1af0e42469aacac431293b092c65bd49d05dd3266acb8b0f159615ac1ff841b163e2c94965888d0faa10ec1c783a516022ad4051945c992b1a14ae147d98fb20c1c1c08c49153a08b421485c3161e2b2caca83ff2b591f666248a9d045a1f64acb8acb164a137c3438b1c8fb32c3c3ec83fd08360e042e1843b0fde1fd495788590eb21d5c3848b250d4e1b2465b865f076e2fba3eccc992b8632523e5c6b105bd0c6637384070d0a1ce443c887b0fb21f2c18c5597ab2e2c3aae0c6e70dd63392624cc491649566e2d795e8aad71ac45ce875aaac310b4177552f8ca60972967c5a30efd4aae21689e299d3170c21480e92555337e206875d1dad335e20693309977197c5fa4c6b881a1d742274c4998d62a741168c491595319e039825a989333a46338ed7187e4c4c66b8cbb084210946244cd78f2222249674cbb987e54bc61f86b90cde4a1432f8bc717de0a7c07782de98cf33a466b959b0eba222442c8885257a319c342840710562ad41df844907ca5582633ccbb19be319a65dc2c1197610b4af5927919360e041df84032ad62fd2acdd59b076a170c965954f196d566e6749279259f54bc67c4ce987ba0f6c1fd840d081233a41df8b270d0a2bc437384290b861ce443992af0eae553c3828b0102ea0de267cc429259d337e2e18429053e1aa43ac88890f220b7c0778cde99d333e42048ab52b822bc266bccd719d20efc67cc4470cde2ad432f91d699d3103466dc75f015d335e56595c90d021a143438cdb07020efc1da8b010842335c2de8ab5163a2c9c32f85b50ea21b7cacc4cd78842335c6748bf30b6a197c3a886df2b35336e93c8cf918c6109414f85c30d521d64444879119b60b7a67cc5bd24f22b7c212829f0d521d64444879119f20b7a3bec77d0e595726af683bf076a2c042108b23156a197c3648853255e5722af6d27915be1094af68b22a5a3109496855ef880608841cf831ca5571a9c9558874abdb16f4a9c47d185be1f4426d55eb885a2112af4c75d2661579e2d4873c857b0a7c15e55e38e120be49f98756abaf0da403b934298d72c9454e822d0852575c5658c6b164e10343ae8c3f163e54bc56f8875053e03bc5ce4c6babae31ac20386852bc6221495e873d0b52559aaf2d2af2bc74b2c58f55e188121132aefc72915021d5aaeed2b303d14d3e071934eabb71f943e382baabab575416f55d98c5208e2aebca0703f62c8a635cc6b140d575695887d28633088415d83d70631574e12582eeab83099432f839f2b8157462cf85530b9d573e89c95cd847218b43148750ab971c3c8ea55c98b765502ae3c5a92721571621d929d10e912d625184b4ab871074643c6a710db16fc643477d8efa21b2ae0c66f233156fe12b8f72ab7b107421d55bb8d4249eaadcc41d0ead568e1cb93b2845b08b454e42c188560b02ac5c3b3089121ae412886aab0f4abcabfc5bb2a9d467e3848728845b08b48cf8b0eaadf0344ab7530ba55e4b2e2e084292595467eac5822d08364e94ac1919f0dbe4c2c57886e7164e104c2d78751164a1a0458f85c32b4d4c2e0fe89972b0615ac59295a3232e1c74389930aa33f07f44cb822d274a562cac38af1081e467c1c783a516022ad417d80a32afd56de3248666ab5f1aa43ac556f819a009a8cfd19f2b5e028cab755b584520a42ad1c8cd119e0e3c1d28b01156a0bec05181d703aa051c0a081712b46009c0668f8eab0f0e6cac355af956a2c94337865f233156a631384789f233e4439d55a387ce4f740b8825106e9562e11695832b46562cad795a8ab6721cc95795b18b86553aad7c381079a) (q (ReplayFast.packedGroup 6 0x36ce132866f03b636441168ddf1b6e59242458db2924b592c090800700de047c5e785870b2a1144292964f1ab6076c2b78d910bca06244928d50ac9f056cb26c58f0b2a1512b25c265015936ce713826b1b6559266d8826b1c254aee31f92baa75f18ac9d7477b8ef64e9ab23c3f307c2077c06d80dd00920b22b22c121007e02a2b21c03f01b159060ee81df043201ec01347b18c3600f43d893a6ac2707740ef9612ac7f0cb4290563d91de4d52a13c1db1626509c550563b8b86079ab1cc00b021558de30582710cc958d6039810aac674ae421e56319bbe124c6eb562f9192226c10388dea9df01eca77544983ba5122b16cdb704e2377ab15d627131904f62e195b125664e5a004c009027958a668d8d26ac4f36440038d3b022a044468b80691a8d588e116961fac46587c24584951c45588e7058e13091e383ab0fd61f1c4d58862f885f3004d2f3e3138045179d5876b0e8d94ac3f1224719561580865852b0dc1dd03be116c0228026ac27085c0218026ac0b0ef414855d7a8d6151a69ec02b006234f2a99c28b0cdd4c2e221930b106d1ece30e95330d35031e3d980c69a7300bc0158d389933013464c552584ca19a268dcd1f0916346a9a8c3f307d2077c0ed810b26a20cfaa75c783011552660858122a8ab13149d7c51108e54d2e325934c9be319d431384c50d3536be02e84808cdb01340ab40378cea4f3a003c66d1bbe00dc00387231b9d03c61358daa800f19b46ef8007006e03c43c5849510034d946e940f1806e19b46ef80070a9e0fcc1f085870b2a1c5c6f8871d1bda37d431286d10e82515437d814d065e147c16384710d3903161b5870e806f19b46ef8d3b01e200dc4008dd7018a345c0228bb9a75e374a062c265005209dc13c849304e201746d58dcf1b6e0134a2c8d5b1be203140c38d91022a53ac42f40c580ba00a40ed80c51b5e35ec42f818b29d5200601b866d1bbe20045dc8d16900300dc078866d1bbe010c6d5826b10012ee61388801a69636da01bc66d1bbe03c43de80370052376c69d800707e60f843c594991a2e12642498dd31bae014402784c5058e36ac6ad84731772089c3da87851002545e2fa869aa93301140208dd31ab6122c6eb8d912c26351c0889499014202744c6549983b614d46bd8189124b078c4fc47bd8c1e18446e980511b551dce11882c6806f03c401480110026376c3368ddf1a76001c1f983e103be076c30486270c5218946e982c71b5637b449294991a2e014c24c803709ea4cfc23588050f0e1dcc30c8dcf018a023c02d80590f794dc602e805b00b2375c6db932d1af500de6ef8d17093236ac9b880370f6a089c30c83072a2e373a01bc785100600dc047805d00b2375c29a8d7a806f00dc55553719a2e36ac0ed829b052a0724aeb81531af60c1c11387b50f0a4dc40c88d90a93337b46d58dd307c2161c1f785950082356c292833d0a020c5457b49259b5637b413a827704d6373c68b8db729322492a31c26504f209dc6e794fb1b5503c66ed866d1bbe001c9b28dd303be0774078802708ba375c9d7c48b0f1503c600393651ba623bc3368ddf1a76085c10c8dab1b6e09ac3c5848b1bae14d45c2833f1b2235ec6f48d470222018c0785375852a22ca9b2c627179f131423b4bb98a2614446ad83151bd924963888df08f1f09b40d780908cdb19b43c788ef83ba077ca31466da9e219b23decd7b2bae36da336c66d1ba634ec1f983e90f1e190c32486471bd236dc1778dd70f7a345c9b28d911a8e19bc08882d7013e263a3dec06703be076c24694f312491e3ea0a80068cdb001c30e8051008a013c6d58d170cda23bc5dc866681e318ec05882d7048a1ef43c780f109aa4d546eb4bb99ab6345c1f983e903be076c31886430c92191c3228de91b6e0bbc6eb8df100b652046bd8bb9038650b41a0944d0f82202c24184d512492ee66f88db71ab636ac1f083e907de373c19a829106ee0c441a28bce91df013c6ad80451a2e00a46ed81a5284219243238db72a4a375a3c5c1db045a3642336c26504d253b46db400791de001c6e98051008a36ac68b866d04ca09dc1348ddf1b6e1884a76466d87c20fcc16688ef1bc634ec0038dd30cda01440278d5b008a00a49ba8ddf1b5608943da87850572345c3c588011bae124c56548018a6a0cfc400478b9bbe36ac11287af0546345c318878b0926375c32a86511b6e37c402d8709048d1e2e6d582b91a2e07740ed878b1772061c0c59605030a35ea9bac0511b56378c69d82250f6a1e143d782a3009e356c0228d170052076c9ba94211bae1924322805d1b6e37c4a26948101260d046bd8dcf038650b29bac53529ee20066bd8d47021e587a336c0451a2e376c4008491093619b2400c0451a2e013c6ad8ddb034a01446d580290b1e16543c5826504ee09cc1348ddf1b9e36dca2c93750a8d1e2eb0d8224800f34ec6f188ef07c20fcc16685990b0e16542318613095e134cb1182b91b5601346ad80071bb6147c27d8b2a800f01346ad80431a2e118c01485870b2a001c3c593af0ffa20141518787100208e43168ded0a4a14045954801809a356c0218d170052076c1329371030e062c0d18d7b1b9e50b413e83410a6a36dca268dd68f171264246866dac42377a003c0431a2e08bc11a8007093212346ef866d1bad001e0218d170052) (ReplayFast.packedGroup 6 0x1bcb2254a780ce5472a29c49728a5481601d94a6a40710bc9e64327a40a1c4438c8717240504ae193812a8a3718ac28d54c780a2531aa5ec40d2b35503e028940ea8ab10a495b92af28a9518e21795f0a8ab170c9e081e50e0a056c2a354498b42174aa1dc5bb2b4d4f0e9af82e9058d4f062148756a6e310440a586f706713dce1258f72a673170c95b92af03ca0d1c3ab4ded8b7617426f4c3a708810d2e95787590eaa15e41a587e49baf0f9c1ed82c880670e2c2204009816200cc0044dc5a5b6112a6dbc5bd0ba64e0441b86a3256e4fdc07181e69b6717449be8756985710c46154db182da10cc1ba4daba58608b26bbc2ef05e602ccaa547e7881e1f9c19b44cd880231fa229c69508a512f625e84cd0b350d6e01886352a4618d4018860f0ab6512c235435986b60f4c1ac46d584c607c204ac047012904ae09586d49ac3016ca5e451b809e146a6a3c045015534f601e861b08d534ee73a8faf04e23e7a014c1dd03be00a2628c62528752f1e3a08bb98bca1d7a477c1fb1339220e24984991c1520d63139454901731443538c4a900301c408547bd877e0a423d8c0692ca11b766ca8d9d09123662047c61b007a1b72000c001011e01bcb27963c8f17035434b40018002345a047c0011a2e023c6f18bcf1772375a047c08f1bbd1b76a53831529a1023e6f1861d2b6e378c30e93a11bc61874000808d011d11fe01e861b274d023e68b8dd71b6e023c23f8007007e23bc333447f9bae019c6f480691a8e4ce426a87c11016120a047c6390c823712000cde308fe00046eb878b091a2002000c001011e378a268c20113f111fe6f180010016001c30e84cb282a17d434d80d10996138a078c991027225d2047c647282900066f1847f00020ba49b840018002377a014c2170092009a000c47f00fe378c047845d000200a4018802f005a590417484d0800311fc0008de305d2374a000c47f011a378c0ef80010016015426586dd01be043415982c50f610006000808f08fe378c3de83f307d203c469e82ec8f7b0004047845d08fe01fc04683f307d20bbc6db8de900b61ef4024829526a234ec5e347bd9bc6132c04681dd03be1b7401380df021a085c15987b18f6236aa000c08f0002043403d930d1a8e044c6c8400188fe023c22e9641008e356c046808f08fe183c03d80010f064cbc9ae846b170a01ec22e96410092183c3de807f07e60fa469e82f329de4cdc14d83b7140d0006b1280008f7b35dc09c822689a336c46b0862928920b1411f832d0531023e23f8de3110619d40468de303be375c02e84d12782023c3c1932f26ba20d426580df0096011c3de8dd31ab611aca5384f51bda50f46d94835811a378c15982c5106a36aa9e0c1df2781134602e8de303be04349e180290062036c2688dd2a78704346f186dd021a4f0a441c47f1bc6220c0868dd700ba1b7401493c38c6a02346f180491b56132c06e82b3106a4f0c3d74d3980164c32441c88308fe02346f181df28c634e49e0c0292781518e0398d3d823a4c32441c47f011a0fcc1f482ef1b6e016c6eb8de9110634f46a353c1806200bc6e98dab09a20b1406f4d3d83b60474083447f88fe375c6ef80070016378c9e093651a794f062498635000e0154b13808d2782023a9e1d3ad090134e6b188dd71a8e377c6f4863309aa4f0a23fc00700f611fc1f4807507e60bb4005808d1bc603c49b28db71bd234e400380552c4e4ce43e08785011e4dc66ef84991ba54ce631d82451a770b5c6a3447f9bbe34ec00380751a8e01ec6db8055011a378c99c94f308fe37a299cc4991af6374a6e7d3390e7935ee262935e88ff0fa4003807507e601ec1768de301e319d432686b6811b378c13294f101e258b423f9449000e01eca7880f12c5a099423f9449000e01cc03b8dd71a8e023426a8de90c9e4d3223fcddf04ee36aa078c0f11a2d0236a788dcf04ca58c46bd8dd71bbe4dc413b86351b5611fc3149449101a001cb138d3b0f0e002c015808d28c6062c6ad4dcf9bbe09e46e754598c3a51aaa24c0492a49509e6db8dab04d2345a9bdc04f289139160fd8b349b0f198c1164d4f9c4e12347094d419a9e078c6c3492582ea07421f7cd4f02223502078c9251b9e51647228097124a0fbc1f480f100da0dd4034800b1b220f842248d7b1a8e076c0f1937b0dba589a9bdc9a707162692722d45900de01b40348d9107d224941f0844926f6509cb098d471b9e375c26a8dc504de3912b09d45900de163c07882650b2a52b4aebc6450a994dee1f4945900d20fcc036937aaa4b18a4162823aa8b3001c132964486f7232c10088e081e3364413281dd03be01ac003803f2c2a516407882192c36009c22e837b03b60704b11545980d6001c01f962111de5492492c2650b1e165449281cb037e5934aeb94590a8d1b7626586dcabaf24940df81cb04ca163c2ca96130c3a575ab09d64d2c961174b0980f0aca3046c003564bac9a249413296512c96027447794acac97592c0545651924a36440e581db045a2f3cb0f564d924a06fc0e5806f2c992496492965100d635eab28c265000e00fc09080a4ac2b0b14b0a4925924a593e005964b807e001ab24d3e312e958860ee81df2c4136ce1f085870d3a1a6c312874c81e3377c0788db6924b09945e7964b0242001c036806f1b6618a411e832d1249))) (q (ReplayFast.packedGroup 6 0x161428f45058aee20a428254918ece20c29cfc76726614e6e02d8246a223444489395931dd54446b75827104ee44424f2c5bf0a050c96034806d05d9023604696ac84bb05c4adf40a587da0c94164408d881e029404683b908920ee420783e507ce55f4057408d957a0294b61825d085a0a9497c868f0d261a041d6872f011a279418f82ff27364edc9cf93aaa7370294b61825d085a0a9497c86810e5e331c1d683bb021a0bbc9fb965b00e6194cb828ead01062984992c709219d4be6397840f2c460b242c3832f0ea10976b6183ad04ba2f2c5f18c070e121aa4867944121952e3e95786cf883e1b3a12ed6c3075a0eec5c7959d04b92e3eb6196e31b225b941d683bb014a1cbc20792f929224e6c3a0831f00825afcb70425d84820974b20964b0c92020c5c79324a9235b0cb7283ad07764be49cd8231007e0b2a97ccead25f2020c526539bad860eec08694c529224e6ab71d6e52dc54c96526932518f5500e77a916b04d244c218fc40f063e500ab75cec304d63b42b72d6c3088a4342b61d4a12d85583e2fc960e998b0f443848cc4adc3103c11896e4889b10bc2264b8f95161aa45c756c3881e5b84b6156d7881e1bd4349874aada7005412d56c3ad86550cb7656918e0a056cb4856c386825b5c1c990beacfb1914b75870e814b5b4cb8480a5085a10d45ca843119661c24b3e83d0aca71c2490e40a5ad865c24215842f19b60ee40528c672ca50296b84842b085e336c1dd971307725c2c05292f8ae275c5462740a599b60eec1dc9709085e10acb85844507ce043405280692e262724b8acb75027a2932b89cc4f1712039c7dc568f8d4e3332b2fc4290b865a3c67c40a5881e5c140524cc59712331465f965f25695b5621496d4814b1dcc052571185f60dd2b85cb53145a04f45f15709ae125b0eb698b16ad3340bc0c59088a8070afc1fc539ba7360eb41dc83bb28065b0cb8b80691f0a5a6407389c91711500e03580712e254e6e20783ad07720eec08697152e16500c16382cb27365c44b61cc4f149a5b0c5ba5711ae1a3e14a5793ab2d31500e08694032e0a5c445e58c4f149a2dd4041815d1d2d5c2e1dd83b9075a5c540868231014a5c2cb8bd2f9145a2f8cb618b52ae2b0434a168185014a00740809713ae165c4697c96991f094be64e492f914c15c3e0f8807125855c368598f8505ae432ab85cbcb25f22932b84c40f2e0f1d7c2275705807e0292b63c4272d8d5c0e68c8dd104f23782b80c6f9066d5bfe0358184adfb1c241e856fb87da0b1ab7cc03f014d5b26b648ee0adef4abc3aa56f58ca601cc12f56f38c8a1c3ab78c14b0ad20742b77c65d0d8d5bb66278cc52dce2e22b6bcbcb180e2f8c5a9841f2dad5bae2f78668add31ac467e549183da01a4a4856c78d6216fcb638b4f0eb55b9e21296d6adcb00fc16356e3881e113ab6ac2a505da4c5407186a32daa58ea3f3c2330fcd5b862178448adbf0bcc176864f2dbb01b4a2d56dba38e470c35f91c4adb3010419d56d78d52595cb6ad2b319f15b4e21c968aada350b4a6256c78d625b1ab67c15d06ad5b362e19396ad97002c12d552faa5e4cdc12d80770a915b26767826b1e5d5b1e07582e0ad8b2a2c9508a7ead87057483256c182fe07bab5fc3ed06795af6200873aad7750046d456b98e0a4f02b5bc3ff15a55ad656994f316695aceae18b34ad631aa4b57c6b921955ab63b390d085ab0b543aa56ab8b7e1d5ab54c16f03a15a9e11482caad4b0ec449256378c86181a08cd63701d20462b51c3a515795a86208957cad3f1d9c870569d8cbe431a3f4c5bf0fd15a6e025851ead332f2c0738b52ad2f01a403881cead2b106cb1b56938cba1b22b09d613111904fea1c85488277149c2a44005827e001409d5691a7825a3e95981e4a51b4f0494681e4ad1b16042c884d2ad0b1074b42534f99f24d3cb1d568b8eca4342b44c73305520fe2b43c34905b1595e2e1965686970d2c16d568590e621fc99cd3392c250b460b582d0acbb1004b2e843ead0701a4054411982321e92b40c229052559fe0eb81d100d602a216ac3d705aa0d52b33c1dd05fa279207fc0ff2ccd2f66372855b17b159f60748cccacf70e3c584567995ce090c55e56778dbe1ceab3ac6f9067159ce1d3838f14c159c6b0381f0acdf129cb27566d871e2e22b35c3ed07be0fcca5a566987da0f7c19b566781fa009ab32c141004d598e19b8339009a08eab30c685185d57569ca84252ba9596e177965b05e552d697294b507f1597e65f80e9171159763f892bd0999596e039945aacb30bfc1fc565781ce079aabbd577067959561fc92e50552181ab11c40f2c45594e7c2965318de03a45ba565381ce03ac5d35651ac664e5ab27c1f1258659360388104ac973ab4859964180da096a663c2a5081e000466382c6ac7b0f5c16d563781d217040f3563184620b2ab12cda705cd588e1649615863e0fe2b09c7d5087958262e080e9135157ee3ea843eabcf10cc1fc55af8d06579aad3c65f220d566e1558c2aab330e8c220557787da0b3aaa5c2a5059154e62139538aa4b108cacc4dc5885a37121adc48b06b5548e31b96368f1f016c3c7551d884e56ba477c1f711dd094604d8250a9e716fcafd4d1b8412582218cc39f0631220e4418d1a87a3170c1e854ef881e55daa46c49b29194f062e193c0a9a3) (q (ReplayFast.packedGroup 6 0x5c023c9c4cd08021e4abd5cf5305724492b72c5bd08361e7e2e9879f03cd2e0e5a6839317052d765ae855716c5563e2de841b2b1d59d6b729674af530e3c4be57a7872a27529a7d2af256e0a94218934eaf4b005c0058156af4742aca9690d8aa770a7c16d4385870a54eabd0c2212261501e9db8643280d5e7eb3082f92d9e1f7abced51d25ea56ba9f7c35727de1b3abcdc6a90b86076417c84232d9e0a7c44287a10f9e1d6c0f2835105b55e4e97a873ca91b0be4b67531b8c3a4c6a6b0cd6127965232680c62d0df532a66548d01195532a63738ca89fcb3f947e487211fe95de61d983b906093246314823e86df0dbcbc94a6d94da5de46485715801a5c52bccc00d0016040abcbc66705250c46189831120595e5632f839f22715e4e09786d8ac7b0ef411780a105211b6636c8304a5cf16fc07592e6aae7090c1c9963d2ae5590612d964100ee0732ac0c1d915490b5616a9580ae6f059cb9b5791962e07f455248138b7e1a9c409578f88020e0c97589e12765215e3bb8856af1b2a04395578b8dce549216ecb4f05b95e261da80aeabc30ee4af0578782e601a40ea5785870a109ca9d56718b9259c2bc1c27122d5595e213965693032604ab157818b9250d2654c6e519511fae20182b506260c243f5474baaae57643a5577f844242a239cc6850e715df616b916aaef310e4bbc457988021cf216ac405255e0b542bc954eaef73ba4775848f1dcd5b36279813507e2166a36bc6510dad59be2c5966e8f475b343d196918fc25a42b67c29f08061dc2b48c7092cc11ce63738738acc30be41c396cea5cf1ac4ab14d05a57a56ba67ac0e325cd33ce218824b0852170c7b9969106ed30f695e8739061f1f243b8830f057530ee61d8cf5187a1a1c6824c3b98761a0cb304c3b99e630ea229c41308a55de653683a714a95db6115976caeef104c1fc5775858e19d43148696aee7007400b8104aee315c472c576f870e0d5a680c6eb1a015db606b82c68db71b6c2798304aed716fc5d35769849610c4b6a5767849610c498a52e3883a4b8abb2c10d09cd5d8e21a85fb0c021accb9257618bf61804359575fa56e4abc9a7575d8d461d4abadc75f2af15d661fe9748ab1710acac545038ae615c428142d585f20b52babc5690a415d5609c8b3aaea71014ad75751842e086414956e98456035c1654c7badd231ecba7c6a718dd5ba635496e893c710bc4f1574d86020de2ba5c42f0816113a16ac70905a90f561ea87eeae931074b9c57478e125d1a3cec79d111529b61cd83a114d94b9e0ad87050d464b9aba3c42307120be40ec85c327820f44af1888701c60a743f095a105d91ba621583b308951b8637086e90bd15d163238606ae871aac26d5741a55e5472adfc4332b7d5cfe36895f70e1d5cf61298296ae77092c9734cb78862092c1d9973b2562222c9e08cf90e0a1a8c65b573b876610a42e1931f03ca038c0ad8c2b07da3dcab9cc39b08795cde1808f729da70ecc057487f87be11223f5c7eb10fe1ce26d8d5f502da3b4c6d8573586020fe2b99c2a525c20b24024972f8c4608f21ead2b7263d0b8613b919885bb0b841ea82dcae5b187c33485f70df55cae31182caad8b105c21e534f88524d3a394c2f9110a221c3eb87e10eee0c6c1ab818f0e515ad62f586faad3f04bc18254cd80a25332983c2cd0592331602494e2811b007c00880da8107020c04683ad2d59023604680832a862c5cb5b972f2d3e0e9cb624083ad5a020c1dc8b090e122d0459a93071579020eb5a80830822331421a8448ae47107443a570b87fe0aea427c4170e1216fc42756d180160542b31c4112cc61d4267ec2f305de01cc9ef4cc5954a5cac67e80e919890086010801301b15a2e2e1842903c958ee20886f70b661d4298fc4292c75338638492fe81072d0c67096b5010610d4046968b075a0ee498f85c925862d0459a80e313bd4c7e61d8c3318424c7c5df533b88e2053499d4ce1ae665a2a542d72300860cd2041d68b2a86020a539ca730ac6156c6704a73950a155c539408381065ab2832c65f2e5a31fa041d73516120eec1dc970b154a283c086815d01064194b688eacae6b5cbcb9990bf2ce759cc58b5733ad6a5cc62049278ae5f5ab442296b5085a5ab2b96c55b0dca5542679c68919e51e9642c87a4ae57042459a57298d46038c178572780ee0bc2b92c21b04320bbaa09d4130e713d368cd911f05723d32b91c3352dca08eab90c24f05e14f1639993c4ae3f17d434c571daafa0bc2b8dd71900ee0bb21a6c4230b864f041a681e4acb31cc4b2c571985e60bb4327945aae2f16c49b14ea99d6e3aac1358ea8ae2b002c08257138da24c3c37c570989d60ba429256f589e6166ab76c3ff087d06ce3d1879b03655bae3828724a51b170c21492b7255e4a32b72c3350c5a0ce2af3c2fb2bcd564e14f9592acc70cdc3149662aad716fcab556e3880e31fa7d8cfb105723e5a1a5c4270f9a0d2ab5acae7011a5ad2b61c1812e215afe20e843eac9701c40c247dd910a1b3a16ac41f255e1f7416a87e48f97109c07587ca973b1aa42138b9d2a39575621382df8d520b7a0d8c07f036156fe2e4818103e95676328870eab271aacaea557d8ca61c3aa62c42f10893b6e13a91629da75bd41bc4ec19da63b0413a8eda89db5c442768378905315fc28f45778b26) (ReplayFast.packedGroup 6 0x144ca17987307ea0f8c6b68e010d0262026b6c71f1b9235b4a148d8c9ac761cc1f883eb06ea62442458d811b7a37e4398872f0e3e1c3c70d85eb0df250a428a8d62b12361cc1f883eb06ea1cc43978dfb1b7e360ca148d650e3e1c3c71685eb311b145437c588b8e3e3982c37c28930de61dac38c4d1141e2a940fc8b16b0df0f8c1f584490e5e1d84b39ce090e3239a26cfcd9f0a6a0a246cf854130ee61bc6cf82890a8261c4c3b4d9f87ea09fc1f5804305121f6cc3b989130ea16342c9988b0a86192c177870d0c5e11dc22d806b0b2e0f8c10b8bcf10ce1124166823f1b3e59cc05394d702de009c08380beace71cbc051988d09be1d8426896731c11367e6cd848f1b3d622e02198912a063fec289988ab1233754c47c48b1bb162362c683eb023e4b0ac45c04307ea0f8c1f8862f08ee50bc19c823f01aa62265e782ccb0df61bc6fe5887b10e122c2478e10b10f389424a8e0cb10b1c8c712588389be11dac40c86705991f6e3ed9877851a37823edc7db051209fcc3b587f8ca20cfa6c7d85f1b1d61f636f86810e6d61ee3ff82eeb0f31c6438b8dfcb0ef0a8c6dc8dd128ce35f438c8df30e4614dc6ee47db85120a3439787fd1bc2374438f8def0c5a1c646f987231bba50bc6ea87db0c1e13d4235851500763572c3ac7330e62085c22d862f0c0d396e38c8e5ab0e718d431b8dbeb0e31c8c38b8e06b0df1c6471e586d978e3882700cbcf1c0161ae7148e15091a34a2306c60f0c1a386ab06c40d2c1961a603682830151373e2ef852e93ef18ac96046d586d21b524f4c6831b9d279e4f489f70d12279a4f4c6870d0a27a2c33c6430c9e0a52853cea904ee09c4853583b883a168cc1d4ded8aa6167c6f658658d524e02c31c41b0b7a4e3aac9c0ef2b25618620386851b9d1e7e2de85a30f3d617e0f8822cad8b0e3cb62585b8b8e10bc0f846138062184c2354cc5865e3312c2cd85930b63c72c2ed1cd238212248d9585ba452125c9295859b0b23c9c2469234b0b312242488f10b0af01a405353d58c824f52c2ac6390ed5614e2d884d2b0a31a9c541584f9dca1224773584d8b7a174c9be93c0b09708841ce911e99e316442c1851c987330e43448cf0b0931714aba58478b621472c22c06d04bd5b4600b96d0b08703541655329807a1864994846c97871a1c5e158418ac21752b38c42f2ce160fe0ae8421222558363ae874ca58316ac2b392c0a917583434b873329150f561ea8440b07b0eec66d583b880237b46d9883910864af43ea96bd0e2a10f2aadc2fb0762556ac1cc40b058160de20086852b565bb2c1ac6a7088660ce362983190b220f2c17c43d305b4e2c2ea582b8b96139ac14c3830875609e1d08990b04b17549c59748b0474df42ea58218d221bcc3a8573987fa5ce2c0fc5cb303b1d9c229581b8cbe43629f9c29f27e65472c0cc42903d16006c00849909264692c0bc2370472002c2f5945a86b701741ad53518ffe4d42b9bc3b72e6d1fa621387e8861b0fcc000868107c20b3201cc039061936de2148db69aef5c946bb55e38846578a6e7c5a31b9d60562118c46b02722c40fd889cb02304c42a147e78c3e1f9ac07d80f15214dfe2dd937f0ba1603e0fd89fab01b0cdca198334af633eb4bd89160b017101c39d57c3af862322c04c0150016037ac03c5531545535e0a094d686f70dec458580591ba1b944755803802a002c06c53498caa181a33fd3490a850abe157867eb00346a424691b6aaef55dc23a57e9afce3c1cbf48f1eafff3bac772848b1dcd5ff62c885830a415fee2088750aff30f941ed8336afef16ec20e938eafeb17549c58440afe704b40a857eb842e5faabf8c41d270123be2e588ee828b13bc0a257ef9d5a431c13890b2abcf076caf357ed88c2180c2fc870f0a995f9ebf3922b091a492abf5c21b05915fa62458f12afcf124c24c921eafcb16842cf8c68afc71004b5f57e18d020002a6bc4f329ad5f7e2ae88ceafbb157458e57db8aba2b7abe8d7d113195f660ba9710afaf188423c57d587721d8abe9c5a10b3e2caaabbc0512aed23be9c288ef0b964e144c548ef91de25d2052c40f01495f460ff8a90af9f1044aff87509b6716ec6d957cda24a45841348ee8af972a0439657c9a232249abdfc2172f7d034e0698026828b0bf40a254d785fa535abe3c41b087d143e2d185a1166114262878508acab103cb2a57c59566080454857c3840222b2be0c5a30b3e2cfabdfc21905215ef65888201153d32e62078cb889a31344bde8a9b09a3081c26857bd83f62812bddc62708e559961f283db06795856020966501554e96020833c97072e0c1d2838f169545c6003859aa2330ffc2008ad6a22f01bc02180a8a22716f49d281e486530ca4b0a4ecb839e0cb40ea4ec5944e0e3c5144ec19d96444c762826b04ee3b02889cecb04f209bc7604ec59d8a09c48894ecb9d96445c13382731d81445e8b882691df93b2e89c911904da3b2a68dcd1b222e09ac13b8ed8a22f3b2413891169a37452478f826923051d3e2e58d1b0e9e2652bdcc62b0df155de207804b009e55dabdbd7b722b6458c13c8ed0af6f5edc775826f1dc55ede138826d23315ed662489950402262ab40c3bd2d015ece4f08440af630b5c8e357af8bee17ac37c5701842e0874b8057ad8ac2154c50f560584525812b80c6050be6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc3af4005875600242f4828130d634a471494c7299a4d7ca81849105660c1c25684f52de653fc2898d431ad600b46d18115033a032c00287950f191af6c378d210916347222ad38511de26721d5c0090756124c2458c82875717a40048d21093224a470640098bd20a041fa83e3008600241d5972f046e533411e86290d7a38a4c4384552b1a02b222ac06d00d6360c6df80691a9616341f583f1012e072c22a8dfa8d7b0a041d594cd00865cbc6ea848b1bc10eae2f4828107ea0f8c1d580ad0242376435e848b1baa6224a6346bd8bd20024034806d00d60a0400d86bd0cde362235ec58d0e661cc42c982170d7a1f6c6e146bd9a921ccc39882170fc6078c35e82d71bc237ac31196368fc7163439987310b26085c6d187db8c46575c30346bd87d60fd417683eb0b1a07d454a43ab8bd20eac6ec445583ea0e04137834306ea26d45a580e917c10eae0048097030e0c1c1f580690b1a01ac0fa806d05021cbc1f88455091e122c35e838106ea1f8c1d583e307e236143ed8d808fc70f8c1f88dc11b7a1f6e0e387da87570d0c1379467136a2f945a587bf0e3210a43f193c10756223420081fd2bf51af61f183f10d7a072c0e38df90fb750bc19c46bd8bd216142c998871ada540c228963e88ab3784092c2810cdd002602185e905020fd41f1800908b617c42fc823b047a59141668125310e19ac71a8e2909123852092c0ab0bf20f8c1f886bd178e4db4728988f08b63752004c281008602a41fa8597001259143ed40098502010c0558187015217a41fa83e307d60fc42c98217004e04945329645023e34041839615026a06fc0b38a852e320b34b208bcf1bba322c6df8d3f1a9638346b2821500c2115427d8008991712246ea45e98bd2322c684c281008601bc055911708ba0fd42cb821729a2047c05f802729ae340614083f507c608dc11e8629059929961be947f026917a62f4844b1a023854225828114ca531a680c5e9093624a47088d010a663872680c7190e2237e46578e1a991717a4641cd1d12530a04403cc83298d17a622e87330e62085c2f48607090a18f424c85e9092a346410b845d05020fd42cb83f10b26010c88b823b1bba0df4a3f8135004e55bc3edc11f017d1af6a3f81cb067117a631e8495093218b431485eb0c1e115419f94dd00aa01e403d806f1a2234546928d2b1a5e342431b8c8b1a5a19cc16b85e90a6634c22f4c2150d9a0d442f4869f8f86092231ecde10897085c311974486b724a4293428185020d6c6ec405980b2065ca834281842e112c233862d04fa0a046f08dd10e3e37ba31cc7330d7e1acc6f544678e661cc422e934886b7625c23e844b04fa0a043ed83e307e20d6c233849130d6540c71a85110a260ce46a9461387c60fac2f284492801119e225828106b61ccc39884670c6218f431c8e4d1c8e1c3c12586bc88cf112c140827d06b637fc02e826508ce18b43178e4b1c2a1c5439080311c9a38d429b8daf100e3622233c44b050209f41ad8dff00ba11f413287310b1a164c6aa8e150062119c72587151c9a36bc406878701224c1429b81971b11119e018844b050209f46ff82650e661cc43978d010df208a419984f51ad6068c0488783265e184c2338e43095a1a7a6aac44b050209f46ff87310e5e61d4329988b1c990d6e225835b30ea194c6aa871f0e461c6471e98811cc13556225835b30ea194c13e98791c0d0d6e225827d31265074225827d1baa0d6c6c68e6486b7017413287310e5e18b4a14833306b6541c3c1932f0df213d4712435b86b6068c0cb8d671aaa14dc38c8d6ea8531cc43978d00a83b112c13e871f31254ed6398959c9c83122c9024e258c1e1264a2b4d9f8e3a38926a9d40f190701441fa83e3190532be398872f1aa5112e657844b17731cc43978bb91aa637ba5dcc72f0e3a37745dc8df69aa70cbc6804caf88960a2c6f04c8b8e660fd41f5864d0ffe354a641d4ff26ca0b32532c62f14ca219c6a14a6587ea0f8c0608d7b05992966398870f06825072225c44b0fb60a62225d8973126367c3ed83e30b1a0fac1f88593042e188cba296170c8a0ddc72085431b1a112c6418a590e620f8c39783f10ad206f4b3a4a59a76a29641c78a649907320c65783891915390610b86232e8a50a4a818dd90922363402883f507c60fc4720947b0a224d94a7e8339059a503a9c8c5c327215076a0e93d4b12f1f6c68c57458e661cc422e97449a6f068ca83402d805600b469b58818c5e1cc43979880b12b191c14c58798e5e1c44c3c8e050a225ebac49cd8d1c1162463978bb930f131963538c64b1171c5438d8e4b1c6a620628886f8b0ef1ccc9eb55078932541ac39c05b08ba1ccc398821730ea181c3169873311614cc398858d0b261c3c2a35873b0e636247268e151c96065c01880910a661e0c71a932f28a561cec398e4d1c2a125c2998e34b0e7126c24c8e1d0a663842c37c49309323832b79ce35092634926cfc3f107d60dd43ed858d0b260a646b18d9f0c8e1532a14cd8d1c623806710848d1a69367e10b83f107d60dd43ed82990c46358c39987310c0e16342c9845d0a9936361f183eb0e5e11243b04d638e625bca3edc26504fe0a243ed98771b3e61bcaae8d630b1a164c2a24d6d9bfa123c6fd4d6380860f8c1f885331ac618bca81942f0a260ce411f85331ac6) (q (ReplayFast.packedGroup 6 0x149465783371987233c22e8e3108b6388400d801309163804a678e50995f0094009814e82ab00146da802500260c1c18a81551ae5325e22f84611cc639942cd4c8ba6fa173a641c8cb03f22272603c28d0479259e4b3896b0bfe17c422f846112da1a5c3418de31ca6166a4b4c5af0e5e117c230896897eb1a9c46c4bf38b8a150a4b4c1db12d12fc62148c8697cb128c353842901d227925f0c5c50a892f4e3ed88ce978f10bca894bb9a372448c15c8f5094cb102c6614a59885a4ef2414d839268d1f6e41487db091e29942fc85f108b6199c8d447db94ca2964414845d08b6383470587db2fbe2382532c829091212542fc85f108ba199c8db4a5988ba116cc2e49b5a36e12548d249698b8e166a426c4352be120a62f8884d0bf2116c33388289153604c470484d88ba46d2425d1b51053470c24591a6901b469c24691b490135f9c248849b092e4882403c489091e3c22402c501062a25223fec4951e291e5687290ef091a3ad236ec7350ebd18f621a92c28c73233c22e845b0c721ff43ca863d0db91ff622e8d9b09161e3c6d147958fb61e523f1c5db0bc2166a3edc45f08c217742f1859a8f2b18e422e90f5091218f487f478f8bf217c4333478d87625f623c3d2af0fd11cc621a81f08c7318e422d85dd0bc6365c6ca8cc88daf1024227463d8bca369c31e46658b7225a231ec5e50bb2177c6d48cc88c73116c87646338a0211b2234c1fb14210d8e1b184688c6319d433c82f28c2717aca8b460f82722aea306c06d28f9043e087808a8c1713ac41495748b2f171c2f345859f5a3ba408990c48aef6004bff446b8dee556a233c4070d0a168c39e444b8cc619745aa43f787ee402427c901487ef13f427d90ea8757147cacf852086b75f1455e4281815e1124206875e8493431c13a90be824b19d49f5869680cb0194603865d17e5019632f866319cd01762d7960c800b0a04403800480b3045c2f3400587ee18f402e8059000a3834c3b8e18800b0164032805d049200146908dfb024a6212002c733000909263998249000b00149eb8d2c800b0014140858d07d6445c9e3811f1b563692124ccaf00ba34847168d9f024b0014140858d07d60df4c2f8d9a80cb0fdc02c8065195e61dc72a8e5f005a1c7471c406580b20194c3b8659000a0a041f583f11c0609e4092853506b60dd46c58dc717be0d1cc3941258ca2396a032c45d00b21ccc398821700ca18c4303862d049237f438f8a6480cb196403f970300ca182c0028125265e212c33286390ca24de2092c45d0e661cc410b8deb1bba1934a2986070c5a37ba02cc0650c16196400286bf0c660eac1fb8bb91baa34646e897030062112c332932f109a1e1402c8d7d0a6a377438e87fb0f1e37bc14082170c5a5434092444b8c661afc305800510961994a918279287236ea1fbc05d1bb10eae02e8d091bb104962338d5880cb01746ec844b1bc21174399859707ee16342c282171bca18a436b8df30f2a37dc38b87e280bb01742a783ab00ca0492124c71d04910496235805d0a9e049400282810b0a164c70a85770a3a392c27c8bf08aef01742a783aa88d704942358e1500ba153c00285850e5e164c1d5851d1c96570439084f90e26325c6ff8e4d065a2962235c46b00ba153c23e87310b1a164c38e8717075634bc7308271260a3722235c05d0a9e0eac02e812500ca392c23587211bfd11ae2a7847d0b1a164c2a2804305025352032c0651bdd09263918e0480cb1c7402ec24900ba1f6c032871f1bf901963ed805d04920194124861280cb1c7c704405d8fb60174307860b0c1a3844c368e1680bb2994124800505021cc42c683eb0e5e15dc316950d00ca00b437c84f51c4238246b9803b08d620143c3805d1a6a0df431ad85f1b51017602e8d3680cb0a04a86862d0c6a09243c680050e621cbc4048e071bf2357c01d86f909ea11ac3fe93ad0a6e35fc032848090130014140858d07d609e413788091a2a0df46c748098502543431680050e661cc43978217101234c468685370ca61be468886070ad206344544809800a0a042c683eb06fa1a7ec2f8d9284932f1c65782490aef00b47324249978e1e34124802d1cd103163988653018909265e38125000a1ccc398802d0aee296431a88090e1e14dc1a0836b136a019c12493d50d6a2034169869e936b36f46ac8d79240a0194a254809978e00b43298dcd178e32bc0028125005a15dc52c880927a909265e38caf005a2f4c1244809936a20225e9c9b50f7509260338bc70c6a00b40028bd3049126d699789b497a717a472f4a599c2a35ac90287fd275a2f4c3298a5897a71cc4387836b14b34f546e14577824a00141408929065a072492e85eb0c520f141b5857714b237822bbc5770159296669a8dcd04e229625e3c78d08fa001414087310b1a164c7088e3d195e38ec5e38d67125217ac9f3870e978f11f439885930b1a4c146e092050ffa4eb49ea46ed97ea2fc43768bd294cb38ec1d5c62d07551e363ed878d14ca1f8e388802d0fc529963ca87da86fb010c1be478d824a3944382878d195e59ca4dace651c4239046b94929809a53ea3f1ccaf1c751f6e0928e35005a39423cac705312259ca3c6ce510e2239921d5c2810e621cbca8683aa8bd31ac43548cdc8aef0fd41f1958c875715dc37c4005824a0012016c5e50013) (ReplayFast.packedGroup 6 0x251a45ac7e925664e52458c7db1265117622e801b02ea15242b4863909ea10741bd88e100261f6c4a48ded106e210c9a787d52dda24723edc37b11c213d400988a88c7313d420e837b11c2180c009801b11fa1f6c2b489030b3e37b46d988370e0a18e4957817512021fa447986bd11ea22a61fe98248d7b0ec4a70463d874a110231cc6030e1223e2301cd210035004e009837b97a6006c2b684f52c1e239c46c86a72e46221495e88dd0e5e16bc2f285d91cba3322009c01b002634841bd45f981f657d22f8c2fb251913d600988ca88b716cc3b443f187fa0e6421e41c7886a31120aacc8b2a3900962e4863c8037233c00d88e117a617e42f8866708ba116c0128d5f2c3a177c2ec8cc8804b006c470801309ea17c400d88e1038e180c01286f90b8a05520e3c0130ec105565e985df02a9009600d88e100261d8401285c71905009601285ab0be2180c0aa8cc90df6367c1f883e3000a330c19a401b8b96233c00d80130ece071a27ac9691905009600981db190618e200dc0131a6e232a009c0130d7a23842dd84f48027009445a80130d7a583c9fb889301f6006c45444f591ce22f427a9741106d13d635e88e1116213d46ca48b1802622d435e974b1ad61d7a012c4f50d7a23840128d2d0ba620dc95788e7002622c4a8e8db7117913d645a80130d7a23842d185a111a613d447540258d7a238445a85bb002625b439784f51a4a174c41b92af12d6243401288bc921b22d400986bd11c216ec4b684f51a4a174c41b92af12d6583c2fc85f10cd2369449d8937121a1a9c32f910292d754744b5496d8d7a004c3af974a92d71fa44b84943885625aa460c3ad26d522e62dd951c804b10b4009840b08920a9401286032ef236441fc4829884e619200dc0130816583c2fc801b085a0a949558d8f2cb5006e00985f9003620a244ecfb92efa4792449c42d2629157e7db84e5a2d20b5c8f1445f8aa657f2010cc8b2afd004e35e88e10026157c44e889312861af447080130abe239c44e88b90042117c22d84e511b216d42698681306922e62af80130d7a238445c889d9aaa227245cc6bd11c2157c01085bb117223ac2d184070ba620e495e8d652b8e1cec34088d31ada60122afc0130d7a23842af9813085e23042e48d849183236447386a71b46222442c86c70cba233a2afc6bd11c2004c44e896d11ce233c2af88b90b7661842ea88eb107a20ec20688590eee1974460868117ea1b02460c5b32c761d4446086df07421cb24b6c6bd0026350c467496b875a53d24b3d6c904d209dc8c749438d7a23842d1810d0026117c22d8021113a349447588e7264615843408bf51acd248e9cc8d9b04ce3b6a489d37d2ba1004e00988b58d7a60ac4704665884e4fca2ffc6852a71004e2ff801312ce4c4a2ffc013077e028c2fc85f10036103495582c1268e199c14c40138026239c467865d19c22362009c013081a0b0446340138bfe17c434c801304761af447088b50fb6248c489896d0cca25acc308685225208b4110842f108a250a45ac6bd11c2153c45a892312da19944b585a327da119a45ac5f10bf219ac2ff869911ce22d43308d6f239d36a60e581bf0a913696217960f0bf203ec179947505e20f7ca8784489b4723643f488bc9acb4af4475873d080e22e24b3c75f0d7b2f4c2f286bc91070fd46b246bd97a6177c35e94bd0d021cbc5e985d90002332235ecda317a617e400d80130bb205543dc8883014e233c22e845b0d79220e2fc8bd30bb205542f886030f721bec6d1845d0036004c22d84df1a02259c05586bd8d7a220c6644da397a617c4301856d0df217640aa4d9f97a617c4301988c992f10cc0f8415582aa325a46ec8eb099a23726cdd15b04d64662130c40b04c1365e07d95be9b2b174c2e7822d0a9e1f6a6c7c3b5294133762048cdc9b1708fc14d4d739e2235cc78e4d898816278a31ec0fb0c79361607d92c29b075e4c67c4d8187be0da41764d7f88365bb26becd7d1afe4a2c38a920e9aff1c4438f921c9afb486c94b8719251135e688791070e2244326b9c48b1e5d35be45c868511d535b622f845b30a535ae27a84e09107220c7274c83990622c26a7c8831a9d359ec1985d49acb0014164426194b20984a504d5f88ba116c6d18d970916366a6a7cd4f2c511af635e986a9ab300141fa83e30591355610288929aa71004ad74d4b8b461004c3141c788b6071c8764d498b3e23726a1c56f0fb534fe9c5843c9a6f081c44e4d358b9e34c672c88389a5f20dc2ea4d2d8b7216f44804d298efe15849f645258b621492692c5a111a521ae435872c9a4311742e4816f2bf25fb268ec6a9219534561fb900c9a230884bca4d0d885e5c1a684c9e1124d34061dc80ae99cf56243964cdd875a52e2657d0d51d5e124c86c4805891a3ada3c7c6e508c118d61f2828089eb117c22d869501aa4c8a230c4011f210dd62d9851e83930bec1d6842b06e9071e22e90f50f1e122c88341bd884e4dfa0aac1551992369c22d8e1f08ba38bc0ed85f90be208b424586671c9d05561f883e3000a2f4c0aa81c9037a00146da845b1c4211846b98525100906f622e8e3107d6116c0e381bd1c0218d20e4c33d03920cda0aac15509ea0094009845b1c4214040a88d7282ab00141f183f1004a004c65781551292054419e4caf88b600141f183f108c2))) (q (ReplayFast.packedGroup 6 0x1114bcb42df8dbe241c45583db05be0c3c3a842df920e1814455842b0bf61c3c34086df07b60b7c3a6830f8b6622fc37588da85bf10bc215842d0dbe017448284150c0217ec22293e50b760b7c4ac893f11ee24d4a8e840303b20a7c187888485bf1c24abf88890f2224e410c8931129a0a7c27282de92731c241c491a0920b24144ab893912e6252a49ec29f122f100caf149079156245c217842b085a241c37388be920f253c483895b127a25ce20181d90b860a7caf148ab805a22aa487c219042e37846d6826b1b7122ae455821b043a10341fc858700021a043a885fb0f7222ac10d821d081a0fe46c28219042e243ca139374921f00640908006915717cc3028d8f115622dc6dd84090df6004410b801f121e23a43428972921f243c09080d89b7722ac10d8019043a0fe400381211b0936de1cf911e9b6b085c10c8daf924609946d5c5fb0be619a2487cf59057244b2455cdab1b5e02bc20488ab121e17cc30286fb23d1243e10c82172806243a455c5f30022008c30287bd27b61bec8f488ab205e43440ce8ef49b5f113c6d5c21b043a36ac1fc82170432509c4598dab089236440ed80110032008c3de83b327b60614685889a9b57111cbdf88b32f7e19aa6d2c0fb05d9368e10b912c9b3f085c8984d9b8aba49ba3dec219042e1ef26cacd25116d363e00092e5081217cc30286fb0c021a648ed88bf1b1b1b9c4744d858022006400f80d9000d35de10d821d08165facbf083f892e7253437389729adf1a5420997ea9adb10bc20692e49ad7067c7404833906606840d581ad1d1520ce4198efb033e3a32419c833033a40d26b3cd671ad606440ce8ffe9ad7359c74681891d3d359e0d081ab032a3a02167c6010be6086c10b808d0d2e0b3a6b2c7e90f2b4a749d946fd8dfa1e524b0c5c70032007ca2281f1086a041247dc96311f604244b04d63840623226afc10d1a5a22b26aad0a71d5242e413490ae8cd717ec2f98219042e19ac491496f8fd225ba6a4c0a32f7d350e2fd801926a9278620e92eb13c20fc269bc8b701862342696c8c903fa2242603cc070881245e48d86e7125d22ae45286e71155243e48786e7122d34968648d21857242a2683c8ad01d22352664c2f92edd330e050822b0521279e37b94d8938b092c9b549c3938647fc389921093871c5438d9272937f279c4df89c30d062712656c2f3006e0bb2650c8071e09327e00a800b01b5326e2178c6a990758cc0f24c0d802a002c6064c6582964b0262fc2fb07620ce2622d0df21ae1c5c86c4c1f886a4f3260ec43501f607b260ad2b9272930362e382d101ee07ba603d38b0ba12fd620095ab087d180e152860297a70a9499e860385da4b8430182c687ab03a40fe83d48027171c9e6801303e106ce0d981e497a3028c0eb4b5988221d323bdc41d1b650b0e017826900b61dec12342bf857e0b0c1fc4347868e0d0c8b44a2ba10e0d1483d41598166011c009410f8dee5c24b1d40578c964cc433a81588057015c015810e944b1004be349d78b3e17424b8c5c510a125b60b3817101a525ae315875092d319dc05b84aa8027004c9624949802659c24a3c0132ca9250600997ce85a3004c16840ff802603fa49dc013296924de009966a9267004c6bb4037802600da48ec0132c0d2436009933e9207004caff4901802655ba47ec01327b923e600993ce91eb004c9c9415980260562303c0130c0d009e009802691e7115cc2a48eba6aa17d425548e1823e5a0a46cc043180d1bf637e8eb309123ac237ec4970922438a34fc9d7161d18de02284748b1b1a847e0851e818b03142c68c150d0630722c6c6890d0a327a062cca1183e1a1c656402d9bee00b46c640918c920a1cb6e408f83721bf2016c02d11b2378201cc01b15a500b646c8df7007236e4062802d1be61c5c6ee4039800a0904047829511ce023c68c802f00b609ac31b8d0711c20e042c683eb1b2600b46ee849b0356617c0488a2b0e2e056c0dd80391ab9023e473826b0e5e023c3af869f0cba179415b8ddd091e125438b8dd91baa37cc0378045297e4ed41db80a68d3f50042f28ddd091e1c5c6ec955d1be5023e34f858d07d61cbc6c98dab00d2047c05380ad008201144eb8d5d1baa023c5878997140e37bc1dc820503421a8459185671bb91a7e2c683eb037e1a7a473c0051b59238600286111b59237660689bb01d22d62441c00507ea0f8c16382e9110523666fb858d07d62364323802d29ee508433792c3051e37746ea8d931a32125c11648d99bee00b46fb88d90b1a164c2a145e98bd2319462f48d98b1a164c6b1836d005a1512469c1212df1233e020806b0372029a465d5c12a4e326a463c4eb0ace147245ec013059a0b24059934091630fb41ef833486f70dec56940d38026033c06947db8fb6419c757818b200d1f6e6b48e8b03123a6a31cc63914520e6c512463987420e9c5e8460f8c1e2aba301c0130c5200da014c0130052001a27ad7bd16591176569868716810dee54982011591006e54981fb13f9004e1bd88e12fbe1f6c3828639002613d41bd88e108ba22c46a4841d2226056c00d87090c061af4463460380260dec47088b11a92180c69685d1106e4abc6d148b1803615a45e947db89ea0dec47086031a5a004cc1195b888bb1c1422e87090fb6250222ec6390026117445888b50fb6) (q (ReplayFast.packedGroup 6 0x7e444d41198bf617cc10c821702321aec13286690abe111449144e58bf617cc27246bb823217ec2f9855f088a1394459455f8e5e08266bb81008233103422784e9085618142fd870f0c021ad448588651185036606c889081b71aec96840d981b2036c397821b043a082447f811903b610d41fc83fb1192238c95088d48233244447d88ad0b7a04642af89191a0e26a22afc0c10436085c2af8d36923324441ff8d6f116d046606c80db04122444456841b02322352488c0d9119123fe06d80d9041218042fd86b512161d9c88548fb81b6237a104c8df04122322478c42d1aed233620895e685ef15acb5440d981b20bda2afc413058d0bde10d8217081a0b1c08040dbaec2006400f810d01b6040c10c821b0abe0bdc2168d5f115a238c46a8d072569157e06d855f119a52f434088e311e22fc446a48f191e223fc2138c86919b357c47d455faec2006400f810d020610e46af868a81b7036c0ed872f1ad9036e2e380db1ac6226c4ae81eb9222233206dc0db0bca434206dc0d9021a25842d785c70bce036c30085f30436006410b801f2ec60414b2781f308661d44163869b1222045a06dd76103b61cbc2fd82190436181410e874307f210d421981eb0e1e230c45d87090abd03660868011003e03646b780da9223230c47188d50cba3382485c8bb0d52238a345c8e3117622b434588d4920f06fc0e58546920b1a0446488e32b862352476d5a519f123a6bf594ad121d236eac387ee914310ccb6147a383025e023c7d7e12fd51be61d789c488c3171c0f8434788720d1c23087611861118620e88e908c2226c1d3840111b61e8c5ec81f90e1222b4afc88c2868f23a4230889b087258bc1a388de88c3241446186f90e12118237cc9050bf6181438744618f1e2414461838f11d2105c10b88a10df215a40a5833b0dbe23b42d1846091db17ec00c88df26aa25c237cc8e90be6181446d86f911d922862f986050df622fc6c692188f1f2414461838f11d2105c20084390f1e056c0e181bb02de22b445088df120e15c42d38c8311b62424696490791d2100448288c3082e0e3c3c7815b02de22b445088df0376070c21c89071a5a242446d95b3099924262f980110b5613acc41851e920f0e3c474841708025b143d187f125824af4b3b48a188725f0c2de8c828f1f23a4482878f11be168c48488c3120e1b9446d814b0ad217ec4508487039d241e2d1838f082e11823c7c8e9120e171448288c3071e23a420b85fb0be61814484878f0df21c3ca1b478f98ca1e3c46d4909920a230c1c788e9082e22fc6c68460920b23a40ba95f9115a106c48288bf0736363447b88df08c2241e2b585c50b4e236c6a19574920b086410e821707625c441ed833502965c0247bc5a3040210041cd8d090efd23b63729218915734947a588a79a423d12452c5a32d79228e98f972919f122862fd86050e1e152244fc89b117637a444cc7ef255e1fa446a48978aa6275a44ad2bd259d223e2de85610f7b168c2e847a391b61e4c474475b8432086c21a8da48cd716ec3ac4555853e1aa41a543858aaa275a1a3c56130750b7e20e92df2e91040630288ab085617ec38782df020210b4217801900460d1c1dc83bb030a0e14384821922d2421c12188f102ba228a1c2c8ed113e1c240ae9086868f1814455842b0bf61c3c16f8101085e0f6c10c821d042e0cd41c288b32f7e19ac3ad8347145641fa1a3c351068e456a3add1a1068e421a335c019004606e40c243858e120e4c8d042df915610ac4614101915610ac2f98605042e0b7c08087350cd61bec1c2891f127e2444110912c8cd722ac080873505be17ec2f986050df647a422284e58cce5d421c2c1010e6a0b7c455842b0bf617cc302870f0df61c248f34101915610bc45688ab09ca19ac1c28023115610ac00c842f030a10b400f8101082a17ec302870f0eb6226445380e703ee3e123adc2190eb6039c7cf8fb706a23e0a3adc1d9112e225444787092f3d19ae455842b11861814455842b0bf61c3c0ec85c3070a19ac2168019003e10bc080841504321e8c44b88950e120be4b6788850eb61a8c2af47a38c0a22ac21585fb0e1e0e14335842d0032007c217810101ce1c247db466b915610b448c8931085610b449a85fb0be6086430282170e1e1c24897822112160efcbcb438591560e14272c42d11750e16455842b070a2414272866b116a254a335c0230856006421781850c0a17ec38784150cd62294384815d20e919ae0ec82f92d9e1e8c45044e58f7a24141c285c303b222ac21584e5127e19ac48447bd81461ef2272c605115610ac2fd870f26490e1648281d9115610ac20a838509ca23dc30285f3120d13962f98605120e253a1c2c8bf0b860764455842b082a13943359313070a242610b891f2f422442335c8ab085610542228d49070a19ac488438585f25b3c1c2890891ef24bca46895a89cb0764272948d11ed24162e188ab085610544428905127e1c243ad86b112892416455842b120a22ac215891b110a170c45584152a81246e2f9860512b6241e02e875d18621bfa482c8850b860764482957f11852416496893d12ad23de49681fb114113964ab81fb114d0c3e17c866485bf1b7c455842d085610541ed85fb0be6086410b890700ba0b7c48d891f123224b42dd86eb070a24ac48485b30e9a) (ReplayFast.packedGroup 6 0xb0a45dc0ff03e922de2b097f491675a6477a489f913e48fc2469258913f1264249922891371a3408048998d8e220467c4891871e0e541c48a5290cb434c86c848b21a9217e2d787509093019c244885f288e34f23adc4c52f751d1e37286eb19111aee1ff843a8d6f168c83e957e8d3310c41d9949c8d1710ac7b995c904960fb4382975d05dd19a635893808c0f0aac05f46058fee20942dd85a30ba51806b9186a72b4917ee97e88748be72bc45038139164109fe08d970484af09fc4a640118022095a2afc01112890566008815889cb0044606434f802225b202bc01100ad004e0088012868f004445e40d38022034a18ac01112910b460088940859f004416840ff802203fa15fc0112c350876008891c8437004448642198022240a10bc01112010826008884883d7004447a41018022181a013c011004d03660fd983e803f0afc11d401980c65142008c6b7003e243c00c801104ca04041e481eb04360824af3821704320362104c0190022007c1328101079218042f9840f08220d1c34c892112c62594342801f0432085c8e7912904d6459206cc55f2755004600880198432007c10b8dae8023007c1328dab003e085c10c9111037e07140e580d907620c54008912504d64582008c0d90762085c00f82192222072c0e280190022099405482cf037e0c542fd860504121c3c10e4209803e17ec302821704d641dc1a8870f04110c5600c8011003e099410b8219222202a42fd860522c6470c84182cf06a2572a167c9510aba155c4ab890912a9087600f8219042e44448b4916303961c5c8b04209842e44ba06cc0d90203007c13285fb0202102c474820881b303644644209859e111410440d9842e086406c801f04ca36ac88840d9868e007c13281c5039636ac06c801f043a10e416782650be618143b389090dfe22dc10b9125224e1c746d142cf803e09942fd85f30cd104662d1855d0b7234d2046c4272591008e2e1928e803f023400f81011b260824478890b059d007e0468023062a007c464886511be0874272889b074e10f43f792af0232139444d83a7087a1fbc95785bb0eb2227c3519724823355fc44f84311185007e4648011003e0d1c10e86bb0232137c06f4119868e0064003821d0e5e085c08c92e521a23d143a38d94862b22cc4648891068d023618a808d043a0404464408d862a0d3c46481010816085c10d82c9190e132c046434f862a2324080840b0d150c5621c88650d7610e401188b30432085c18a8bd30d6e0a5218ac21d09ca1aecafc88c3071e1d6c45d88990875008e01181011a0d008e459841d1192087420a85fb0be6086400880230c0a0824953840b08920ecc9ed86fb0e1e35746f788e71b7237cc18a834f127d341e20e88c8990f086c10b946d0201319688d8c65231609a47944c6584ee09ac76e47878f0e1fba628c4110dfd305660a9368917f1a1462447d18d5603bc3e88918916f22cc45f8221116d31262d192be97e303bc063c29f2ba902c605880c697a722cc051855e92cf259cb64911d04e2455a515c1370a41279e2d193ed25d5271627585670a8d26a621a878a92e7531c02685228cff149c33f49718b6a1d424b7c41d2b8925a614c80430525258602493e092b750e414c49598e8231424a9c5fd0d35253e147866e8c5f18bc49444c388ee11e426184b70a0e166a2a5c32f29c500c601884970a95253602194e89297101cbd9873c928b0774480830c927b27ec54881f91565095e21882a505da095c3978413127a24040ee9734927b104c3978431054a0c348c68bd29273175449bd38b2dd90afe00282be926b15a44f3410f8b66043a319c03b0c65201e24888069263159c4b848c188562302463c5ab118d11ae208846a8c1b0a0c306492f8b6a6082496c5c3303123561f388d4925701d49a844c1898225a246cc62311b11fae15c87ea8e530e24394491f883e55ca48dd7bb2aed246610096e492230804ac7473988061ce2427c38f109d0c7e002831e920b109cab547e78c3a1f9a194c005065123fe624979091c71084b3048d587ea24da468c5a31581209e277851e8fa310642b8857309b61f4441383cf2bf522b669f85d08f1f104c34a92f6843b104c3c7821b043a04643c54865868e23223c5c72f2eed1aee06c83468d6f17ec2f986668d6b1ac488542cfaec2442c10b811907b6086c35a8101058e1a2cbf584cb059d1ad608c87608d1718042f9821b042e0b1c3c597ea818f00d406393a689cb0ffc45b41198232232434586bb023203642fd85f30432085c272875b10ca157a272c6bb116613941c083db02321ad448297ea8d6b1adc08c80d90ece137c30088bb0be61a6c45b88d107fe4ecc3f792af0d6a1a1c4b746b58c0217ec35a890b23b11a2e34586010bf603643ad86b51216432a345c6010bf60864359868b05e2038c47188d5256a22b2345c019003e042c30085fb0d661a2a47dc11b058d1ade86888fb0232036435b875b0abd1ade30085fb0d6e238c45d88d50d564792432c865116523ee35d88b3112303642fd85f30432085c432c0a30cce0a52334c6690432367c8b5826b23ad1aee1328db51b561aec10c82172222072c0df88910bf60064302870f10c922460e581bf0bf600641b38865a6aa152235dcdb504ca04642fd85f30432085c33483c7275610cc2afc8c9115a)))) (q (q (ReplayFast.packedGroup 6 0x189419e44838c82120a8f3d57f14b92586152840b12c11d163a2868f2a7d476e0389344a31b0004b1391698d02591a8b2c0eb16a1456e19482c69d1b1a9c524436186c23a321bac4eb06e944b630e972aa23b10bca3195f9078a112288dc5ef261d443eb46984683eb56fcb6581f4a1ff00740a750eb89e21c3a458c22911623e3a86fc4eb210e41fc05350b98ca251ba857c2a7017d429e9f494330ea1324e3a08c92a10f0114020851ea0ff01ac03795749ca7168c7295067a872419a83dc2cd1d521a5a83ad4392aba0582833d895202b0a64b0b8290a0130a64a8f8290868f102c2e48bc72e1e07c40bc971511fa0d1a74dc58d0a412586990896105911b661fc8e9b0db2151a71dce3b23913ffe11593609f6f065c7414f9f854a102cab293209f23507c7418eaf034e3ad2158c5eb05613e162ca8e9a9f075a342a14f4ba1de43dc24590e49e2b07749ac4f09aa9a0b2a782d33727f6152276dc0eb174923e607380eb14390c16216840b27ee2964182930326024f1447c4305885a0a94b8c93f7002e0c12754c2cd0c520b1a74dc5930db60fe2746d6890201390e72191069d03154c58a4e4194d2042450c49358b6624d25b6cb6d1c822e425b6c0e901d62db2734d42d01c1246e239862b1235399605d859a886f13ac2a1807928690dc61b884369cc7191c2a44e618e122b6a72fc553167d396eafc8b0485a316d41684e598aa62cca72ac55d0aa62c82729c55d164d39461cd88ad883a22b22a6c33f0a99393695c9738973315745cc4e4b8b462c6a723c59f1629390e24590f49c83039c62b4e3daa060b2a71dd0290a02469a6fec4130b0213c43a68dfd2661242e0b785c91216508a4d4c2a5135138e61e1818321c138d6afc8afe9c6301149f448059c6238d424588049c6b43c424c8eb29c63438c87384931d6138b60ee96f49c53011402781ce995f32bc022886481e303c44cd4e2588365ce2710d35f0c423b0270fd7a912fd38761d397a699a70f0c0c190d699270b34165804d11f9320607380e918d9294631682948cf719ec448c0bb0955060e0c188911901060e4488a5082f7060c0bd802698e731cc0748b7894a30e9c1cd8a509903295c1d08c80991f334c64986e5191d386eb3482c697bb0e545ee4e198d4e558a70bc41d106e4ce44214e158b02537a708c2fb06fd383620e83f098ef154c63b4e0b883a109cc0a4e0991fa02fa45dc4351175381ea6694e30a3935ce29d88eb0b35227e44f8d7299df1aa46774e05a8721ffc98a4e03803a13cca9f4e0182ea1af217ac3bd0452026c17a4dff90861f54b9c4dc982e637226fec6930dfd37ee0b9854500de073a180c3010f1537e625585fd0bea1c3a6fbc0a71ff601a40f74df387ce5c3c47e4def8b9210d496181f102f203fa5c9c55317252e7e2cf85a1173d37b6384891e9bd71adc4c94de5a88246726ecc6c71bab19741164dd18b4616e435585cf1b9b60c496b4dc982d2009a6e3c6eb150f55fc3848389150d370e48987e89b8301d40134dbfaaba151a6dec70927e255fa6ddc55d0b9d36e6aae943485bb1ac416e87e89b6b10341604dafa6fa61026d6c8b12af60cea6d5c2291f1e0b2c3a096689b4b13042cd49538bde254a6d1c64305e1367e1e4928c9b2b1aaca084d9390861f54bac4d8f8d261a3c0804305a6060c12010c5bb004136362d685dd121d3616152840b26420b1c3148929299a148a6bbd545260d35be97a92ca8ff31fe4aa944b388ca12ca6b6d2f525d5358e32f839f0e591e1e20385bb19e504d609a80268dc31e1c9b4445788ae1b82423c457108d1dae22b876a8edb115c3b64d5f81c6056ca224d5d885a102c15294612941341635385bf0946558c47a881f079634126a4c6a91a871a0c9c486c5079e0f2c9634d3fa1da34f62f290e49a6f1004bfb48f191e24b9a45fc407117d34d61c696509a6310b4b834d2d98ce096c03b94748efb197caf7839f0ef9349695796b89303170435580ef13024e525cdc5bb09464e5407786b11735348620e929f2a3922de1d388b69a130e9c4564d07883a0ffc94f87e88c0b18149b44cf398fe4cac44b4c8988324e3a643c6b12fe11f9635397f08f3f1094077879e887b1fbc41b8873087a1ef439088a4869b10a40ec92b7255e0d343f24973846e555c4b94c7185f60ebc6794c0daebe1fba5fbc75d2af12f4e30297e2863b087c18e45f188560eb42f84a538cba175a4e2c0e32be525b6315847292cb0cbc9514963875a5cc20fac5c9043a07d24a5c6851295255e05981cf2d2e00fc0134955853e02324a8cd310ba12536c1192ca91e31de444487e891c7238c3f088f092931964395494581ee03cc013417d81ee05f24a0c24306b123c644393c091cb197439248d78eba114a462c75b275e1d220b1c35102c522be2d7875d0bcd115e472845711e2235a22bc8af2bf2231446b842308ad01662d68058927f17144e249218436009c238851e923b1bdc96c490f805a166a486c477118d242ec3f8544921311d4239800b29b9240e022890180de029a411c40127e9115e43a882308ad116621389e488af16fc22b84590d4e135a47ac6a713c923c62e1845708b24b2c3538bf691d3100449348e78b521a0c5fa48dfa56e4ac43f7888b124e1c6cadc48c9868645f2461c8c301d6039c5d448c398e203a45bb48bd86a2) (q (ReplayFast.packedGroup 6 0x1ac4077808c8f2b0ff41cd879486930d244964e9d84520ee49538dd730fa5fe2720c0ef13c937b64448791110e1f846f6439793f60e5c5004a63842e0b2a517ca7514150e2e517838b14c53476162829494ef0a749e94a7191e228ea535c7ef25bd2916b0995b894534cfc53f4031941e29dc0188a1109d21d7453544e98eba13a2018c03114222814505933f13f9289e12095b48c0339044bf40319422282453b80310c01256686792d521fa1c5c88248d98a8a152427888552e39201620987512c764c1a052c0a5260d0fde20986930c3e1d42018c031100a27fc32e90c707ee190c68e4805ad6229121fbc4130cce1ee4349885e8063138c2f284b108260a9490885af0e5e289c2fa83f70cde192432186472ece0bc417780f907d200c40c285c51c050fde51388d908260a9490883f7140e0484402864d21a50fde6c88413054a484439792e1058e256474e8a291f1e08ac326815321b2334c0c183c307ee219453850d980220c049fa4a2791b2104c15292110e5e289c34086930d1e256400086670d663a7451482c7140e434e08e812105e250e44024e9d8ce229f61e493d3078d28a61149767078619c2513c8d908260a942d7872f0ea24b8416487b9019a364453e9307198a4f4ca378a07219e289c86286610e364362513ca29144e0e3c6224a7d8c5a08a437f9505095617749ce48d988260a949088a7c8063047413282a508264b841638f8f0e822364145818319a63a7486e90d300623aba53eca7d0e82231a53ec5af054a104cb1d875125c24c1c08e8c2b0786060c85f4301854a10c418046018c0229ae35c8e8d2215180653b84e30b5e0a9420993310d1e1a043a693c321da52e430085d9299d1806503846514d6180453e54cf9b4e1cbc41885091c7212ac07a8010a97316bca5ac5c50bcd3286bf48809194152b6326943905e1527652195c31491523635c94758d524792300c65d0c014c962e1865d2a492fd652b8393145129de5078a0914ee28445098bf50d3a1a0c8644d438fd2282a682c975018627f25faca091422284c6828bf513fe1aa46a189f901c6480a682cbf5264a3412746c6a91d1934164ff96e712e92fd65098bf513f2480c0718d0514152fd65fa8a12a64b28245088a13264a51d44ff89f9084e1aa4901947f9416038c53a547d943a616c0c086cf14b9386650b92031492038c2df8e18a8eb284c99289ff1302282a992c4b113f22fd6152842d0d06000420596d52ebe21ccba98a0112c65964501957d26491166251845884c309849fb46259e120fb43124a7b8cb619742404a7982122a0a53bcbf514f229ec533840114ed2fd65098a110b521a0c502841d17e935be6b79752951f61445474c078ac20e9c603546d8ac22542a33c2ab004d51863f08940a8af0ebcb885453881e579aa28c3ad296d4fe613e93f8a8970aac9e9433987da0f7c19c53dda7ba20f2a23c0fb085e102c15294a127ee2964a119303260200dc13e954aa853198c8a4542381f65c6c60e541f88ca2c5253bd2a114ed5076353965e91b7236cb6252e5840e4b9244ac89510711d2e3a59130a80b4cf410b84132606180aa01c4a3084623d24f7c9ef13254fee33d93fb09551a2e1d9868a9a1316ec20e8d089d53172cbad4675a942102c152915b1d524c8478483c50d2e09f433a8892a803184ca56413ba55e4adcb4588a302b604ea9e9c43127a54fee15682eea7eb03d407c8026a7e7100455453f19afe2b129f6c3c7170643829f5c3ff15251c0ea0782948c730f248708639073a1c0a9f2c57b16954f7642c882a998f599c97c86810d2600046639659042e03e465647d3904a1f4a45fc6ab117d4f6eaa8877ea7ab1aac5d553cf883e090ca9d53bd9c5a009a9dac1fb15294e9e071892c991716e495147538b76322c3a9536da6da21ca9ccc6872a7906ce0ae839503654e4e04f8294a71f0e444a05389884e52329c0c18112854df635c875f221533be3588ceea6eb15845054b6b80422daa50dc55d0ac2286a9b6d2af0fd22a8233ec67d09552906341868714812da6341868716d14da62e584e0a6b320dc9579351952a4b2c571534f8d4e2b8a33ec67d07f14d262dc944896e31a9c5b853418ac25012525c5531495429e02790a69bfb13ac6fe4dbd83ba5b323e8c4231b7918a610087d0803f18a400f4f9190663e4245bc207116d4cfe1ff92a0a6731874988488f83f6223a706c2071c194cde0fe969484ff01a413f46f9854a30aa319c4310df1185e30b8632a31b04348c6515ba9420a94216830d0816456a641c41b19054cbe6ac96229a9708046a5532b81c6023298ac5a3080234262b08d088433104410c874c8af31a0c2bc530f8b422b82982d30b18ad4bde2d08a9ea5d716e45b852e7854e0aa425552e58ac20e9cc1752df88325bb2964d72315d1321e2d08c86a58f1aac962c6870d894b0e34086c0a57f01040914d658802359295cc2171f1d4ace10b82cca547109c3588c8b0eb127be2b08020939727bc35489ca999f1aa466742af89520aba94fd76d223945a600091690619319e323854283eb319c0fa528f864e49aa939c153202d487613b9130a437168441441f5ab7e5b4c0fa41bd8d5206f290cc40b2b150d1e2178346a4234d7c9e182c8917b18fc45e43618e161c341b050eba1d61522902c5b92ac547fe47e82c68c4b) (ReplayFast.packedGroup 6 0x2d0401b8ad2843f0ab498b4037806e5adc59a841d10ea22343ea83a72b7900de10f8025006d083e208939e80af503caec84d2806f15e4b5b841d006e2e9c43a888d0faa59b421d40378af2107410f8439024a16d4b5b8431174e21d444687d508760e042d28b7f041e4c0c98087670822015c998803726d5083e2bc85b7043e288420e8439024a2e9c35388751112216444687d52d6e16945bf88850f92104421c872f0ece083c72e8a76843f087cb5b967b2b7a1fbc9578a69255e1554b918cbe843f57e450785b70af210e409296b716ea1aa414f850316fe23143e387ef10a6083e1d88411083a16d421c87672662083c340868d06b61b0cb8582190146196410f973c8a072dd4b5b88c50fde140a2dbc5790b6e29bc21a95f114511f363828e008b6f15e4b5b8a6f0b6e10744ae96ed0fde1f34af9886d01c6031a4aeca4d14c2155453545b7ad6e287c4ae85b71a4221b250fd5f9144115e621c96b703c2106c2bc8a7530e2287c44687d5087629ec20d8a5b2cf529ee20d85a515f129d6b5b92a1166915e62bc8ae694e32b9cac98b3485a31a441684a6fa67e2e9a534d72318dd094612882a70281299e48595f294bf15a40ea4a5d87ca0fb417f8cac9293075414c854f1291296e1d882fb02ea38047b98705157a4f0494e820e949303cc0518141039915e61068b3488bb1d94a464125965a2c5c22e8765006229240928579109a2eba2bcca5b0df22ec42d48579118a21ca37cc2a50df1296e34e8c3b23bd04965a0845d0eca296c2d486830af221cc957972318de51d409291de94b7523463e4a4988ba2d045a185a90d0610046c186a71669291e06682171b92025c0ea47edad1e23b235dc2212255117658b80310d762d0422e87ed2d461d9c20e8abd2346197c8eb8a4116120f0438496d728d647aa520c01101c6204c59a4a1fae462cd23f6c76708ba104c50f87ed14772af45738b0914731aa4417cded0d9d1fb6552895d0afe4cc434096b28d7700c4b56845d168228e43f68aa50d76028c20e967b16121c249e088870fc22cd43538a7503c60d6441782412c0a2be222ec45d168128e65a08a1f083a1d9ca468b7518de28be35389c514e9287e20e8ae71413436459a48f9a5a222243c886a905b6090414c8659113123169579723174d21b699f8c6e8277349409d42f5a9ae0bd222ec45d2d651be660e85f9086a03ec0b2816b2846085ca9846bb84965cdc37c83b70d75214604b80268fdb307421a80fb02ca05aca0246bb81f203d4661802685eb0a9417a46758faa16961cd86ba8a070e6c9d944e98eda53aa0a0c141028e009a17ac2f5257112ce2b48850806300c427144598cde227a16ac38905a90d7647c8a4901d2285a076c6a70a0500c650880ed141e00c450484b11d1a480c0718c9b03c2116451c8a2f0b7e56bc5248873255e51f2018ca09141e03b401884e910da102c2d2842d2af2528415285e30bca00b4908835d09d6147428f83311e2a55140a7804725c10d7611685a5081612cc01685a5054a10b4205800107f20d7435188c513f10d76a50889327ee0d7408e867489671a0434192e11506288c54480c125961fb425948c5a78633e2274c5c50b5e13a402e875d115e31ac74686b90dbe30c405788c508560e041168a1f08ca491250fca1f264a297a436ca47148208b452d8a3b2b5e21ec42c8a0b0d4e21b252dca8f1506288c9658a4f910221b2523c4e9297a1d7474686b90c265054116865d250928ee20389fc94733a3422c8a39145f0f2c5174a39ab5e5e74439881d1c3116964fc8e8d085216944ff44599d1a2a0c22c8a4e946f16a46c14a358462009a4bec89f0459175e14f95ec89af038c4f244a390e60d2e9578d42841f0e9421d420d853e170c86940ed9412283c018834b041a03b44bf8a6f0bae29a447886a71486307c0718a75084657e452b40ed841a283c018834b0bae0784086820f0f564eb42588a4314de1aa42138a6909461fa453a85bf1112038c076877910b2135c32d8a7b2585196e9e681f3288a0f9c0bf8179256508360188a0f0696083450885d712fa196c21a89fe8cb7107432d8a318d4e282a4bec5d708321aa4240865b086625f44788a5c8cb751fc9e64481871e1b3c44687d511121e4444387e10e124ecc1e783cd2baa357c1ab420d94220d2c50780310bae12c40f08a3713fe04343548a31141608345018a351112128c67087ab0b7e03b43bc865d0cb64eb424084d6946f12c421993cd01c628d64ff8a0b08321aa453a45d7ac92284450285d714121004ad78873255e28c6b918a0a8baf175c502486d8cba1b022ebca131412175c43689fe92f31b7ca92486d93f2282c20d84a32e461a9c4f28887111a038c0f187e10faa0044501838f0e124bb22ebc4190d5227e42d2ce4114150d2e50785a5142228241a58a050bae307c071841d1026282a2ebc5d712f229c451845d78d0e1ae4a4e80dd1a0a1aa47ab434b8962175c5338a39148e0ffc20c829f0d5257e452d834b0fde0e3c35d45d78bae12c452186a9084e28d4343886d14d1175e25890dd0d0e28c451d87e9111221642eb865d146d16962d28a08930f4e1c4c345a5a5aa2842259c5a5094612ca96ac03125aa28d43438a690d4e286421488752787222442c8dd50d814b564fe868721bb570c50550d98d5239062518e40a1a7))) (q (ReplayFast.packedGroup 6 0x18c15281db038e03ec4d48c1d26060044b4f406395f2245c31c87c7006e04944368b09165a0be4211870900c6238c5d388751026221c07187e12b42296248bc7c7165a00dc5a08aa5085229023e3caf9122e18e409287c7178e038c5848b2d16822b9c59a841f10251f1e3e38b40922f57e45738b2d084e245a4a9c88125ad247e34084e8922f2d045048aa4922b002c0a74639905e04940c38a6d0c720f0c3b38b09122a61c471c4915806e0a940e3930310aa594a31cc037024a061c209801101f603d407c876730e2157c31c8301042e3ffc01349059d2606ac82547458b361d1467148f9a5ce166a417c7671682523457347ed83aa0cc40e7417182e2059c10b4125824a13843f68a0e900b0cbc14047ed806e1e3c15383e70d2a035416592d908264b84a6592ef08a2152c3e4c1230016518c085474b91121e4444387e1123d1b0e2f593012cb51aee21490d88b4b01dc0ea44e98b662012092c037303a04921a4d5f329ae2512171c429053e1ac4077877106920b8a1eccae7116a2cd20e6c1cd07a3028c5424337969e4f3a15ad80905690c5ea569354856b037c10d969a854310b4ba34037806e2d02031c02511c62eba01bcad300c6169401b840d05420b0495595eb056a1a9c6528cbf04421c2418b83372a5a59f48974337994a197c99391cf2aae1a1c4b88cec862f0884aec932728b244ba15ac0630b4a00dc20682a105824aacaf5866f0cbe474498093030472215499391d50e123212111c6df12e1057ea0b94c30245018e2d28037081a49e41c082a105824aac21695eb030e2f8c384815f110e1f84031415fa782518c5a9406397c6108c38482b5122a2f5c1aa83570482056c0318c1d16a61f240af829d05da0bbc980930310aa08e4111912e806f00dc2d282a1062e542451d4317806e0a842d284e9076a0cdc2d282a109d20ed41c08037081a0f446218bcb0806088432f946316ea0c5c222874a862f313c384831718850f462d282a109d20ed401b829f07b20f4451c8c8487a3169401b82a109d20ed414f83d9081a1ae42db86bb2aae57644b883d087b30f643e444e9806e0a842d2840d0582112421783370fda310c5e584e90d851fb614f86a90f9220bc36787c88fbb197c1cf895c8f932d4c5eb8be303b2170c48b46cf873e1b0e110865f12b90cde6078bbf1472308218bc2f903b2170ca9293c12bc61b7c3758885053a31d43eb8f850ad216cc5158316856b2f5c17c8be2806f0a842d2840d006e0efc05189e308920f9420a82b50d86303c5b286a90b864b44444888b10b24ac419b8c3301de43640f48c2f02b60734199822d12e2197496146c3881a2b9c4f183bf08921054051829f11f22a9215ac5a5081a0a841df8449082a278cac586b90b6e5604051919d09d20ad460d8389184113a66218389189d0ad614f88f90fba2dfa150c2a1004a0ad21eccbbf17962f8c4828bfc85430a842d2840d006e0ad493c94d32a860e041ec85b5157a197c274866f16121c248ea86c312e21b7ca9285c32ed51b0e9a586cf23a113a632f8a2114c210a42e187092a4a1d5c36f88892ff6216434086c30d4e29fa1ecc039165a2af458486870cbe1c241ec94012cfa47721ecd1cf23aa184c4a9870e856b0ad451d85a505420ee415a8a0f16120e543848ae70d520c3e6f291a083530c3c0d481931d490c3e7808191211d0ad62d29543054300dc15a82a100710ad6012830e854300dc2d2840d15f20f64ac587c9141d088e150810d04460ad42748f5b02363bca1ecc0370b4a138457c85b5081a57341ec8abd264e4bec36786ba87b328b49938a7f0d4e4bec35d430f8b4a00dc1878a3d1836303c01c842f084e57e461082f9070e17240f8815b0e124fba187c5a5081a1fb4187842f0d7211241c083d9188632146528905853e1c24346890487b316dc5078bc701c60f646378c4f18c615ec384865d0ac65e321ecc403053e109c6f3808d07b216fc17c8cbe905f20bc642486d870e21b2187caf92b021fb418787c78b6e1f1a187c4031442293453085c3061d1fb62d284e10b6a1034ac595cd081a562c57c8abd04424c9ca0385b722551f2636787c7954a1f162148cf916125a4444346cf8d4e39145d3468d81c62f1a1e8cde716121b3c44288892712216464e92c719490a66394875684f7028c4af4219acf22c2201bc037004a1f1a01bcad3043209ec3e48037172a57ac5ba86a92bd65aba10cc27b0f9229c4af5803704322fa40c381250cbe16d410786810fd908661de80a3030e57ac09285b5006e1d9c1078c710d1a32cc10c8709049e0f4414c80e31b450cde20883370aab0a6c14886f52b6d09ee3e480370aaa2e545bf840d04f62dd49558a2916a509ee2068b7f14b62d4c32f8221073e287c1da8b89048609ec5c787c494b70efc85f958b07122e222aac7c90aaa1694206842d25560b0457c840314b628a632f8a292efd296eba38be2945354b486345558aaa2be4584979b15cd15563e48db50aa9287e110839f0cbe5e8a4aed1992a5a447a3e4cad30f922a923eecb8927121f723e4c7c9141e231609e8b0890db0e8464247c98b4a550c2d287c715f232dc507840d0f9216ccae6977f15791f260a9975520091f1e35c90cb0b6f1aa4ba745a5806e2c5a2aac0370aaa316a2bcc3cd25991556ac98ccc8a07105c0fc8d34806f) (q (ReplayFast.packedGroup 6 0x5a9a107c16d0c0660ac4a1820f067a28245d08c8717510cf64058935300e202c49a833d173e06f219eca09041f2a9c4058935041e2e7c55185530379083e2da85cb041e1a0419e494382da180cc15880b126a2e5c7238b930379202e9b4880b01aa247434a97ad2d4e250c45b89f892872e5c72385bb17222d342e886ab1b99202e54d880b0fee209450d85d490171064b768441074e2852301c17d15b1154670b85d282fb05f42a886030812168c1608adb2fb6008231ac5cb3079180e0b68a1f0aa2168c69b8adc8aa305f40b6860315d6202c54a89d70c6a2b6c2358ae50b7a05d44a187052782222c11688250aa118d61dd85cb142e18d49b84a17942e0082405c3bb152a16f4405950918a655fc384888b284a20940ad88972de231e2405c80b0aa624d463b8a17261631b2405c935142e10241608845082a57f4405937e839b0bec0ba81cc8c0705b43018a1f952a080456e4a178b3e2b92504c5cb0a2125769c5863c8c0705b454a8aeb02fa24d44ae860293af24d44ae49a9876205d438681610caa1522301cae902fa180c49a97e502da16f49ac85d08c07172c0be89350a222ba44eb85bd1352180a4ebce47260925762a98ae482fb2b640b6817d13fe4ed454a856112ba10ac17d83ad251a34ba4aec13d15b505f60b6982b0b9605f4c388add13fe25742de841b262a2baa4aecb7925d6168c603417da6d2172cc38895d123a035434a92d92d4e1b7c0be89ff152a16f4572859f180d05f60be8a4318ba31645e285bb13ae0ea432f886a92bb172ca48895c93c70ffc2cf92989353210c3ea89a892bb05f42ea88430faa2b744ae89a99afe2b0a4aec8b7142d05f62b08a4a82db05b40be8ad915ba10bc9538ae915c62ab432f92ff19c21c149c08ada92a717dcb5a416d92a6518c9b484270b76254c0b6982b12ba102c21784492e96076c2e580d515ea1fa4358888b0ebe4ff439792d93086114409180e313ca206c9a084a10b925c5a4aec5bb178e038c4ae87e90d622224445879115f6031c40d8561146525766538c170d5225524a9c16d02fa2bba490d71530ad245e500820513211a3658d8b19162622fc564416d82fa1a34c1594c502d91f163588cce82db05b41a487c50a9e391c2dd92a3004232c240dc82510364aa42e748c5aba22cca402c7e910091fae49a8b148d1b05f4c159369118a10bc2e589170fd610bc95389210d621fa4444879110b22574346895292bb2b5496b8aaa92a7109ca084921966e2ae435488b91bda396a48bc4090b963432462ca0526d216ec2e588c50b6a083c58c88e38d0254e2462c5bb1636168c2b08155163122ee2cf92a2908f0e548cf482faa9e2c12402c8b9166d1fae96c8695100a610a357c5b91b7505f60be8ad902fa2bd457d87e9111221645298af082fb60ac0be93690d5e05b456d8ae30b7210e42e5957f111620943f58aeb2922574457247ebaafe222c41285b90b465f6c2e746038872172c301889729222b923e2c56906911abe35789ff040e10e42e5949115ca167c68483ff0a222b0a357c9ff040e180a356c5b50d5905f62e584390ece1ae4a3a91e50d622cda0b6c43305f657d41d8816d1b6205f452446ad8dee58ec27584bd2669193e2218b38867b16ec20c864f1a4250ec19e464f95aa341c59b43498692051c1a4816f013a073a301cbd315d514462da8695041d0cf61ff8ace8637011c95f430b884a55a2184c5b112410bfe35686af108d04d604e81c50269015ea0b805685fb0e8418d42bd84e23e5215dc4051879059e0b3974c84f303bc6ca426d853e1a1413683090fd60af2136d5db0616504c15d425b87ba52920ccc19904b609bc13c8edc84b7462c1368f28835f43e475c81a5202106669038eff04e245ca092d00d1ff20664741410f809e11da031c00d2c7100de01b841300c61a5496c810f30861e3c1f38125065e1122092c03700c6043c3c782a708261a54092911d2dd20c52092c03700c6043c3c782a725b21a54c21862d082603549708c7b0d7204940c381af04b6114409180e30216200400b800b029e08f41d982fd0a224c8c2508b0915f21f1421189e5174d0bf66b390fb2026063c839425b806e018c08782198f1e0f9c2098448835f00dc031810f0f1e0a9c1f3841301aa1a549708c7b0d72610c96c8125030e054c2248451024620042b78a731ace43ea0d3c219034e06bc7494219a096068c791410f806e6074031c03708261cbc03182ff03b6043c15281c701f610d44d496590c060bb4b3380d1042e193c12680771b1e22ec052857f2ff5043e17f81db00c6049401b8413105e10bc224821904b61bdcb1d831f067a0fb408782c684b731ec35c81872056432c0d0856f238d086601b8413105e0bfc217844900c6550c09281872e960bf40ed872f06420a9c10c814d062908660c396d104b631ec35c821922cd1f1e354895287b30344b1842ff80c600dc209872f0f8e0bfc1529731085a331a17fc06307b21f1c4628d0105fd23163e383d900c600dc092818705fa0bfe51d8b4085fb104c11483b91b5636b4068886d05fa0bfa436c3b92d420f9c95342ff85fe05423e3caa5024a0f640c3987111890bfeb1d86f71b5653bc10b82ff0132363c12a95b487b3018c01b86392a860f6231cc72f00220b9c07c855e87b304940c3987107b22a92031c0370f8e) (ReplayFast.packedGroup 6 0x44644b28ad7087a2b542de84eb13d2110c51287f1257a229436f9485165110f642187d51449086600481e72bd624d472584eb0ad2052c5648b1b087a21f441280092bd6086221ed80b2b8e119c36f948519950d6e20d893683cb0ef417d824b2e6e0974b1e802701ea566a0e9c0093056028c1de81e70b7a052c2b489351466074c0ad81e508364a6c95b87ef2dda4adc88c843d15ad079600495eb03ce24d40f282198b7a392c2e941e58b7a20dc95b929b03ca108457f41e787160d6c0f38b670b760e2c1ad81e716c60cf43c384110e5e002426888972bfa20ec5ad877707621ab462f86df08621e347008219168d079e1ad897b06b62b442cf8009085236cc3e681e686b70e2c35e833d12862a6cc03838b06b51af651586bc94772cf499f8b329457106c0048a2b2dda1fbc957957f27821f3458346bd8d7a250c58a4a39a6162c4a35ec59f001257ac0048e81085236ccafe91130e0a2bfc0ad86bc946710c43c64a2b8b3e154c51947878f0e5f040048a2b2bd634dc5644a2b95ae1e1e1c58a2b0f0d0d6e2dd841d06b528ae51597c1001228e4af584070b7a28ec6798b149477101c94c4a39801257ac58d8a3387fe4a62516d30b167128aebe080091cbe57ac69b8e808f1b092c3c6478795521e1c551497b8aa62b424b2c5a315ad250eaf5800890131b9458346ad85f609742fc81408c1b01c4b9345f983be512a288cc1d02d605942fc80fb086a0274051897a871710d4af8800980120c1c0de982b0b960e2c31c89630ec6258cb5d962487174da430685110b961da40048307037a60ac06c82a501aa3e3c1e3845f21c22fd469b838a8c1b002418381bd30560a943c793688a230024c158307037a3aa4b98842d081e0a943978cc681b360ac30685cb060e06f400493690a221d7cabc840f054a03541868f8f058e00149e98a7d21c20e9c2b08e4b01b22bfa306c5cb060e06f400493690a221d7cc158307037a23140049579081e0a9406a830d1f1e0b1c00293d327d91446152851125b21a544b297308a634dfc6d9961119ea444a0a2c021140500269b490d10b9628cc51685b10b9613ac004854f0ebe58ec37b84c50a39033e15580f5094e033c05f4009860e06f42e5800929a61d9a004c307037a172c0048a2d305623144a1875f081210b4b98963b125e1a0433780010a620514356814d06420aac01380f91222183451585d5106e4adc95788a310111ab637b963b0b62131499a4531ac761a04000942d29aa14c49a180f9122114c637b84eb0d5a14c4a424a2da68228b2519d5430ecd28b62e5856f218928ae9d595212fdd0b462f585ed05a120265a893e516a9201e2168280896b1a0c25a47fdafd2328440488070ff928a68eb921d1de9288602193a4943f3bd4bc191d6831b06347db422f845e5b624bdd4672e31250ea4887629223132c09148e3a1d615123b9c2a5081e1dca462d82b117f0c1c01281bc91770aaca18480b8a9e4d04334c4eb267518d61ae897a88bf168c50942198cbe5baa0dec1bd095a4da20f3cac708be2b420dec1bd0c0619a40f383bb0b7a172c10c8b2f25a2222c4128cdb126a574459542198c6a60ac1dd85bd126a202c10c8ad11b862b3a405c935100a22244458791104a202c59b8b3d1222167c645480b884a16f413c88c48be32cac22f8b028b9b22d459b41e78cd206f4301816d03ce4da40fd85f1141a11a4968888b111221643c88885257a1aa421285bd141603bc6ca881b0036173448e8a131d3a4b5cc0745f188d24b4444588250b7a57420f3c1bd0cd2180c0f385f1116a4dd22f8c5a3084a16f4b0885d101de20dc95785f123ce03649688cc083cf079c07788bf101622ea45fc1e701de2ce42de88bf2c761a04a9c8b36917f16f445f88e2917715844a141e78b7a10940f392b111162012334c1bd0c0605b445d8a1f0cd10cde21383370cd5287e1dd85cb19b624d419e822d143e2ea42ae8c8a943f16ec2ae81548eeb1dd42334851813a2142334c5cb0cd21cd450b937c8cd3172c3348bb327aa4df2334c935067a0eec2048a1f089210543348b98943f24d419e85bb11c7174441b92af100922ee301816d11761f9c55089f90ac2322a45dcaa70b7622ec471963a91775eb42dd8aa111762a8a50bc6b10d522ea250ac55d161d275e0108a9885c707643f488851112222c3c892b105c5250e45a8a82917f167c45a8b328fd7158450247e78b462aa2268c55316c50d6e9f5938c867b167c551420f916a2c4a0dec60302da60ac0de820f04022a9c10784d10f3e08045548aa1080208042e588230d5622fc6e897bd18922a4c19e835a89a3083c10084d1126a2a8c2a9859f04021a366458aa0841f2c64107868d0f3f1574116468d8b962c6c268868d162637441ad83bd014656d4114829b0fce56da107c4d1126a3a0454d85bd09a224d47238154837b180c10781bd0f3e1fac45bcbd316891fae3148d4b16711e7e3018b1b0f3e2c4a0dec20f0c061fac0de88b7122315842a98a11126a2cf245bcb37116e03bc59785a1122122de59b939501de4adc48887ef0b3e4b7c59e891d15a906f630181bd0c52202e72c893526e906f631481bd166624d445b8a0a837b167c0de47eb8c06083c40585610aa61fac502480b962657a49ca420f82da180c1078a9b15422aa42dc85a30802322219ec68101aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49e45558943158527360b28ac493974bd445c49c5a55e4b2c5674965811a074c549495f8cbe0e2a49bccfb0efe328a47bc6a713d521f650b8b70843316ec10c41ff955207fc4d0468d954e07fc4cf4665af5647122dcd25d2986075a0e9ce5503a509e63538af483a7074c1ad85cb0ebe5e240b281d30b961d7c2dc86a123d21b9c59f8dc71619079e95b892c83a70d6c206887d03a60d6c0b28b3d0dd62a1c58583b52b162afc592866f04420e7c33191392aae482a0e9c68d0b7a0d6c20681d30b421a1c0f380212a7209e41da958b24f22ab213ccab125562b6a0e9c68d10fa0d6c206816503a62cac2da8279160e0ed4ac58abb2b9a19bc6884279880616f40ec838905f255fc3848665110e2b943bb92ab0e56197c55d41d386b610340b2859f04f20ed4ac59279126e19bc57081d315be2ab42da865d073e573a13cc6eb150e167c1ad8165160616d413c840d2556573455888c58cde4c9a43ec35b02ca2bec57b840d0b3e21f44628aec90fb1c2447b468d811a0d6c206887d067a0ed493c868d152924de2dd815490fb0594046835b067a21f44af8bad170e1c2449b495f9b8e2a6243ec40d1702231443e8b7a918b16ec1da927902aa180a43ec709118916e6be08afd15ee101c63f887d104a16e457a4943873e197cbe588b884f32b6c13c8b04926f13445d248f789a22bd2462c4d116f922b60ba895e901716ec45647d9882e60a23c3c42911e91dd63308774841f083c56e46af916a2c7a287c50f1a6e2cc22e9c5bd0d5e174a1bdc55d15e10d6e1bd8a1506b51d9e2d08a3886b70dec1ad808d11890d6e1ad837b14290d6e3c3837b08522c641ad808d02ca172c3e98b130ae61a9c4f281e30ad21d9c3ec90a102ea2bfa3c3c37b101516c60ef85b08ceb4d2459b459d91ee2d121bdc37b0b3a19d21bdc37b0f0e05945628acf10d70ff495047878cea1e1c1bd8d7f0fde4abc965855d163d1e1e0468aa706f610740468165152e0ff421f87ef255e1e1a33ac37b0cea21ac35785d490d70594c1693f08ceb0dec04681650baa364c54b437b8402023455381651132172c1bd8aa1083a21d433a888c9017023454d435b86b62c542a9835b011a24da3e9c80b1626222c41285b884f310942dc87d304f11abe20d8dfe86b7250c357886b12f61abc51d86af12860d6c2de889690d70234435896492871abc4a1808d300d250e4e58939811a250a357c08d0402601c100808d154e02341008aa3067a059444c86eb07361aba2dcc5b90b9d21ae20d89c50b3e24e456846af845a2a8432e886b0d5d272e046833d07fa16ec72849c587fa4a624b2c16515ee2b144f18a969287059454b48c5918a1752225c44b153924de2dd8e470b9e231641b92af1015226644c8aee914b055c0ee940c9133080454b480b96262c649658a9a8b6316c42cd84a7061112f62b484eb0b9205bc2a294370ca2076c3979717094a07acc23890b097a07b41ed89708fef056c3a947d995de1d4e1c482f90fa118362b484eb14cd14464e586b10d4e2732268c6a70ea50236a31808c88cf37ac4d0408d909a023221ecb052f0a2ae2126d2af2afe2b6a0e9cac304422ab2046c5bb03a62b245898b1915ba0a7c35389c50119074e0b6841d039a22343ea83fd25d1073640292c915c505960e981cd02ca2314126843d08be07ec3f3443d8b9661c418381bd29a6603caa1963b0d02119c54c8aa72afe2204415424d8b3e0cf40fd8a0c82cb60ac0e681650a1e24d4be9416582ca05ae18381bc82cb074c0e695eb02ca167c2d185cb02d6080472394911c9505ae5549491154505962888c1d01f605ac0b280d3024507360a2824d039a1d3c0e9424d860e07340de85cb03a60514012987084475c8c58241cd839a0c1c21e41cd860e07340de41e58e5a1a0411141cd828a074c3ec84d103ca1fdc0e681d309a21f640a285cb0ece2a9c12683bd2f8a197c116866f1b350936553824d2f8a2e0c32f866f241d093606780a303ae07540a0824d201218323fbc7d903a613440a287f703cb0794be285cb0ece2a9c32f866f23ad1ece20e878790ea2a820e6c1cd03a60514bde85cb06f613443b38aa70d0e08b42ae865d24ea1ecc93741cd8a9e172c0a281d306f61f6426887f7039a16ec3c38aa88fef153c26889d68fb3074c18381452f6a10f6426816c828b0c1c0de8145004a1f620a2c1d3060e10f40de87d92bf237bc9b487f7101605123fbc20513dd1f66183843d037a074c20492790702550ca6984d1301e2a9c54c8a1b2afe221c3bb865f0f9b1c2439547bd8ebe4c4a3c6c6a715710cde2e5875f17663b5c98986a9171a0cdc5ab47878fb25ef235ec6a7162513462688307037a172c0f081d3040261c435e888b104a08b43578b128d7b56c49e087cd15fd193e357822c839b104439783b10d5a0732268c1d3087a119e18381bd29a607ec4fd84690cbe0e2c505443d87760c1cb9881bc87171a9c44c41e78d0e4f742e741d3860e06f40e981e7071610f454983ff08ce11ae3f38d371551119e004846b11b62a6221ec1d300120e2caf58a9a84332aa4c308aa683a7074c00481e70b7a052c2b489350432106c21e84670b4660dc26887bd0b3b157459244d190861f54be483a5157d119e20d84eb0ad25bb43f987f70eee2094327859d11a214845a283a50cbe1b7c729872c887b) (ReplayFast.packedGroup 6 0x5e145744033811a000c019817d011a000c1839369041f035496c869530861e3ca6582a7077e11443e494e282fb00cc183983908160a94a50944725561e3c1c08a9915224bdc54f85bb2afe197ca92888500421b7c40a854f300e361427480c10d0258045504033b07207fc54b8a992bd621140be88b90d521c241f2874b0f7a2a42001c03305822a6c58c800305ea083c04682a50f1e1d9c58842f59c9628e2160c033011a1be456e8b190006486c45c8b1111161e344128b131c96110a019c03305820bd4553859d05820bd455380330006023420985d30b422cbc06a869525c22ba420d8b371c9a4e5217ac2f50582023437c8ae90006172c3b28b370d721ad217ac2c100061e34597808d0df22ba46438b368583000c01982c110d60d6a160c00300660b042e983fd011a0e0c2d085bd0b96607417a4383811a0a943c785a10b7a2ca4152878f07fa4ad435380e325c600441c18b0286b72f4c59c42f59a422b82160c00305ea0b042d1845d05821684001803305ea1e3454f8795261d0b0600182f505821f942a88ae285830d6c00182f50b760b04a24435b80061f943c68b2885eb023415286f905ea4bdc3c787e685eb023437c835a806700cc001846b116e04ee57d808d0a1e2cbc09d860317362cda09dc5a1011a18e458582f50276153cafe413b827620dc33a450f881e035434a92e102d500ce001846b0066143c2de944910724af46a985a11459143e019800308d6143c6a58afc8a1f00cc001846b0a1e05aa2a8c6051671143e001808d054a103c28780d525c20c341638681000a4f4c2a885a32b862ce22a8c5bd0fca2ce458284010aa100ce001846b0b6200cc90d86028067000c23585bd0b62512441b92af0b422464071808d002200ccabf8aec806702342d0891901c6004400185bd2892210c3ea85a1011a0bd49858ab900662c122d8c08d0b622bcc2f886030c522ca22f8c08d0c7224d4be985f08b63104c2de80d50d2a4b84301862915ea2474b538b331572257444b446b811a07fc5538a9702d611ac04682a50f1e4bdc1adc7e51541000e00193688613204c57142c18b760d6a10cc5b10611000e25682190006168c1608a150fa50b062e584ad04321cd43b2800304022a9c550841d10ea221495e82c10d7251d454a42c18802168c39e8681011a0354a6d877f0581000e25680028d5b0ec4356446988d22a9a092cd6702491ef64368d008f5b603c55e40a587da02923c4c2011c2d1dce1fe87d88bf707f46bf44f5840656621b0d34114e50c0606887728567077418040d9830e03620bec30702f9082e2e188de839b0d9c1b040cb83ba380a064c6a70bf5000e04686f903c2035410c8735021a0acc0c385cb0eca1ae40e68b1904162c4c56e87ad0d561e247bf80cb000603220e6c219011a07fc37c84050b461b9c39d8873255e073210cc08d0b96086416087bd09ea2c4459786f915c21e5645c808d0df21e5457047bd811a1e3458d820115521be422ecaeb168a172c22e478db03e02321adc837255e0734a8e8adc858307fc44c4219811a0c1c0ff97bd14122c6c1008aa883ff1be40b6415583c61d4a046c155011a2b5c0b28ac515960464567408d83fe055456a808d15262b2c2ae85d5138a20da0ffc15506b62b542068acb0aba2b3c0aa835b011a2a4c2de8165158a4b2c353888b1036078c16081d38ea62b1a0aad82b06b6172c0aa87bd02aa028c1ad83bf03a6059420685b32b1649e44b2940f0ad213ac0eb8c990a3905560ff815502ca08642018807157e234456086850f1a360a403c1d302ca201c2b48972900f05940e981ff043219bc4034775823e5b7a10ccafb15fa2abc3ba8af083ff0d6c0aa81d302ca10342d995cd043207fa403c221264e2c94331855d0ad2452210cc66f0ad2086455f8ab515721a3632e838a843308849938b250aba50a20ffcafb15e219741c58af482ab0554046821906b6023454e8aa703fe0554206855d0baa20dc95785bb2a3a4aac54a41ff82aa02342e5866f12861d7cad385bb30c22d5a0aac08d06b605542e581ff077e1a344038a948d1b1a3445c86a9111221646ec41ff83a60d6c49c808d02aa1a34be8831903fe10340b285b30f3f573446245ff9386477219bc2211b6d0556046833702aa24e41ad8bb30b961d7cbc486b717150cde1ad81550b961ef419b8155011a05942e585bb0ebe1e7ca9694c32a56287c2ff433782aa0d6c2e587bd06b60cdc1ef83db02aa05942e5875f2f121e7c11c981726020bba3cfc35b2f1224e404697a116ae1adc5a5433782aa24e41ad808d0b9634c43de85bb0bfe0c6419b8b788bff2d5c2ff8b4882ab0234553879f03a616cc1ad840d02ca250c1df80a32b1625940aa854f12f6075a4b2c0a305360a44324934700e6048c333892f301105561ad840d2b16074c046816512ca4bdc0aa497b82923264648875082ab16ec0aa8b6a92cb028c206892f047e003400580492931250e0e985b306b6103449c808d02ca5734337932715211e7e0e985b306b6103449c808d02ca4aac16095cd154e1e7c97b8a91153224bc11093270e1251ac897479f811a074c49c835b081a4aac2d981652b9a0b043cf866f264e00845a541d383a62b440e989cd128625942de81d312f6279c56b494383a6273456a835b081a0d6c0e9897b0dd62a1c56383b52b16)) (q (ReplayFast.packedGroup 6 0x24234855303d622e4443877703da07ec54c820d870e002438485611baa1caa0f6c003001211a40f588b9111620944fc85b101de1e1c2b9864e83d74ea400441e5abf20024206958b000605ac9b485cb08d21eb40f2801b03d64ed43e388b883d7000c4fc89ff041a16c20f2c42b081a562c06a869525b211243c7984308a20a9ca719639024503662dd80090b962c644ca8003140a1facc3888bf15de036457f802515ba0c1445c8885070a2b249c485750b9d036600485cb000657e4c38400981b217c400441bd8e5e0acc2ce40d981b22becc1581bd004a0364c1580031402158454b80d9129a2bd206cc5f101b215840d8c55d140d03660d880d9305606f40f2825905bd07960de82df03d610340f241eb85be06f40f582f9070e0a8421a80fb03da056c3e842a1837a4da417a8a931536100c46d41eb85be0e5c57f41b181b260ac0d881eb027a168458641eb885216f400181bd1406117c50985d126fe584420288370f121a8c071834d140a0a7439f41b1b05603640d8813d1616253458241b1a6d206f417a8003140627f420188a90542281206cd82b01b207ac0d842df800606f401289f8836316ec00181bd0362096601285a1155107aec1580d903c216ec00181b109ae253428741b188be254450940d9b05606f42e981b1081a03640f2c02526d22a9c1d08aa10d4e175441e883b10b21ddc54e865d03ca1b0206cc0d926d206c4206892f037a16ec69784290e5e10c495b92af2ebe1d5c45183ed07e60ab43828259127607ac18141b18b965ab206cc5d3037a60ac9b482f501b20b7c01285bb037a0cf45518a93154e174409c840307421bac41c877d0fae06c454842df81b206f4c159369081a16d417a8cb72b9a0b7c2cf8ad12efe2aea16fc429000606f42e58db3222614c4382815b0ade04fa06cd82b037a365cc15800302a6174c39780d93056000c19e82df1535036621483a10c0610a40de8b151c8e0e0c06c85311aae401c1ee83ed06c5174e0de982b0006365c50589f91152281465b8a1112be27ea1cbd82d1c190e16c0f9368863b4abc43a8b3283630c740d842df883a0ff40de877b10164dfc382838107320e5c3519594836320ec3cd8837255e0ecc345824b02b606c414840d9885206f421885bb01b2061c2cf83850a6220dc1258d9e849b29e451141bd837a0b7c2e985610baa20dcafc824c8c070ff497241bd85be06f22d9cc5d0d4e315a26bc5a116710c1641b8843255e1f543f48e0d16250b7e2d985f90ba60b7c2f88975060a109c2b98a110b622f1c35484d6860b0c1450844a38b46101437384a30e7517e6086982a85bf174c0b685f90be216ec1fe8a0b0d620b7a2fcca050be3000cc1545d38ba62a542f884270ba605f46d7866a8be3174cc15800313f1174e2e985f115d236bc9a845f18ba606f60de982a8ba722d4c1585b10b6736bc40245b18006282a2d0c5a30b7651b217ec6eb05f9167620783b10bf21ab417d94b704ba28d221ec43d1359143e2878b448aa728040fd8a968aa303bc07389988a1f2a9c44a888e81d731cc07580e7175511ae1e280ae88bb2664077898e82c319240b0444381ce2d8221ecedb16e51086217951885830b045094389853e1dc2167c2cf03dd0e0e09c8b1486f72b5c57e822115810d6e03a8122860b20a44ff42f581aa1a5420992e0828b4da400185cb30e22a5c0a2816a858307ec5544145828a083e06a915a83ff05ac50041bd800627fa0beca1710fa2dda0aac16f039d04ee2d98521214e1472046c709160100ce1fe95a280435b7c0914003811a000cc1c8033161600845a285cb0ebe02bc35b83bb15f500ce0198021011a000cc1c813b02aa2b6c58689cb259d055609d86b702fa04ec0108003011a172c3af974b262605520bec13b0066008435b8aea82ab2aa456085bd2f0904ee01986030042000c2e5875f262602bc1dd8afd15ea2abc1bd8dd08067172c0468003081634c4010c08d000660e4010803316161c24211957f219e221c44594630fc24ac4553931f0276038c17c838906aa090452c8ae928825c32019c021011a000cc1c81550066083c2d0921b1cc261320aac021011a000cc1c82a5294210b40be82c10f1e0e042de84292ebe5b5441b824128922c0c384957f05f255c2010c08d000660e40ff85bd00422c2c21087092afe221c3f0877702aa2ba40b58afb05f20e243a9978506aa056c55f8241077e028c4a44155b0722c2cabf88890ef2221c3f0870908420a94a5095eb0f1e0e0457d8b2f05f21d4c1aa81e30482224c3519205166d00860de808d00060bd40ff85bd3072083c2d081550d762c1421e875300420efc051815b14bd05562148adb02aa0c22107c08d0006083c2de983915c22ca45818cef01de15ec44597dd103506f617a8603011a000c10781ff060a1aec0de8af4860b05ac579420f81aa4b6434a9843041e0cbca6542f5800607fc160808d054a1e3c20592ab30720c14be9835b05e90c16152842d08164aacabc95eb307216cc27486810e8200043c583050db603d407c821b2ead0d6e2de842900422c14583891310e9008621487530042078c4098e5885eb2ca45818ab70d4e15ec010865f1112154c42c8b2b123e1b02160c08d054a1e3caf5983915da2bcc2d0837b004107fe0468003307200cc5538b0b1b1207fc37c85bb157e) (q (ReplayFast.packedGroup 6 0x1c0a08bc06501ae034c69c81dd03be009cc018c9f00d201d4000868107e60f84164842d2942113c14584c703b6364422a85e50ffa045a069c0d700ca07741f081db27ea03e43d880072b16011c069964b020600c206bc5f901ad040e6858d571a26062c6ba40d787c210b422480010d0201941f981dd07c210b40819169061a0b2406b827f198a00a4499807300ea149411984c7276e17544fd898d156a0214b144525861a035c000868107e60f8416481dd0b2a53340a7858f0a4a356c30789fa8207077c0ed810300ca000434083f3085a01cc034980305de345c30194bd2c4e000434085990b0e26fc26996192c5a26dc4d886851371180e0ed84551b21163ea1385f1001600a2032c58f0c060efc33780651bbd163e6c883f303b610b4116860530f618a4005856b0b1d18a630183bf0cde076c116862903ba077c013804b000d18a6b0f81cb1a9d181630183bf07c219bc1da81dd03be10b40398527004e001c227804b0bca587a301c42d07c211222fcc0f9023a001a2f8d4272e5e1756b168d168b1f07742c7859503be009c6e480750a89174e2b895848ba3554439b45cf8352436a2e5c4dd074e08122dec0370ed116ee87a8ebf091a43b22dbc217004e0b2c3ad80528b6b0f74b7d4135837e04d22b2c4950ff620b42b24003800631ea2d9c0030b6d00de00180368063000c0184065800601922d8c0031951168e00195808107000c04145a1800628f22cfc00313e9159600185648adf000c5524561800626ba2aec0031835154e0018a548a63000c655421180060842287c003151513760018a0e89b7000c54644d780062d4a268c00317d1128e0018ad288d3000c591446780062cb222fc0031675100e001899c872f000c55e438780062cd21c2c00317f90d3600189ec8697000c5d8433da2364c42193d7af0f71088e0018b090b8a159c1118aff064e22bc5864327960a000c1118aff16120c9c54c8c312406038c21781db09d60cf44ef8ac70696363425c84bb264259ba1a5c00304462bfc58483271532480c0718567067a277c56381db0e6a13ac2e285ab1606522c6a4896115b50cf60018b090962137c56d8b03084e204a193c00316120c9c26f8b0516061a0c58092cb0d4e293a193c993064e2c0c5f28b04864f2c140018b090ace171434680588447000c1118b0d08020c9c50184eb1612159c19e8a990696264c10192a116090d2e0018b090962137c5828adb10462c0a19ec003083a100458485c503f251543f7843e8447000c1938a0309d62c242b385c5083a0e9c1118a9903f251543f789271afe0fc41fd8ac715da1bdc48e813a8447000c5848223132612c45828b0115b65c8c4408a5284470c9c50182031bd21fbc9578222864f000c584833d1326137c5818b01064e2c343418d5310f62164b494327864e2c1219ecb05064e2c34200860d2c122a62193c93515da0ff41cd896e8613221c582830915fe5c8c5854309960a2c2c00185bf06122c344108879110e2c2496586a7153221d4979920307961c1407184db09ba15cc23e873b12622022184c32706122bfa193cb0500062c24206875d1616221c2df86a70eb2105422743099616221c1114305a3fa09ac8b7430381ea05ea17acb1903f22a9a16fcb1b03f22aa216ac2a52eea4b82061caab01862ada128c229081e3e3c12894b6858302ec28c42b387b65322150c003161109660018b42841f46648c9848b232908360018ae6840f000c5738b0916860b5457c420580062c5a100c577045900ce3f4929d006507fe590822d0f2507ee0018b4083db000c57c41eb86122b8206cc0d90bf5079675e910521fa358485d41d39de23ed408990cc836306c4947832724161c6c94341b18dbe20fc193926d0e4248320b6c4c72a1505ae0b58c050dce2f520b5c6e50dd62f6a0b2d0a31fce078c88141459ada4f0208ccec72d063e62076cc390d0a1a0c61640d98fde4adc99b40098d521ac467f40038012000c10082070be260ac4fc802513fe03641a587ee81b3002400182070be208044fc982b117e2804afc87731405000e00480030be203b40a280d902320594012855282cb4da41078164823304642dd85a31a51046606c8145004a00245058119045903660a2842d0012172c47781db01b2245c0b282a5294255e499793fd26d1036600488ef060e036400488ef0d6e06c20a2c5a30012074c0fd816b03ca05b40a241e583ca07acafc86b715b507ae35b92cf10e64abc3f48e5a83cb00240e993b5001207ec9b692ce82d700240e9816b11de036600482050e6a57e406c41d393fe128c0ff41b1abf2280a076c5f10012172c3a7987101da009456e40ed800617c400485cb30e21d3c45f8aef0b76168c58c907d2a3903662338990800717e4001401b8f8a16ca001c01b13422c6c0048003058222fc57e95f908421fdc586401b81b260ac0e9802526d20bd40b28009081a000c23485530036562c07681fb153255fc540820c81db002450189f90362282c21187090ea613440f180ec80370024001936905ea006c0b2855308d210342da85cb0f3e1eb20e9c1e503d605b40e981ed1615074e0f281eb02da074c56d81ed8fee10820e9c1ed117222243c88bc70842038c0ad80c703a507b6354842f26d210342dd80d50d2a4b643c784493086114414e932b024507ae0f2800302d6) (ReplayFast.packedGroup 6 0x3a540c48ea68f3f1c2457f438387062bba076c0ed19c91e56463804f25811e3e5938b0f13c22c823c6cf350d7e3cda3c4c4732f7625aa19ac3b906691e1e3848b068efb1df40cf81a123de47f424591f68efb1df48209047091640f23bec1ad2066123c81b477b8bbe50fa3b9d4970bcd1dc6350815301e2274c81c47678ace24c41b795748ecb1d8c2d895ba89032b7c2408b248d233d547a18f531e9e159627d85648c4b1a4444d4231881e0f641188625058d0f4635c83d08eb300dc12c47578cbe339c31e4753a14a3cbc0c590588e971d2c5ff474f8d4e1aa45e442bd857a39ec7d282691f390af615e8e7304d639c215ec27705791d2ea948b548d1b1a3454f4747834e2c9239ec4891e311cde39b873b82fa07e400d47378e6e06b40c9909e8e6f48040ca908e8e5324f41d38b4d178a22d45f34703a11a062481b46f9874e2f7235dcd55031f063c68d46b79b0e24f2356d0710d5a3ae235ac53502051ab60c590108d2b41cc0c590128d1b07e4588468b878e0cd20c7c1a103563a1c747826b1d0904966b38125031e062c0d2906c831f3ad40c78e968ceb18ac42f466b928a511232bc3f311f1193ead484750f4e25c2254c2a7019a02fc254907a8c0b025c04e8121023e382442846038ab615e22fcc4eb030a50b49a180cb0a3e17b423b45d795f604e459e45d3883a29122ccc6e70b3116ce2e2856b115d16963f784eb0ace51522ccc40111d2320c2e987f0873316bc5ac4281804a0e6207dcc1d01f610bc01b875f0502360422744e5806e1d7a1ccc0370ebe0e62213c75f0dad1066353838687a31d948f243998b661ae48f2434987a2075a18ad22509223c3214ec29d309e3ba214ec80d092e12448d24235aef608d48da849b236d08d624884932385069e2348235053a07ac0d38b00853b08d458f802d08d210cc9e680e3103207acb9185bf111a175c5ce87d5053a0f3c9d985f9140e514c1cc8af0846b11a40bc8b0e81e757e425884e52be605bc1a48a6701e63c14279802710a205540ea804d07824e4ca7b81f5867a15220d3c419090105e60f5920301c607d40bc865d034e362411a41a789621ae40bc865d085e07d49538c9b03d6169446586a102a61aa42f9905c82f310bc0fa92a7240603cc07b985b28c605e418a809f0b4a054c0d3822b0b6d069ea31842f03ea4a9c2d28153240603cc18a809f09621ae40f584270d5257e40718c9b30b6166438285370eaa137c44388890062180c3bb8791034e1c9c0638561186d166635486a123c61c242c380c712aa47843e785710b7e1d1c95e893688d73cac0ce9052846b180c58f42238dae11aa0fac4b1085e57e40fa920301e60c54a31866f1936616c2e381db09be047408f86050bc6179401685990c52088c22481b108121a82111c02d0c5200c435c866f01c6111c1e282230956166c278853b0cae040411a91110bd2158c3fe97bb2db517a65f68bdf28062fba111c6b90bda17d4239833f0ffa17a411182311e11088e34e96db0ab633541118c288c5314f46fc859a8c0b57e4a3194b3285602ba301c7e911121e4406385868bfb5eec71e42238d0e47620f5c1eb0446169601685998b56480c07980f70b8e076cafc84eb09be166c25588eb0bfa17d43878930844712c40f5920301c6088c26f8603006216642d28605280631a2302c5bf26391696afc8ada844707ac64d84b115d507ae30186050c7257e425881eb18b2159c62a85630c5107ae30186050c7257e425881eb0a9e159c6268c6d18c20e34b9187090cba5e320f5c4b12bf207ac1118c4c83d712c457284df096210742758ae315be07ac2df972301c6169444381f315d61ddc09d86df0ac61c2447246058c06181431cc4df0061181630284b12bf22b6c1c68ae32e46156c38488870eee1cac32e8ade8af30e542bc46298962311c38486b9003649dc62a833d0cba49a2302c4b115b9180e26f860309622b82301c81909622b6c2588ae3084628ba2eac56b069116962d28885257a17522d2c41d10ea16922eacd5309622b846a995f9083a120458145a588021664bce8b288b3312c457145878b32128c2d285871526171c2fc8ac9115e2b5c202985b02b617544fe86e72bf22b1c211870919921ca43ab97710fbd17e62ea89fd0b3210741fe839915aa10ec3f792af10ea2b3a2eac5871526518c564884d1586128c40c8ac70846120456a45a5894617942518c310b320c1c2c38a9309462b44afc856b158e27f40a987090dd604e4831973f20c1166656785991592107456a86a710ea222442c96ef1595167e2b387a28b332b142c38a930946480c07185c703b657e456384230b322b442d584eb005a2b542cd84a111ea2b3a2ccc587152657e4563946313fa10bc2cc86d68af31c2421186e5108e2f642bc88608b33128c3ae8ad7263a16fc567458795aa2b2c32e838b159d158637386e518311496b6e85a528b5143e674838689b7143c26d83190aa50d360fd831903d909fe251822103d90666a9595d92a5a530c0cc42338bd65c7a0d1c7db034635ac74b41a3834635a47fc4117959a1a1459840d796d22d7c3428ba280e72b549cc8b2e80cb038c0ed81df03ba0194000868101ae034c69c802700e601a408b9627061a08cc4df94bd08aa15842cf92b5069908ce21683f305de534c18680010d0216642c384d32c32)))) (q (q (ReplayFast.packedGroup 6 0x46c36d82618fc604920f2c2a5007210b401682612bd609e40f296de84f3008401682612bd610b401c82a50d865284205809504f2034c70283f90db6179414181cf06de2fca141cf15125254441634279854a5c64b8d97a50bca073a130c42d00720a9436194a1012a31ac1e296670602456c0a893f501aa24ccb6f971b0062133c081932e812b00842f2809529420a9420585ab085a31ac25880390b8a13ac26f92110a3e1474198895328de35dc49f8437077e4d0a10fc55f29420a9420582611fda23ea0f2c09d02363e7a076d4ed112502562d5809507e600842ee83f5055a0aac26f84ab26c502562d58021085a31ac2588039012a137c2f285dd005a03b401881e529a6087c0928325023e027c18182ed05e60a1c1419301033611dc3be822c843f16ac96085f912a651bc21b41e580621dd4092971b01f217e2076c021005a17742f28039085a57ac0768775039e075cb8d844701a603e41fc83030ecd03b61df8bd0812b137c216809501da03e4192812281db0254216803901da12c49a180210bca177418195748317199445581ad1e9903b60a1814927ea54c4b8c4095885a31ac01c80473012037c07a96032e32534c98093030df61ef2010c039085a55e4057844f07be03b41df84df031602540a1814927ea5c64c048020812b55e42168c6b015e113c07684df03161a741df866f0dae49740e283df09624e0cbd280950606227c11681c39156161a0c5c0af085a113c07684df07be0efc36b8c6b096200e4169821f2e36070c0df80f9060619bc0c5889f045a09e435090170b8a179c2c0867f2fde1bb40f242798b5652c4a9a418b9862062a10fc0af085a113c07683df077e00e43ba81af8ad6073a0c5c6c308e503b626f8039085a088c22783df015e03b4141811f05d903b6216844f07be00e41119151060655e4635818b04f20f8c1f086d7015e12c418c942d030a30c400e86a101be048c076889f043d03b6618828527f61decc2c869d006208b42f981af1a2a03b218cc03104f222ca181d35326a9062e26f818b186211d20c5cc31007210b4111809f009609e4258942d09be00c4abc8c6b0d3a0adc09186d7281e4ddc9c994bb28721d4c10f878d09260c0c0c8818b20150c0e835819d1ff909e621686d71862054a08bd399022d092637386eb167d087e2f9822d202d033e0c88e908073033c01c82b683cf054c7c8414596aa300c0a28c0881f71b9c3758d028073033c26f9543085a033c635824901f600e4a50821f006211241ee81e715820dec3ee421fa9421a741d08b310b0e4e648cd403981f610b40678c6b07662b0407d83b500620e0421680cf18d612c401c87050cbe2aa49e088870eee1cac2b18b2681f7033c26f80fa839b0bb410f82f081f710b407d824b0766562ca3483df1856574c1819301274225a207dc039085a03ec20582a529421f141b5855f05de4c040e640fb84921b9c06784b100721c1413c839f0fa24e8c43992af01f509e606780390e0a12c4124827901f74f0497980fa84f31b9c2028885110e4af43bb95af0e7255545dd4249aa8610b40678c6b15fa033c25880390e0a550c54b93c111164ac41248aaf04960eccac5946907be056c9d38c2a8493550c06784b1152e2bec32f82492942161c342827911d90926aa18afb0cbe00e438280cf09622a5c9e088870eee0e041da872b1402158c57841e782ea3dca067c0cf02be1d62067c0cf0eb2550c1cb834d0b0d033e2728ed2807300e401b80cf04b100e615b8039076619bc067842d18d60ed4aa1863904922c9c560856703cd09262168c6b0cde1a8457e842d18d609242588b3f06321bac11691048633158c2168c6b04922cfc375926b0bca4a22124c65d1975071e2d7803682bf1cd4bad40cf80720ed406784df0062057ca9b82b70bca12c41d983812a86071c0f38a9d15e22c7c6b78b1c83cf197c2b191c2838f2abc55a8ab70dce19742b186830b5217420afc0cf096200e41d983b50702550c2189579089e161c1fd83df038e08dca07804d02be010caec952d047217ac98082b709be0cfc177868500620da44be86ac838f071c57d8aaf140241946188af6838f1cd43738c3102a61a8426f906122b200c4110860e819f00e436e954307660e5c1a695790b0d00e6aa1843100721a6493c94a107ba0f7c2068379038e1cfc0ad80e30b0e033c0f3834d072d079e15b81e7152e031457a41e78e720c6443981e71521033e57e80cf168903ee5a8831916c1033e06786a7018a2d5c1cf919c819f30dc3678c00818b4e4496540398862550c93c83dd081a102c1bb837904960bac0af80c5019e137c19b8397049203ec01c4249869e0e74298855d15f61a1486490a9263609221cec39d215608842c3434f8aa65dfc2d040398072136cc2581ec866f0d3c0b3885102450316aa1843124f20f741bb82eb0816092c0af840d07f61a8c34e84e10f92031497d87c6818b1a8c93c83dd07f61034205843106ee0bac27087c92a86092c0af80c5066e161a3e4c43106ee092c3e486898d121f445e18bf88fa31a143418bba8d132cbc5e0868918111f26258843106ee092c3e48b2f181228dc5aa47c9896210c41bb824b152233e444292bd158256bc55b47c7a33644a413a91ce8f8b10c4ac8434b85020d2a3dec79512191ec631d94768f5b06740c890028f47) (q (ReplayFast.packedGroup 6 0xddc2f585f70e0206c2047c5ab09d624fc047851e800b00149af9503096e5c5a1bbc413008608f41bb87410dfe0b3449f8375025223f21bbc28903610a36146866e86ab01641a7ce4321d90cf62bb8058866f0cdc1d483a50726295a19bc6f91d890c9670e8e1e8113022402c4303850207ea179c7fd00b10b7617994f3070d0b6e2328058853302ec6e042438ac60162116c4230531069e21181a683ff5ebc0d141b389d6522a0d3c3950e12211caef88630ae214120d1c1a72512068c94b41a7834e1c4438e927c834f4a2c389926e83471c5c93d418d824a00c20bcc7db0346064c0c641098b16179a06dc303136a212a02cc46900b22c9c0bc822d153a04243ae8b0f164a170c06d8af107fa0e6c67b92e281b7036c0bc8a9d08d2016459381090852170c3ae8b0f045a069c580838f0e12433cadc85d3067a221c44683cd07fe1f843ea8355159618f412096811569069e06d8179153a11a402c8b27021210a42e18b250eba2c3c11683b1034e31c456f92d11a421aa4b738889079e0ffc4cb879105b62b2c0518a26834f11a402c8b2702122c943ae8b0f02f208b455a866f074a606a06dc179153a2c9450380db2bca1fba06dc179153a11a402c8b2702122c94116875d161e0e9c06d8adf027a2c0421483f10c7a07fa084c109161e11a402c8b270366337c66e8179045a069a0d9c179153a0164593846902122c3c21485c30b5e335c0ec822d0e5e2c0438485c50b6630c486785e7140e1d6c59085370a56153c9cb815d036641a46ba859b0f5213dc27f84a10af904260bc8a9d045a11a402c8b270b5e090c0848b01027a55b4503424382f208b42348059164e16bcab681a7986217cc939410982f208b408490e108d20164593839910620ec41d786df1642281c55a855b0eae2c92084c179153a08b41c783a507362c0455a8af118e204220bcc46900b22c9c64d8b0f02f220645808417109a12020bcc46900b22c9c3a38c9b161e281c34f8b251bd21fbc9579723163d04263578ade811b540cc06405980b202344cb8a9d045a2c940848b1e811b02345878469056e0234587846909be2c7402c8a9d045a579443995c71596046c56f8981163d01660468b0f034e05e402c41a7811a2c3c23495f91602518c503985b02b6153c2b38579164105e62348179056d016623485c500b2138a046c73508d210e45b781a7132e0234116869f2bf257cc2b5884d2be22c0420e8b1f01c6242c56f83e529e61fa42758acb110a223459082dd257a1f542d3978f04865af421d8af1156a1b7c1c094ee811b0d3c046833716020c9454e873516de10d4af88a07071a174c2df8b1e869f0ddc56f408d811a0cde1928a9d034e265c39a8b6f08d22064503837715be0cdc58f8ab50b7e0e8c27a85d30fe21c1495e834e86ef1b8458f434f88d20c9454e8181127e1334590433788d22064503818108662dbc21c824b163e515c2df83a715e2174c3c787050ace5e02192c1a72fc61fbc95b833683ff2bc46388ab4834f069c58084692bf22a7411685c5064a281c20e873516de0e9c49385a503fd0c9623481a71602206454e8b25160220641168324834f2c9439a8b6f08d2069c1168a9d2d0a354cab34337932e4cdc58f43258836239cab3432183f2262a18cc47713ee11d2104c7a70c56082428b84a508ed0c0e23e884b0912123c8d442f3821a128c172845481db102cb9994af0c3a03b2172c2d5006e1d7c2058c3f041a102c76b82a1015e0eecba581ed262615bc2e19785072d0b56bb28402855b1024a2842ab830e3e1c7c58f891f1a07142b28f8081f703ec57d42838b5212d4aac8d5284fb4e541c34279a66e0e1a130c20505420e1c20087f8843f0a84121820c83cf07b41fe820483cb5b1c1c3418589ae4cdc1c241358e120a82097c38729e6161a07bc865195e1e9a05ec0bd07f1035e2e480f72d81020e041840281a7121c6d44095806e336a010c095004200e421680d3012e10b41f683df0556112442884f30269034e0518774804300842f28021005a025425880390b8a178c08f80c511b25bfc035801d03ba0612062d4ad090d025608d8095004210b463584b10072048c26f85e3056e17942ee80e301a603d407c869d005a031433780d7025e57ac01881e526aa2e14475945f2f5e5b6c4ac856304590796018802d01c606140928321065a4e0c17287fd045a35542f44185830a18a4c08412f8cde00b41e281e5039e35cc09794c7302e1ff411697ef0bd104be337869d046a04ba0f2c6a10cde1a7492e9383025e1ff45c285272db644440b586891e66126c93f412f845a2a7445592b5184d035e2169731089204cc1ef81d70b720c0c9c187fd045a506c2f440c5805a1a7407194d30d4204bc09981d502b618a42ff80d70b8624b406292b1111620ba099c1e7006104bea69842d088e0efc0188153024a06149a293c50195046e2168c6b08160a94a5081e502360b1c13e84df05aa0bba08dc02d085a00e4635802108160794a6994a1077e02540a980d50266046c2f78681000200c415283f90db65de400b812f043e1a040008021024a176c2f08da4826752840f283bf01aa00c4068809529a6054c152840b004212c401c842d05923564144827d05de0bb433d80d301f24fd41fc93450266098208dc03109621a0434b80010e6618c433b93c523b6) (ReplayFast.packedGroup 6 0x417a09dc05901ee1cec90b40db838e104c01b801b0bca1d342ec84df003a03cc090811f023601649e681ef07ce10cc0e082c708a2539c1be8f8f0306083a06bc0410275006e00e801b0082047c090803709be071c39785c501ae036cb68813b881a02aa06dc041012e06e4144854481af00dc00e81c70b8a179c20984df01e6048483f88c707f6324a00dc037003a104c26f80f3023e048408d80590276066c01880db0ac6035c16286b9003643ec917941f0d19036e01b84df033600c400e841301e6047c090805901b6158c06b40db806e007420984df01e601641628179129e036a162c19b006e00740e385c5023e048426f84130e5e004497088d92dfe1a3c06540d780b2035c9e683e7058e3fb4146877d1e9505e601b84df033600c400e81c70b8a179c090830d023e046c397813300d60b1404f8dab051205e42a1836f06e21e2a162c03709be066c018801d082603cc08f811b00b20ff4337877d10c9066e01b801d0826137c079814f829e01620bcc657026223f20a7c0a30cde036a099c6b9026504ee01b801d0826137c079837482671cdc0cd40f3808a0dea05ad3f505e1014e0eb8f9100610076029803709be071c209872f0b8a00742f2856b0ace4cc43a680310d021a3c00080cb04aa1dec0bc87b702a2034405a82c707ce118200ec0370b8a014c26f81c708261cbc00e84eb0276195c19a86f72422029483382c5260d029602c854326221ff200ec1c7006e104c26f87890b8a016439780a5003a005c0658e2d0bda17d447586670ff9029601b85c5038e179c029811b08261cbc09980f303ae075405280b502e63724523855f1cca048a099c053006e137c209803102663e440a880d1009a0f643a08e1a814b00dc2e281c70bce104c26f878900a6046c02c80f303ae075405a853b02ae291c3fe8dab0cdd014e08d803700b2137c0e384130e5e02943a8874d0d021a3c34985dd0bca000412a859b062a1e2409684f11b1e014c079814f039e14ec0b987fd042e19bc091828b07ba47fa0a7c059016a055c1de832d0cde1ff4242846880a7179426f812d0bba0164018805302a20b3406880b5058e0f9c0f8853b0539014e02c81250a761ff437e866f274219240a7828b06fe048c163805300e223f21bfc0cd01a2047410e82f10e7504b6096813107d90c5601b8413038e02943a884df0d261ef2166c32d2a350aa614e8058829f053c0d5873d0629053e9278f23091a48ba052c0370b8a029205ac04d073e0c6a052c0a5066a0aa437b80b5006e137c0e384130e5e195c908851f029e1a043478741000254d42cd84ab001a43fa0a7c0a5038e02d419a82a9006e137c209872f0cae484428f86f700b213a416682c90516033406887fd029e17d424280cb004d053e9aa8017086e053c456946e866b00dc26f81c708261cbc349862d26620b242ee8656855300dc2e281c7006e137c05280b50e5e195c154859b0bce00dc26f84130e820b3416480cd065e541425542a9806e137c0e3872f0cae104c3c4805907d2157c18680010d020b2497c8cc505161bfcb0f86d12a29029601b84df0e5e16242c88595014a145c4b640a5814a0aa401b81c70da602d402c87fd07ee4c4449886fe814b0aa40e38413066a1b4c08d872f287213ac37f837f01490fb60e7818c86ff071c1fb8a50814b50e41e080a5260e0f9c2ca859128be14ec1bf42a9806e071c20983350da616542c480b50236016426f872f0dee246c1918331065e1bd416482cb07ce0a9415382a9023a251c9e683ed0cde1ff424280cb0b6d0fb635c83bd0062049429d86fd0e7624141b1c19d03423c8a19ac589016a00dc0e382c58e82179a05ac11b006e016426f81c708261cbc2f285d9275e4cc4340868f0d26000412a8509273a02d437f832b1b1e0a9419782c7023a52b41f883bd08b1095626084ab0176048a05ac1c7082600dc2f293310d02000434984df275e176408d80590e5e1ae412a83e7054e4b9c32b80b5273a14b4091832b03e2042c03a856b00620b1419a87ad1e6d0cd634a8eba858b00c439d85ba84ab071c20980370bca4cc434080010d1e137c2ec811b0e5e15ac065833501a2047426082c5042e216c2cd939d0ef6373c03e8dfd1b1e0d8c12a83230d150cd60e38413006e1794998868100021a3c2ec84df0e5e0b1c091832f1bfa22442cd411b806e137c0e38413297a01741f18c6b0d260f9c90884510236034426082c50b6631ac1f483e50eba52d402e875d00b21cbc2ec859b0a124e74bf986ff1b9e0cd422c411b882600dc02e83e318d60f9c228842b02361d7464d84df058e048c19783ed00c6538c1df8031029e592c09285d90ace37f4afb973f0a9911460908451058d120632e805888d3085c8ff4465abee4d5222ac66f051a027c04c82c7019623f2214cae90b9a2a9a206c1532fe6195c7c743fd866e0e8c008872887f70c340e384130e5e0074277874487e31a4c209801114ba1a2cc33972087db007400b810a87c700dc3ae80ae873f03441cf43dd84560e7e9b08062873b0ea41d38bea86f74fa433a847686f300dc16a4377838e16bc16a42898b2213cc8578026811f010c037955d290617142f2808f081e08a405480ab09be535c013860511fa12a42c882cd120e1d040d8408f890e17ac021823d051217dc2e2806f290655741868005011e))) (q (ReplayFast.packedGroup 6 0x57742f58dbd01b6027402a811f0c0a0c5cb86861304760ff206dc1cb006619bc20b943900de2e140f0838125a6445c15580c501b5105e1d590f121ee0dc487344139b1e0b2a06dd70d2756036c4d943fda75622ac5da43ef808a0c621d5c3ab06fe0f6487143aba1de0dd487241e7aada02662c08e152aba2f8202fcb330f262ce2019c1e70066017c04c83ab1332257c4cf409995422a9c04c8a9a8757017c0fe8b1312be2c6204cc41d0131017e02f8a9085132c5455181fd133503960728179873e2a8a072c39f133607f458a40d388960d3c02fc98d03fa2aca01dc5ab075500ce019803b0236071404e83190b8a025c0f381bf0396047c9ad8b852aba0c5caee8e151b7a034c0be80e5235a0f648e840338076046c0e2809d063217140bc81bf039615142c884f3024219bc428805f04f20a242408afb166e2afc0198ae885130d3c2408bea82f3535c0e58097076206fc01d811b038a027418c85c502f2061c090811f129e034caae911b0a8a238c14483ee81a7072c0df811b023e048401d81c5013a0c640c395dd01a618142f583ef8c2608ec1fe86910b0e3ec415c81e3210905e61d88097013a00ec0f3811b037e072c0e285c529ae21440ef8121129e00b40bc83ef2bba1524069860500be2e142f5861301ca08ec0be8b5d2256476415c8f5687df55742a288e30b22192c02f80e502fa46ec1bf91d08213160c08440e582fa1ae48e3405fa7ea181a01dc11b09be00ea02ac4df023500ee0e5811b03ce06fc0e2803b01ca171433792d300be00b40fe8b1915660fc41f7954702f201521c2c34f0413120455f40e583ce072c08d92d301ca00ec0df81c50cde00b422583ef02f22a8c1cf8f6f02223f6a0bcc5c5041255d2072c1e7131500ee0f3803b131600ec01f811b037e072c2e2894f2d06017e0bc899f133612041cf9546807700ec0fe8ab3007e06fc0e581c5129e53442639683069e182caa38055873e2c5201dc03f0396079c0df81c5030e0e144a784c72d0602a4c348055089648ac823909b1fb6460c01d8127042a2a84072876d0f2e017a1c2c1e7037e072c0e294d1098e0e7c3058aa284f346a48db83712385082e8d3837f2349079e0df811b030b0614a229683037e046c0c285c703e210d4b8a9444830b047ca22411b823657e413c84d7076a13441d88413080623fc0f381cb070a061496980e904163e2a13cc11b076a104c20195f911fe081431e87ef256e09e2209c397006e046c1da83b1039607143b1834f006e105c8eb972d0825105e3b2839f08bd104e29184eb290a528a206d15f06e245721fed0772152078c08f8f968237046c1fe8204823707ec1dd82e529860e5c08d865f129e449a1fec2a1082e10e41c0837904c2096213cc2790add0feeaae890680b3127c02c43f7893a01621fac49700b10fc6330805887bb126402c43d9892a0162043c08700b102060408058873f155c02c439d892601621ccc49100b10dfe247805886fb123402c4375891601621b8c48900b10dbe24d8058869f198c02c413b8ad204ea1a4c7ad0f450cde1cd8598866b0fd432b419984ca0662190c2650be109461de8250862b0e0c50242cd86ee598a162d50b0bf90a9e132858e853b0de4bea406180c21ec2140c621277509fe1cc837883d707ac140426d86ee5fea12bc40704d908d60688a468433005c48a42098b56171449f84eb2582194428f935500160822107c059053a4ddc11a41c7841a15bc60a83868383156402c419ba66231443a44179880615b42d6802d133e01644cc84eb0cba05e410c81431c5a12dc41341798ada00b409d870509d601642e081731bf641fcaba81d508fa194419f838102f2231c36f87b90e4e551c430881d03365c5c25084d903c63a8424b90948337384c24b8d2682f312dc28c94791a8104ee2758437286a05a410c4133908a10240a583bb07ca0d22041c403010621149c2411b84fe0e5a07bc06911a503ce33e859a81b7036c8b28b4881b7039c0748bc881af17143b9409f8d4e2fea042c08500b1026632f80c8803b12ecb8b401ba7c60c844ca401188261cbc01b81c709be046c00e8121023e004403780c5090e17142fa80cb0036179c04782cb0b6a0b1c3a083e7054e195c47e93cd0132214429d804114420f240998030803700dc00e8011090e17ac2fb806f02420c3426f81c708261cbc2f2852f0ad6159c3a692e70dfe5b847c780aa802300dc00d856b0826071c01b801b0bca1d342ec801d0242137c39780110a2a5b4406b4011806e006c2b3872f0826071c01b84df003a048400d85d90bca1d34998868f08aa00c406d80f30236016409d801101ee027c1c088b10cba0e7207bc0310d72441c39d91d0813f137c2ec80cb024211542f2805901ee114415380990d6e0d3a04cc09f0132009a07bc05911621adc07b4011806e137c0e3841300361794998868f0bb21cbc09d80cb003a04843a684550062036c08f811b00b20a9400884511f1e5bfc19b80f70d6e066a09dc72f0826071c01b84df003a048400d85d90bca1d34998868f08aa1a4c08f813b054a0b1c12b93ff05e104ee00d8179006e137c01880db038e104c2f2874d023604ea0cdc0590e0603da0bcc413038e00dc2f2874d0bb2007408d84df0e5e11441e482a725ce027c04c93bc82771ae409d81790e7643420bcd10b033e) (q (ReplayFast.packedGroup 6 0x15bc04181ed2bd604f426e408380720a84bb2840301de0834012856f085a00dc12c808302365d1a077c039054203bc0f682f90106161c20f81850b4615bcb6787a104f9061607780392eca100c01b8259045a518c26e40ef81de15bc04185872eca100c01b8259023600e415082e3070d03be1698039054210bc95383971a5a2722041d765080600dc12c80390542102c17284dd072a020c21780252e9611241c3820d026a08b414e955308420e5c443815b28c1020e01c82a105ca137409e856e80730de4041820d00720b52041c4c903320e5cafc808304b207ec37380ef0486358a077c86110c6207495e856f0efe0e1c0778184833310ac1d984cd2bf210ac0cc92a703d9066614f81fb04b21a142b784250b460aec3e78bf1070d020eafc825903f615bc2d183410872137417283b50b0e1a1404182650332043401c9509014608340f68425053e095c15d919b1dc642fc3e7869d1222084407187ab28220b6415186a527350666afc825903f60b942c38685023615bc287840281070964afc81fb05ca161c3428397033210ac041834c83330b942c383b5007254240cc822103d9133697885868993550c0f644c187b20dc492a41a78ab6069a25ac2a102ba15ba258d1b323820df477a437386e606c2254c54f09021caa251c63909b90ca621682a508164fdc4498cfd00ca5e6497082c706524fe2126c03108a6128cabc9649142228c430084a9049a2622254c40109524a8450e44a999f222343ea97e289471ae408386351f26261c7468ff0893f12dc28c449d8cca0e645dc449b9dd210161be91a684f309e4105c20b06ea0f648da422184420d2a116c135070e0a840f686e70b7e10141164499870e23c4106413182625bfa24bc3f506de3da224acf2f07b23c42249cf0d07b23caa248c3d91d61123e2478fcd1faa0dd47ed448f891e3f2c1ec8fd6891f0dc41bf8fce891b3c9c797837f1e39122e75983711d611226011803f2cfd11a6234871b0e263f12234cff30e423f1a230cf3d1e7e0f647a0445ba23606c222cd0cf188a1c6c38c90f688ab4efc0ab41fd963207f45534213816e084a161c2c31d623adc1ba8eb288a32a840fe8b1288270ef401143eb8b8e076c2b595f102de57ccb8a977307b60f9c1f58413077a0a640ab81cf12ae27ca14cc5ab09d655d414c859a882757c41f583e72be605bc2b585c72f0e0bdc0ea8027082602ec7c780990c1a2292161c2c321ce0df487842c3873a0f7487142478c8e4d5400b80150426517ca8884c900620ef43374213897612aa00ec34b042600743378265051e0a1422a824707320fd48df845122be469430f863f29fa58648e08f5123761ee42fa845923722ee430a82250ce60b0c3d787070ed5091e1cf8ed11dce3bcc42487131dca3bd4778862129fa58643dc8e6b1dde17d41238eed08b31314a4342478c82019c1098615044a19cc3d782a311e61c1c12344558696084c322933908aa3b447738eed00ce19041b886151dca53f4b0c8e6b1dde089433987af054623cc12386cb06821c3a22bc06308ed1156322839907ea50848d24451a37a1c4c8df401d8cde191c1a58265051e0a1400e8ed128f23b9401e861b29ee39d433385ed0c3a187c7768ef106c24f5c7774361842618ec03086730f761f0c22b94c0803b0a141fa801d28f2457200ec26508aa0fd432382430696084ca3c94f71f52199c2f6861d003a3d3c9eb8450803b191c3dc91af0e2646c4333861d235617bca7b8dd3050a0e7c121801d08b200c41b084bb0a72363222ccfa904ca0ef41db8855235a0bc431d806105ae19cc3e184571881007629f86470f7200b4678801d00620efca2f88c708b50076016801c88ab0fd4a3c91b288a300ac3c1878126ba0a8c112806123b10d2e1a5912507fa3b0c1b7839907ea449c89194792241104e05993df1bde04121fec34b224a0ff4891837f224e104c4a7911e88270d2c89283fd22460dfc893837122421884988871b225d101e2e2971687f701141fd43fd890e0d2c89286470ca2449c38b912e87f711dc2f5848680e3041c082807130b50d2e1a5913107df139427343d58d0a161a1a5c5e52261072e0c8910683530fc40e541978352173c75d819720e50c361d4866f069e022477e401f85f6103c18682a50602536c218801f058d0aae21b93548397022479541bf89021b220c2c5730ae25d0a0a2c037069607ea08dc4070b0d008e01983bb038a046c0df985b076a072c1c085b30556051457b8a9715fa2bb41cf86e50045051608d80330cde05140c283f10b660eec0e281cb037e0aac350985b076a0e041ea86eb073e49aa1eacb0715462cfc2e1978a855716ac96084eb0b1a24fa0c2c145037e046c01985b307760714c2d83b5070206142408a910b86549455841858dbe4b040b54145957e072c0df811b00660eec0a285c507f60d3c019811b077616cc33784eb0d4203ec8e9414595f616cc2e2866f30b655d42a486a101f61c140a2834f24d60e7c59e40558902267a019c11b037e061433780550066112c86340db9c2a55b202ac66f0236171401981bf039607141c080992ada036c02283ef179e015426394bf30d241fc6fd84792a0613c42f582ab08261d82155c8ab27562ef45db83d51361036e0e581bf0236026433785c50066071420b806f29a255745c29439090e) (ReplayFast.packedGroup 6 0x24123806101d6090410c406181d6043427380090bca000c31186210c3e17ac304826528122db40cb80610f764d741ae839107fa0a7c1cd8227007a565a1c8c241071b000c2f5901486bb121c83341978712121ca7c81d5032d03ae08684e70012179412084e30006188430e861f0bd64f440458359048e03ac00a9355050a230c1ae8389a37646b41b891c686bb0b5c9a740eb8c3a188408680030482022c1ac861f00ba03aa0cbc19706b90e1e7468a1086c339f47ef83f51fa103ae08680030c46188430e861f0cb217ac1488487050a0a7c46180eb06c21124ac583e7082a446c16480c90bfe1a1422188dc86c3043420584092c86443c1b08f59022243321b0c7210cca15821acc5ad048a01c2004c241021a139c27185ad0006188430e93d106b200241228dc500e1091605d80b309a500262f58359067e4f4408684e70c3a187ca55821509c612b400186230c421824132824523d20c4c1028f031e6e3c447678f1d0ce600f430c87af0f6a0a8c47988030012529a189c3fd00d247048d991a306260dc401e822705c61ed4a3988030c2e40ba122c07f010208141228341a48e0df4931424580b6182412291f5228248a430c87af0546024ca2692490682446a122c05b042a0df493091fb228e18ec33986190f5e1ed4151876b10060914004c46d0dc600221acd3d10c3a187c00186230c421824132838707120d8479b8f391e6a3c441ac8ece86c30204089910d221644241b090b0871339fc7e48fe51fa63fd41be87151fb214cc7fb4387a7a2187430f86230c4218241fe83799f72477c8d991e923ca0d6601e836086af3bec8f7837d23ed0d1e1a3839907ea48a21a3cf1d06e23c4217cc2f91e1e0dc478d430386fa494a17cc39907ea489a150d23124a20df4792429fa32646541b89196850b3eb47d483711f55091e90181f310be1d8210cd3d10ec2217c1ed92da811710b422493d125b5019e01884df12ed00be0f18aa2803b019c241400380060a3c311801d0c420be42f6861f0c3a17ac9aa91cd051e007417c94f921020d2c774802f29ee0a148b0805b1bba469c8e48ddb04ca0864463829f218a1614a228aa303224aec71d808b23961e0c123935d0cca11fa10cc4e7006e1da41df83b90b6208642914003869a0c0c1a3940929ee0a8400191e485b352ac16c84e6869b17941f74347a9ee0a149e882f086070a3c31083030bca12c2181c28f0c42139c27284b085f3007424d91b485cb0df48da42a1850a0a3c2f682e50bca00b42f685eb26aa0be400a84df09560a8217ccef50a6a51142b58fb9211243440c8863485cb4f5c17842e38ec2473216ec5e3121d0b6601b85e529550aee12186e727b50a866fa8dce853f3eb484081e321890a762f2841685070f8442f427d821e1464130c5eb022e00549aa425985e64fa4106425795f61a1c64640bf87620bec05f860707ce0f7c54281b909d90946917922507323c32116ca810e4908863ad87412a91087e24b83f5247245e47e78061279600aa106c20d043e0dfc1ce8f20843f3c5c1b7924c84231714293867f17c10836794926707324952103cebf21da0df487a42059e6a497c1be924283ff49c492d83991e6107ee0f68f211e160f6479441ed83da48b41b7923683db0f741fa9266817b02f42cd41e983d23c5c79083711e1507a60f4922d0732488a0f4c3f506fa49320f2c4c1246d076619981b0814b446c29e85410149071e37281a6836b0c540a98c8f207106861c795ac83330664559839115fd06661d1838d1561045e2f6846f095501ce03981170b0d033e35680cf033a062475140cf819e40020c2c3ff0b0d057e09c8a96828b179478f81a11d6d04d675a837f1d6504ce75b84911d6904be9f189948237007c2ef80ef803e16b404c80310486178c8e64099803e15ac0ba83b10132075201cc57f0b0200e206ad35b03fe4d52060c37d1e0500e69f38542803f00e416a803701de161c097840f01aa046c12c820503f6030420c801f04a208a4c389361038d007e01b801f07a104be01c820503da0e6c0fd803905aa00dc1c3820504b210044b740d58072081416a803704b20a8408d856f071e106c13040c1870e0b5401b825901de161c01c820501820354141846682370c0c16a40ef870e00e4102837904b232540fd4083810a06d201cc03907020fbc05740398236100c041856f01de083401c812f080603bcba58499068e4ff42334039807204d408d840301de08341cb821f03c9046e041856f085e03bc1068039054200dc0a283870d6216fc09a954f110e1f8408d82e509ba08b49538397271e056c210411b80720a84aa788890f2203bc106858702360a7c9e78397254e07b410385752bc5020e01c82a101060be40f6837904b20f342e181e101de0834aa78885257a31fc22f815f0806061425a84dd05ca15a4099418580720a84077820d0b86020c17c81ed2a9e222c95888870fc204d44a08359125a0e5c16b83b9061d057e44592b111121e441eb841f01ce5a1c0f4408383c203bc106808302be096401b82dd0805057e2e181d903c200e415080ef041a107c09a954f110a221c3f08357096a1374172858702360e22077c15f01de21cc95780390542554c1c3415f86f20962077c0ef02be161a077c735085a07ec39c842703d9020e01c82a12eca100c077820d004a))))) (q (q (q (ReplayFast.packedGroup 6 0x974b46803f02ae24941db8488859b007c2b58175039e22b43f6866f28665e94afb81cda6aa0bca080c01f023600cc2b585c50b5e138c3a0817509d624fcaba86ef0de61c34c3f955d287204040ea84a510e20d9c0e686b88067007c2b585c5023605d426f8033127e55d415ec3410e1a61fcaae827ba6aa048c02ec76100226022019c01f09be046c4b6825d0d421d7400f856b0b8a137c4b6825d0d4216bc08d874302ea09ec00895cd2bee1ee4a82802d01961acc3a0881900660bcca1c833f05e2017415e91110e950af61799439057a395c1b0405d85e650e40fd96db00ba1aa4249836f07ea46a202ec48100ba091c8888bc880bb2f1402e9327181500ce0ba827b013a00cc0ab892484bb007c2b5817506ae1fb20e4d0c51d5a0fd4860411b803e30c408d83b1068e1a8208dc11b0ad6517208dc56b02ea079a05fc11b2ada05d4a6b856b0b8a0ec483a85450b22164c4928147017e152438589a90392028c271825d2a121d8212ec62504d9072617d984503921d841368d8f059902fe1d882fb04ba3dcc2ce80272c8a238405f435782ea15ac4d483b120ea1ee413c42bb87420aea0b3c42b076a05d40b3892503aa01049b743478b5e55b21a0c5670b8a05d41da98492abe50d2189c0030cdd0c462b581e6860718b47f442f981123ab2172d1c106ea46ca151c2a51c0a0bb2060d1fb018247d2143d02706e2409202cc50100b1095e1a3923506063c9a0acc5e502b103ce05e80f2848f5c8c35392fc83d700940f58bcc84833b9477383751dd507961cc837f06e23ab486394a32181065e2d5856721bd062e33780030ccd04261a69242815743a4880837521e5023e24385eb024201bc0219521047a02ac04794d70ad60424302415982b213040f2837f24450566916926706ea4932058d245012b49841be8f3681033f8c38a8fe080bb095c609403786220ff2004c2b90b0d000e0048081050e025401b85eb090e000c31186210c3a187c304826527a2100ca5584e3095a02bc1fe91e906260de48b5403da36647041b891cc806f002404a840309c617ac0408487050e000c31186210c3a187c2f2803702b2100c045803d27a2299420189bb2f620e7c46389c0806f002404a84030bca138c4cf80370bd6020424382870006188430e861f0d0a02c40c5805d011600f49e897b1139d062e20185e5050e056620193d1043214441c440b1933e100c1cf88c727a223dc1c44095812a0204090912d006e000c05883e30ebe0f8c26f8072816302540408121225a028c00186230c3a16f426f85e5031502560408121023e00dc00486230c42182413291b307fa3d747dc84af057202c201bc61d0c42000c0048081050e17ac243803702b2025405785e501164f44288927124b60dc492040958006187426f80a3015e466c04a803082b3187c30e86210006002404085eb090e00dc0cb94ab0bca05620c5c0310316161a0cbc61d0ec2477a0acd1ab23720dc48e240958bca43240d691c4806f100c01b80a3012a1da42e592128103007c04085e5071a50e431084b0821b19942c340818c420e34a1c8081021a0e641fa91a4821b000c310810d1dee0dc477c410d8c3e1884390819681033ba4a1c808081d7090c030c39f1309016e1218634807b022c1ac402f86823ce2004c6210012016c017803d00c1020620291b480c30184a1c84b080c33b847d38113217900f6017800901d500be02d8009021a138c25684e70006188c310861d0c3e17ac30485e5048e00bc1438487081a4582017c5e504ca01840178fa3216e044c76c402f807a53e446380811daa3b7c7398eab1d3213e4017408187ea3e8408990b4807b179417c803d1f42044c76a40618bca0994a1c8585007a3b941cc91a480b7043427385eb067e016c03080810bca05641728ee882b3043427380810bca016c004828722c10206004808101d70a1c8b540818c4217ac19f84b080c317ac19f80090c4201848bd82870961018602d810d09ce18842f291a680b717ac19f862100b6469430f86210a9e17ac19f805b000601840cb8399010101860048621050e457202dc5eb067e002408684e3095a000c31186210c3e18241328371007a0a1c8b68721230100f61fa854f00b6065a004c10d09ce000c310861f0bd6099400485e501d6018419f803d012747248de8371235d00f630e8621021a138c27385ad048a090430f803d00d20864082403d8bd60cfc08684e30c46188401e809307ea0e6439091ec812717ac19f84ad0c12016c040c7211ded016e1b884f91d8e4ca477c403d8c42043427385e50bd60cfc17c861d09c616b4122862306ae016c7838ec91e2600f430c87af05462104a538e9f05a6593202dc5eb067e043427385dd0bca138c25686230c4217b4040805b022a05647b38e0f2276487c109861905ba1ebc15188410126424c29e923282b317ac19f862306fa450c7b586190f5e1ed4151880327a2185c92790410c760564a72909685f30a8475a8d3f06fa43ba150c48b07ea0e648714061801200b408684e70bca138c2d680030c46188430f85ed0bd609940308fb505f20a847c48e6f07ea3e2a17cc48705090a861508e791a9a3e6c7e68fbf0102016c1be81150c323f5479f87af04260a8ca2f80931fc50a8615083f50e423eea150c7211ced065e17c82a080c3187c30e810d09ce) (q (ReplayFast.packedGroup 6 0xa41e081b0805307ec14a842722221a22010c0990076004404782e303aa00a49aa865100f6011c18d83c108420084031409982e60b8c01497a4812f023c0fd83bb066209b40398761013100a601d82e3005201de21290b9080900a69c1810f22361092008c02900220b8a014c08f0076256c0dd854100f20ef4016943926aa0a542f583d102d214ec9af802903f6122cafb8077047e0034475859b06ee01ca03bc0290456085c013812301760b740d140118076023c0ea83bd00ee17dc2f586510caa043c14a804d047e004437d840500f7055c1e8812d0a8d01de01d9355011e07541de803b002a005c005813f00f60a549af815707a20e5c27582b5080a50dc00883028077023c179935f00760a6c03b93830376124a03bc08f05e64d7c01d829505360edc1718077012e00949a385eb0c1a11ca04bc2f326be0a5418c800d0096048cb1a824f041e100ca37841480fb0f4428b403b807611fc01d808f05e6004403e8259041a0034714804b009e0a9c3ad86271be2048c0eb950f0d3619e449a83c107be0d94177880080fb023c179803b0d0201f40eb80972c7625b4136409780660f0203ec3770e5e4e0ca1990a7009e143424a83e106c2046c2cd80bb016e048a01dc08f05e64d7c01d805303aa043ca1993090bd6083403e86891c420dcc292407d811e07540298129046a0b2a01dc08f05e6053c162839700760d8403e8097000206cc1064097858a0e5c441935f0d020b2c43380cd0c56045c04b82e30a1a146419a83e12421025e34082cb037605c465c83c080fb023c01d836105e6053c1628397088e484427583348077053c01d808f05e60b1420f8589072e096410681490096552411895448077023c179814f058a107c2c4935f0d020b2c6eb811d10ce012c066862b260200ec04b933d037601f4a4781a2829f023c34e8073041902763d381b0812f086c01d408f8146008c04e809706f2053c470812126b650e42438317011e57cc2f582a7124611dc23093c7090e0a9cb6d82a10e9e4742150c3d9054112667d783d91f511186165874b17823ec4230414f86f2126431b814e893302741bc849309d606e401d401f8b3e007a0a2c145003d0d661ac801e80cf019c00f408f811e007a16ec2dd003d0846108801e892f4ccc00f4495a956007a0acc159003d065e0cb801e835f06bc00f42198432007a14ec29d003d079e0f3801e8927612400f44918baa007a01dc03b003d122ea54801e880f101c00f42998532007a1f5c3eb003d01c6038801e8913235c00f437b86f6007a06bc0d7003d0c6618c801e8043008400f44839936007a23fc5b3003d11be335801e88db55b400f446797ee007a22fc65b003d11266c6801e888734fc00f44399a7a007a213c8af003d109649f801e883f54d400f42f785ee007a20cc597003d1056498801e8027004c00f440d983e007a202c8c7003d100e960801e87fb373c00f43fb98d6007a1f7d4bd003d0f8e618801e87bf206400f42b7856e007a1ebd445003d07ce0f9801e87a3171400f43cd8bb2007a1d8c567003d0e8e2b6801e872f16ac00f43918b8e007a1c6c75d003d0de626f801e86db179c00f436b8bc6007a1b3c5df003d0d862ee801e86b716b400f43118cde47e2171c1d1039e028c011409f803e137c17982590eb64c24174800f024a014c091809f2c950b5632c8241073a0f748d242bd857a469c1ee8ee8857b0dbc1ec8ee4854f184c00882b084ab19dc12a42a1803e137c9e383fb23561afc8d64283803e16ac703425d8bd611e212dd1011e9212bc87341cda13606ac83741c9803e17142b3829882cb19340b0d355027f01bc1ad40ef85423ad4877837d21c9036e1b791b681a73a9c75f81931e0502fe03a9356813f0db4498409985c60b148eb83d9236500e60fe899e8067007c01c802d006605d42e2856b0bc6026412e9075124a55d45f08041017e036a04cc0390bc615ac016817503aa22b41d8866f01de02642b581cf0b8a2f8417985911c52229204cc0390ad605d40e781d507620ed404c80ef2f4a04fc456866f0bc6171440c802d26aa17ac38689292bba22947149799062e027c06981c881df15ac0ba803903aa0ed404c83b1027e073c45685c5006613ac49f98490f2a231c386936526aa03bc25b876105060b72077c015005a327c08d9627054e263204cc0390ad605d426f8099127e0af4c2440998ad6137c0ba80ef039e4e0c04c40ef8072178c2b585c5005a00cc0ba825d017e027483a892517c2036e2c888a4813305d404c856b0072137c01981d5039e0bcc1d883b5027e5e9406d409f8d72027c0be91d0813f1ae4aa38165073e444404f8c0281b74d54386876104b6217c0088612807305d401c8099003e15ac61884df2ada036c0f381af270603bc38697a50399026633783b70006058201cc03918620b5201cc1750622007c2b5956d01b606bc0ea803901321c34bd29354862305d4188801e827f0dac09f435786de0fd491f4347892a3c9a1a0c56b003d058608081610ccd0b368fc828123d909761db802282374e0c23b81170a3104063378003262100ce00f803319be0d040804033823600cc3b04101803e15ac0ba86a10fda5a94a198356806700cc00f856b023605d43a0874309c60404166835d04ba0d1cafb848717c10d76022864e868f13cc019801f0ad6) (ReplayFast.packedGroup 6 0x5120cad1c31dd20e748da418f846204ca0a2c36b069a0d843ad82212915017619f94391a3a048a010c34d06c21a043378245028a138c153803b000209549aa82dd00f204fc275802103aa0eec02e418d857a46a48e183f51dd50516122834d031a06540a2818d00620914337834d1af64c2402983ed09c60a9c11a80252a1e063ca0581eb045a085a0cac66f05e6138c153833f26aa05fc1eb414580620914337834d034a06ac78f8145032a3a3c1278ea0835700c40d28191035606740e69047049f4c24179807909c60a9c9aa41a59d6e43dc0d282312612403a11ac34d048a04d433782a7067e048c1748243046a04ca0c6c4e300620914337834d06c21a041538255013e000416e853926aa14ec21b96d1031909161a6866f09c638c4153823f890e09e211cc98f04062b7211ac3dd087108c687b83f521cd04d609a836f073a43ba116c6a91cad085e1b1905320960dbc749418d85c606320fac2a7031507161e8839721bd006e00d964882f30df479140a1a49e09441fa8f1881371ba421592ac812707143538038812304544ba4037807e11f41a0835b004613ac8438493082a00b40d94023807e11f41e88341011e00cc04d80a1084e518c01181f5037205e4048828d064e0cec0458107053e0a140498037042d086e4d0899b1326262c37287092b620e7c1164023877e008a0fac341007e11f4024809b04f1024e0498e3b09fa0a1a050c09b007e11f41a0808f02f2253c02481010cde06e40b780d70142138c6e481f5219e0a7c38d90c483eb062c321847d051207140fa838909aa0a120fac0bb0b0209143b0874104690716228899882f3026c01f847d02f106ce1e88dc90a7a033204dc341008a11e43d38281006600fc23e911b1b5206c201fc341011e00fc050809b006601fc15f81b303ce0efc14084790f4e116a0d9c3d10682023c0d9803f0142026c03f82bf03ce0a0431b95a908f217ac243835b02da00b425b8e2d03ea041c2f795030066071442a82eb1b520a4a0fac027117650240e241e787c613ac27181d9896e11220e2d1bb236e46e486186bf007106ce03f834128c605bcaf88a6703ce0f6c275835d0ec10416461899e80ff01fc01f81b32aba0f441a0808f038a07640fa809b170a00cc050821b06b60db4243823105ee37bcaf983eb0702104c7058105048a57dc3408235162a061421d87f510b206fc59e4235873e38ea118c48704620a2407280392db6120491590470a0249ac3a097ae846311644ac84132bed086e1a0808f09c5076605083d10682023c1df81d11b9214ec01680cd09c5071605083d10436164c2c881f50b020d044528539038a50e40ec8292843706e41e883411b7d07d61a083d109d6122c0dc8db8836701fc0bcc34104f10466240803880ff00fc00186670c8e04041a0828f236a46fc38d9194807f00fc08c821b00460d04035978700de01b4af9803300fe07d420b848f2132492c0f1817880ff19641d5848f00fe06cc1ec9091046a45d20d9d09722fa08c40f1826f169501fe8f683d923ed00fe08c821b00460d040478187047e00fc021804100660bdc0e8807f049e06cc11c91330aca44da127d033206240d4a4183d9206d08e60d986590472149c2a0824f23de1c5c8f9424f8cb2159486b8f61060a263408892d31f7d06ce0d98541062106ce0d991ed290647c20d9c66f23fa06cc906407f8682008c11f804103a200cc0218119043601fc12785270a82520c135826d04b20a0c8c3826715622aec1a284fb24d90a0e13a820884b30a0c13a872322ee09649194283a47a0fdc8bc880f068a0c22136c26d04ea0a0c1ec903f04b2407a141d04f04b24082136d05720460d141338ab084d709ac80c901d07b2406a135d18704da0a0c89e826b227d0a0e1ec84fb22aa0d14583426da2924534135c26f04b30d14558424f8cde0104019811904360d041c292212496410c27d8abb07262c1a11fc341011e02a211cd1ed23ee47e42b290328463232484b421b87a20d04047839709d641fc84380a882330f441a0808f023241fca5f4119aa060a041e88341011e08ac022802300fe08c48a29135215a00cc10d9683015204646e482cf00da41e488a823583c609bc11a42318462118c1e88341011e08ac01182cd21aa011410d9683015237241678fbd00da422c0f1916d02da09ac7af8111134508c614083d10682023c1158045046243c4019821b2d0602a46e482cf1fae01b484c81e322fe099c11ac343169508c639182810682023c115804524961e9c38f92508457011403780a8821b0b2c086421b801a005405442179546328c07489d0836713ec3c341a388ba262a0b8c2cb038505a6b0582ae829f0614b5f408188d202047df40cd86b6077c96e402987a200a205dc3d103160404633409989d6122a03dc4eb07a20a0c33f8ec1131901260c581011cc500a61cb81b280430d040b997a505c50046008834100760f44047803326aa17d4153802102d205bc29d802914c60e5c1f1804900f6048c15a821303be0b7203dc92b100202ec16e4049862e03d449588eb05b900461a0803b011e50e49aa85eb054e004411e82390092013409182b302aa01ea014c16f02d200ec2a08079011e00a4a1c93550bd60a9c008823d0472012409182b300f70a8c031402988ca0f44a1c9355052a17ac153847314c6))) (q (ReplayFast.packedGroup 6 0x4f4406b40b58d72003a055c097001d028e0078379054e4d3204fd4390545025e0008164802b4c04087401180220e6406d40119dce0dfc775400f86f202ac9af80110146017400a800f013e009404b80cb04be444455f4097856e2c6401280a30022017401d837926be047c0228d4703e6025c1bd8293166e2ba45a283811ac9027e051801100ba00ec08184a2801f028c055801100ba005401d84a306f24d7c00080b5001a0114027812305f203bc085800f01f22bec08b88ab114e008434e809f106a09fa08bc2b7184a30d45e08b67030a0a5412585c10a06308a07cc00106f24d7c0e1803b09460de49af80f8801f00040228123001a0054085804f001e00ec251837926be0c045318afb01f31a04010809f106a5062077c0ab016a028c008805d0076128c1bc935f008a0be400a8025157e032e1c8829505361b549a340b586f202ac9af800127d205c200ac379001611d427580b506f2002c23a8397002a11dc08b862b0076128c15b85210196088410b890e819700b48688361023636846ce837f1b3102d61bc800b076211d201dc379068200ea055c01101460de402e80ab069a0d5408e82b705ea028c008805d01560d34068811f004a0f5c0358ae9012e2272055c0a304f10176000816080230adc1bc8b2f000217d40088367079a0d3407c8121005a017429a9439027e0d0429480cb000e128c077890f08de02d444882f5113a28fc876405d80220d9c2f58379054e04841a685f7033600041e680f901462cbc05580d1023e017408ec341006101761a68379165e017422f85872732477a02ec2b706f22cbc02e811d05b6490a055c00104b602ac0968375218104b67a384af21c504861d8801081830d3406840118022194ca1c83790bd6028c060812101af0de401d84a3056e0bd420b40c1802250e41bc86530bd6009406b84730181035ea1c84148023028c06b82d30022128c096811f026504b605180d705a6004425183790bd60004091817903b6115c096417986f217d400081231122028c2f580f508e6063207ac3d1072e13ac487401186f217ac000803b011e121409180110922018c23b818c81af028c06b8ae906f217d4000808f0246224401d8485000e00441e885eb01ea05041f6853b05ba0f8c239801681af0de415385eb01460adc00084a301ae047c5748025025a043c9af829505961aec17a88ab178104b615b82f50095035e1788ae881470de40c582a70c920adc00080d7023e028c04784a305e20a344a7812d0267090cbd840a38316192406b811f05e20de415382b70002253c1a6828d0cde028c251889d025b0b2c62e8c11074e3d3206bc3790316000406b8367079a03e41a68647096103be1e6836701dd03e62fa85eb08e611dc28380ef801a002c01684ab22e1035e0c586450c8e035c0c583790c8a191c2f580ef01f2048620a847281f300940c58647024103be1b082b7031600040918379054e192432385f50bd604cc07c80f5000e12ac077802d08e6145c10c40ef8002048c1bc80f9000e0dac1b085f501ea12ac487812d27ea0a9c32486450c8e0adc07782f5006219bc10c963d096657da099c063293e048640b80a08183205c1c4400187a20002025c133031e0f741b790e4800300041b3836b00960484060825702a3191c0c540c186ce0dac0258121002f0d1c1ab926f07ba48d2000c3790002084c05b85f501820d340bc85350a6623ac1a08017001610940c581a5094604840a88348834b012c090910703f23afa0bcc00101820d3410985f50242012c0c580d08183084c2fa8121009603040c582f28183084c2f68379024202dc02588eb00f25774988818c8003000402581210316191c06080df869a12c2060c18b0c8e0302050c0a104a20dc40bc40c18242012c154409784c6544a000c0c1069a43440608097094600042ca859307fa50fc06f411d86f21a3417a868305bd037e090804b01bd040e15b82f481bf090416a81912105030602581210319025e06080010682012c09082f306f204b4275853b07da075404b951081a347040d58375073a3c42060c0c106f207d2060c0c101a20de4010836d000216542c9804b02420d041f183fd287e128cbf98349058503061bc802100020474060836d0a5a07ba060c379054e60249aa8121009608041614001921e000434080c10096048405d818c8183243c00083e106f20d3499880c101a201ca060c34d07c6243c1f083f303be0de406f82c903ba009c1a683e9089e012c090822d094605440d2810303d654cc118817b03060302118c2290cdd08b61a6846c83f30f7487641eb921e0d340908379094606941168d0e80970de4433950b26be012c17485ed072e084c0f583cd0a0e243c1f083f303f25882116d1c1073a3bd2110c1db05e907aea7e83792a16219c2f682130bd604840f54217856e0e4417a41f9859260220f5c39703f237846ef8eeb23860e640f591b683f30e5c0fc8d191dd2345c1bf81eb1dcd07e61cb836f073a376c6ee91b503d70f44a2f82aa839b0de41d1803a83573cbc1be923e834b1ad40184021869a00820a2c1db07ae07c403a8435292614ba02ecaa303f23342010c4e3028a06941c682b103161a74243805d004105160d2838d0562062c0a28278834b138c0a282a703ea08fc0fa82a7028a0bcc19f827a828b1a04bdd800109d6) (q (ReplayFast.packedGroup 6 0x39cb8981a31f863fbc3908fde81cf0eec057838d0d72042493b92150e461c8494183272521022e40b86a70d522b8a040c3bb0246144404583d128c6059c083817d0102039c07487091895020623f83bb02120c9c04041238212008c1dd86b9024607540b9935b0141048e09186b90776482438d926882471ae41dd865901161c6438b920081171444a31810702fa4d9c2a8808a821324d4096802d004a048c23883a30002052c1cb813b08260744084806b057e0d8425b84c70b36145c2778339004e50c43b094d3298a041a09dc14b0746075c1dd8761025904d60d9813a826704d475b90f7073243c2096c39708d9048e1d1814b0131048655081f71331047e58982031331047600d804a823700044c541178c6e043e1d881c4814713ac05d80a28217060c0da4087810e0d3c78f41098002075c022967e82070d040aa40f9874a0e4c4ea40c381862632077d79908a9037e398892107ad01569bd805481b7000400d40cf8722325a065c0451bed03160f781f1086a5c5205ac5d707aa2bf409c8b3e81572acc10189fa81470ec40c64097990210f2045c0e915c501f6b3283c480e7092457b86e515f90086044898c800b00140008eed00e6083401084e300fa022c00084c70682284404b839d01223dda04bc48124a901561b383cd2a02144c25b890f0682015203ec08b06ce0f346f18187033a01f4a808513096e0154487408ba1e60e74880407da0a20e748224073800a01cc04b81e880e73bb4002807d0146022c08a8072811743cc1cc90f880e70004b0c80a30156001477694fd1bc6138c28884b700e60d8416e808b0316192410c850b2a0638f424e85868117062c324866f2642022c2c3828b093902ae00281fe81470d04a3d834d000a3bb403e80012212416c08a93c880fb53f47b683991ee20d347be4073a4be0e6493a4055809e5fca01ac00127710016002846302a207ec1a68f3507ba0d349404005800a05448e7402b87625b42012c00109c500166f18659004a3c2c695802b1e4200d479994331d2201cc1ad84b700aa50e48ee8edd07a200142cd8c650a76058c75140738c5625b423b800d001623ac03e405d8a7e0154328805d26aa002c18c405586b612dca2f403580561c74790402b8a6a00aca8080cf023900ae1d895031d9a184429a8ea30a66477429483d11a5619646f184bf1cda50e401a8edd18ca00643dd935d044e0c1c3888f3310de1192012c02500aa00aa02ec27d27050156000808500a900ae1b7805d1c6e378c1e88005229609dc015839709d6166c25b826108ee003400588ea80572424a1c918502da3dc41e88e371bc60d6c25b859b28be14ec8ee909d06a200643df87c10f321e14a32802b20923f74027806384ba0cfa02ecde3023a00ee1b383cd096e14a448740258cb204240f64021804248dc785839d2445008601d83dd06ea3c5a00ad24924ca0df479d4011879238441e3400f80220652000c021001e0de4000802508fa520c02e93c7007e0a9c1d880152db50096000800f06f2018ca518045179e11dc012930100e50096010800106f2018ca5181cd09462f3c007834d004a090cb6d402580c60de4012800080c7018c1a682790042018c1a6807f89d602ea031c3e300410006000812300c601fc06f82a8812f0d34102407f80420de402e892b0bea224407a406380c6003c03f85eb0c42189c02e808f069a01ca03fc0630002048c010800f06f2043c23b800d001601fc44888eb2b0617d404b834d031601ce03991de812f5ff43dc808f80225b6a03fc00106f211dc005800701ea0082031c001024600841bc867b00c64c0423b800b000e03d2031c09700c619bc19e4063a7a2025c000812306f2018c175829526be0cf2031c0970002048c1bc9409067a4d7c23b98670016032c031403ba4aa0df4794402180424f4401d8379054e062c010403b804201fc051834d00420de401d84730552253c047829f094602ac05a81ad03c902d604790c50326067c8409495205102ae86181ad2369028e8ef80a306f200ec2398001096247948d98f5d2382047c2578fb909aa0de459440a3804201fe000948329ee048a010c00f0146008405a807f069a025c055407f816a50e423e802101460de401d84730002473c7aa91a900ba06348b191c3095e193408f807f0932474406284a305ae070463440b586f200ec2398279069a028c8eb402181460de401091d681470de401d8473016a008415380a2816b02d406d809705c9036e1a68097041502d600780b500e61afc1a691ad07b25b6a05ac00f23be0d340ac81fb05425b6a055c073250100ee01d831323ae003c980803b062601cc2f591df0eb6028e02e82e480e7475c35f91e4807717ac1bc834d00ba00ec0c58278807718dc10740158486128a007c0ab001e0de400a8025808a4c0423b401586f202ac0078015004a50241d88472804b0004007837901564d7c05a8015069a028c9d782d9012e00ec25182cb056e009403982f5219100560008123016a0de4055935f001e005414a829b29760bac1b49409021e0fb200ac00f01560de400a930108e500560008123001e4dcc05a809701460834055803b09460de49af82cb056e005402986bb079258ec3444015801e0de400a80ab801e4f4400780ab069a025c06bc2e523ad02d69e8800e8157003c05580b5004a) (ReplayFast.packedGroup 6 0x5c1e683412112062c01c80d1067e07bc03388b300564d5204ec3dd0322110a048c1cb1e5d019e50884811e5e441c7f5811303c6019a01cc017031600041a08055116600c450884c7007200ec2408f2e807712040488f7a807300e46d3803a80bb1c4479c4017805a42240248017013a38fc793926f073a494c02e927d004a12dc26284c7287200147ba918904e200643dd935d044a453c203950280bb3c9c1ce92531c7e017204ec049013a02a4246836f07324962054c0a9002e0176016805c815334cc1b78e4e813b012400b9089013a0f442a494352a061d6c0b68005287202a438b8f2e81530dbc8ab8f7b231e185415c88bc813b3cec1b7928a8117477494586bf2529021e1a080db21a101f629a814480a328c43538120809b0144026837f073a348a028ce331a4e0e64713404d9c460dbc68f40378002001c4ca401d84f20d3406b4011a89a510c00e400f827227e2005d65f134d0026a7880510012002c007400980a2002ca7880c129e209941d88051006e0d6c262834d2a06002404380b707920b440cd400984ca0ec4a81834d006e015426283ef00125ee4057807d0445002626283ef006e015413280510762540c1a6800129e2002cafc82ad00120134126852d002101be4c189d902ba26aa028c03704ca00fa025c5d701f640b201fc001015900dea78800b00ae0d04007400b84ca50e40a8803f006e002cbdb404384ca0c32008c08906923afa005c01104ca00fc01b815100a2010c000800b00965e6421085350319012e5c2800728722f1c18b8d3b00de18d2021c011000e099401f803702a20144a1c80010086012c5e38a591a7618d435c806f811606a4082404ba8720cfc03a930d0ffe17ac449823d020e0d64217831e8087099401f8001046e08ec19685eb0bda0cfca1c815104ca00fc01b8d3b00222f1c00397ef01ba4f5c045838508d618d2008c001002100de0378043015100460a8803f002250e413291172f6d0046132803f222e05440288011068200cc1e0832d02063b2c1a0803700950046132803f222e054402883c7002214d404e4011807e099488b815100a2063413283c7222e50e429980110866036cbf7403f8002030c0a8847d04ca00fc07240dd885a0372072d439069a259a061c47d04ca000401f80c281bb50e4a5682f105da4c0446a403f807e02b2061c05102a2063204ec1810239014613293d904ca0274a1c97b70186540c028854b0c5e100a061c265013a50e488840a9800202a205bc76114510276000822a810f021c1a5827304ea3baa043c34b05c23b8a041c24301050206b68947080f704547aa403981023afa01bc341012e001c016803907e2099401b803300f6021c07c828923fa06ec1e09047013a0bcc915932d0a02346c197926a813b540c3ad816d0219025e003802d01ca01ee03d814907a204d2040d107073a43d203bc0dd01863d1202bc001006e138a027c027094e138a014c3cd0972243a004c6a106b601342c880570052131c3ad800500e60e148a980091ef100a63508073005101361e6834d0d4201cc016835b005212dc2cd8d331c920e747154029870a495c91d837d1e59008e0c593d10c925582009c04f03b62f1c1608012800f0d04003866f0052001c33783bf068202ec0c5864909e601fc01182910cda075a014d4d30101001e23f8007005200fc23e834107a20e5c08484eb0966124c0dc8e9a8053008c003c0070002267c01483bb077e0134a6683b508fe0d044c6865f00ee13ac108911080ef1a844e991d2800f0d0423f8029077601340038077012e474c77586a11f82254c0898415067e3eba04bc029077e0e1203bcead218a0dbc86340078dbe001c8c68029076a0eec026847f00ee111c2228073005a0d041e88403028614640dd8cd90db101de1f18072809b027404b802908fe0d0417983b5077e0eec03b804c813b0d04000809700520ed404e81af08fe0bcc1dd807719d6518c07781d2813b00a41a082f3076a0eec04b807708fe01ca04bc029077e0d0417983bb08fe06ec2a080990d42061c04b80b7013a03ea05bd02d239215948d7409d8cbe05aa04bd1d323aa1c4c8e1404d8d4200044cf89d3131a197c8e9400786820634016804d0682073c03d817306b60f440b684b7000e243c29d800e80f70d041e8809908e204d2026c02906820f441bc83b5077e0eec016847f0376013427594350292084488d8fe9080a127c26383212c550136014834107a20eec016818d06b6013c25b88a4808f1524179911b289d00a6016834107a2075c0ea8173008e04242048141004a0d6c066846d0a7600a417983e50119011e03d834103aa05cc0eb8129000200b423f946307a2061c02381490269011e3508157009e011c026979905e650e45c282971d8205ac1c2926b043e3cb2014c34103ae07540b98141028e10240ba802d012e00a40d9809c812f077c1e882f30a7615041b581b1025602f203dc34103aa00a4179854126f100a61a081d502ea075c000802d08fe0f4428d804f036219c46e4853d012e077c1cb814b005214640b48891016e446c7b28f63022201ec073842d06a5039e9778d8a812f013c88d847a8103022c00094c5020e1ae40848081238e3ecc1cf8096810321141f283bb0002102408480e70e0a023404040e787760004a628107015e0e34aa186b90212)))) (q (q (ReplayFast.packedGroup 6 0xa052d3370005028e0009772813f0f446f9409d80025c5204dc001119d02663e58002812f5b9c0014093acae000a048c00107a2593a03fc3d128a901ee00093e080df00049ef406b83ee000a034c001014d019e074800280c7045400140418406000a01dc3d100d201ac0f7403780063ba408a8f528043000c03d8eea8007000c012401b800200da001c01b000600044cf8481048d00760b78040803700044cc400b8202150400e4003800657e400080030042276c019899f134e002c1a6812f0075002e00080030042269c4cf89db0d4e00cc4bf801b00164ad402480e30902090caa3400b8002056c0c0800a80b70d3405740218002267c0108481069a00041d8800719ba004429b815301e241640c5866f0c92019a010c3d106b60db4000800712ea00041c6899f0902090caa1805b00c6000400383b32a6e02b40108f1e80c7000400391fd00fe1dc202dc001304d011629b8010807700440ad941c8007000400189950002267c02280070902016c031803b219d018e000899f020241bc03786a72632440a02dc3d10002056ca1680630e12433c08085370a82016c0cb813280c700044cf89a5283a276202dc1012236150423c8062808b00044cf81db0842120401d90cf020214f42a0910703b2018a001c003008a016a030c1db287d01160008993178e10bc241842103b6024c1e88001005a108c0ad80e3000e0d6c4cf809501221a9c47a84a10b3650fc29e853b00c2615c49088cf015a03dc02294a129a63e0c07886a113a608cc9a6905c812300040484061800e4a94030409193e202444c140618002054c07886a113a620cc030904c812b0f4400081970762079c05140938002024c4cc40278762009a049c0010702108c5e380e3000e076c4cf857b11ea221c250877701ea00044cf84810e1203ac395405b87a20004001835b133e275402d804d13b615ec2df88890f2205bc39883d70082271c0718381018e1d844de848112f24b6202dc00113aa25fc02d89dd0382267c4ed857b110e1ddc00089d50126267a02dc0010006076c1d881e7006f043c0514003800200dc001805b13a9024e19284810f99016e00089c7133e269c968888b256222243c888870eee170c4ed8bf1061626f40ae809712fd000e000899f000e144435c80930902016c03f80bb009219bc0a88003285a04c423c80a080b70004083926900b63f9a049c001000e1ae4288809300020d3425b8011248a14d4a168ffb0129024e016835b069a004472e943e8123180c4f54037800200dc048800713aa269c04985c319f2221c3bb809787a200041ad834106da001c08c87610e124b6436f95250e4a0e0404b8040812300044cf801b294210b424483292606215404f8481082a086a045c34d05e500de000899f006e006c028842d0b0e046c67c888910b20fec24086c10d0a2682043c72f1199012e350804a80f30f0c085406d88460682033c3b30135018e14e835480bb015c3f64059800e0e1a02ac3411d95014e1d88972809f015c0e7404d86821062020c3410081005e2df86a717ca23c4ab18a9b002e2b7200fcb13103e1de495e88890d4e21d400f83cb2b5e2c6a00fc72f103a214c96285870ef2222440f87d7095a4bcc43a92cb11e21c143cf83cb07a62a6c56e83df003e076c0188b1505ce2bbc18a82fc8083015c0ea4027805a010402a8027009a0004275839707a2166c0948053086e013a029c3d12236029424f8476809b009c020810903b632f403f804c804f010402a83d107c613ac04c840300a6077c0ee8027086e01e4a3786450099014e0168409072e166c25b8053088a0c8c079405580020424a16814d03b6079c04c4041805a13ac1e88409072e0eb421582fb008205ec334814d00a501060ef80bc807b056c382842480770004a4d403980025c54bb9829900c500be1e880fd01fe08743b74019800213ac1d88187010a090c240810f01763c7a00bc0e3081900561d384410fea1fcc408879b0eee156c0428481036e016439640118032475c00b801100ae0052015c3910189005e00c8001002e00448448187005643440c4902e80570104480801c80330044a418001002e004402b803d079a037c056828f015e021a00bc001002e138c1ad83d106d9005e0088341022e00440228341014e01b40568265079a032c02a9857120650bc5e79089098e005c00c802b1a8a35c46d38d51031204444ba402b896e0d9c1e6852b121d006601683cd0682015400c84c30bd617b43598d79006a014404592850e224a4a00cce2f1ae2369c6e58e67024e062443b401787620a02008d089002e0d0401585f70bd6004402a8867116600c45088009003200bcb0c815102021924518905f2322498494a94811e6d00be1a08a1100023cbc01d91068033005c1a0801100aa22cc00ac4811421004600b8367079a00041a0802d2112004400a865901a20514033892b017e0ff200ac01706820044508802b06ce0f34000802d002a0344883864d028a01449424015802e0d040088a11079a00040a893d1040e02c4746873100a1004601585eb0bee005c84488b3007202440a8810127a219bc3248207002a02c413281911e22034c78e8ee12a660cac10a835100323b3c01780110f76186c36682fe8073005c459802b0bd617dc2a790890cb2027406880d30ca20cac02e8f3a8057) (q (ReplayFast.packedGroup 6 0x340c380d9006a2a641ca84230e1212a443092af00021d52007c00904860214774400d80160024001842b001a004420583b11f220494016835f002a076c5e38177001d005601e800900160034008800324320ec47c88243010a54dc2258f1e8023000caa1800d000600441d980530012002c006800307660ec4092836904860214a9b97cd04123c7a008c00b0012000c02d8f90801b57e4006400f87f2357404e809e801b000caa1803d001a2a8c001800f00220ecc01e800b00122a440448e88802300f4551800b001e00240428e8a801f00f40af400d8006550c01e83a1152d002e006800f007a004400680031546550c01e800d0006002c1c681371552071c54c4011830e054c006800f876200240c38243010a006401a8eb4801b000c210842f03b6002c004818704860214007801101c252240068013011614d429d80251e3e030c05694d30709004e217866f29a60242008c00f000610840048026801f00b4001842f030e054c009801b069a002e005818707c6054a005c03d00061024004800f0662010c2268a91001e0cc4a19833300160ec4004855500125ebc0c580d10a6a0042007c00b0762000c2048187001e113400a8101031619244608e69002100560228d7c801f000c0428009077219bc1c28f2e801702141218f270013061c06080090486000c005838d001e00f4553805100bd003e0c38009000600d4028848123ad002e01e8009030e00fc001800b001e2a5c1dc97312a862a5454c86a9072a1c24187400f807a0024553400b807a061c040800915460c1c1d0800f0dd61a8481c894f20aa120455340098006120c2108015060e026c00580090095002e240818700062f1c00a830709060024054800b0d4201cc8e94015830e00fc00480030842056c5e38483030e57e405494d315fa2bdc3018aec801710bc011894f10fd00260c380c0800700940c380030012076c0364009807a002c54d400380d600242c38015003e01041d384410fde1fc43fa92af257a2164001868512964ec436485710e2256e2001c01f0006010459f855b0199007e0048587002a000c58a858716361a14b71887b10b21af4362401580062c6459e8b4500820e9cbd996e28013000c0048041074e0054041815b0ec2004200ac79b0fe61102004c009162a156c0018b19030e01e2004cb1500062c6c37285a70ab62c64afc848105762bfc5778395081e024c2e8872d04521a04434954b10b202c436386ab1625000e004801516222c64589801f000500561d38041002a2cf420e8441063a1fba00ac00b00820054afc8b0b109e2cda00ac0410029002e1d3804108821fbc957803d0f662a9a004c187001201ac005807f162a2bbc18a86eb034e38d203fc243030e0104afc834d19a501ae01e818715362a8c55380db0029002e208809300d610cc0678087075e0beca89808d0172002c319809080d7024c12184110012061c035835d007601a4469802b02b6025c03f8b19196a2c2c59b841d01061c243ce96aa80ff017c03f894f045d01ae0048085048601ac04bc04115fe2c6421184810192032a049c085030e00fcafc83c70332010c0558eae801300f40498a9b00120e041d483a1072a2acc5778aff04fe125c378862504a62282004c093162a156c58c8009070609fc24b86df0d02120439688570d9100260498b15012e09fc37886df0012069c5598aff075e468a04bc03d1536061c0a9903b07860604008409388a606141d380412d7e1fcc3cd809280ff1d0402f968d069a02ea03cc0850ec2017c0088ebf0cde0544080818b013605fc0c0894f082a5ebc46988b100f101b60168407096e019e1d8801a807b00f403384810715019e06e803d00ce07845088007163202f405b80a50b0e4adc3f7863d157e10a4b7e9769161501ae1a68eb480bf12048838481069a43da01ec05f00d600f459b406b800e282a01ec01900d600f4036858716661a1437290c921a250f4866405f80fe00f40368b370b0e2c4c3428d7f0fea21640df403d80be282c003807f16262cdc03684012f8e1fcc3bb841b2cba2ccc084848115ea0cdc1cd86e7007a1c9a02fcb3700da1cd403580971626106c1d3801900bd025e0358b37014e10b40358b37027a5b54582824b12c62ae4076969c812702bc008406d967201b4049800714162cdc2c3806b012e119c5714093812601fc5898a0b0836170c05f885d160902fe2c380bf054a06f42188af5181a389205fcb37014f025c571406d81a6024c03f8b1314160d04036409380fe2c4c59b8019002a2cca03fc1e1017d01b659b80a70fea21643f792af256e0ffc2e1806d00fe5a2c98f80932b7233e458284f102b6038c57187050d465cec55c882b00121a1c59440d3800e034c54180dd80d6036612180cc81a7001c1c683ef166e282c0088681090201ac0ad86c90f4a5a2a066d0c5069a4342057c15b010501464a780ae802f14ec063821c8007005c001401f803e000a01cc3d10071006600c8002802b0054001400180020142065c001023d01de00080768107020c001408180020202009c3d1002500ae000802a818f0f4406640c580020462055c0ab000501f600083d100f9030e1e882dc818300040874071800201c205fc451000502f60fe8002810b021400140b781b2000a058c001047102b6000966e8153000449040a78bf6) (ReplayFast.packedGroup 4 0x76c002c03d000a001c38480331531001600080051421001e004800b000d001624080048017000c01e80bd018a091c5504009800600f454d4007807a000c54d803d000e00243538aa0801300f45534007800e10743aa88890f22000401e89f9007a107421f83cf08820e3cbac814f27e62a5c54c81bd152a02645504007883a5bdc3f740058006000401e8a111432091c50e4003800200240038031000600b4210835b00c201f41a684b701ae000400480070062000c01684210a5a031c217809103164f4461f864925b5000e01e8001000e000c0008009000e00c40ed8421012a00b450880050d72027402c80a9002e028426297d7011d001600080071422002424180e3000a00bc00585871416277c509400b8002001c018840b22b60a9494f4009800200f400389f8800b00040028007006203dc26382a9000200140598007006201c403284cb07de131c03384bb00ea61fc03780d5084214ec0614005807a00040038003978e27e2000c085001e002c0048001069a3a52000c0050006000400783b1085e175c008800d070a0d34af040118006000421792a70cdd0036007808500120d3479740058902000c0008421001e14b41d8802d010a10bc24181db00160024012835b018e02441a680291e5e3a54abc8005002602d2000c03d001e))) (q (ReplayFast.packedGroup 3 0x55a008c0050022000c03d4007803600440168013000e00140e4401587ce005200fc3db0029007600980090016013a002c0130056001200dc01101460066004884d0009005e002801d0011005600495f10009004e004816f0009004600495f30009003e010871d1eb2018c778400d80660022001c00300170d040044003800a001c005802d000200241ef80032be605bc25e884d0206012401c804680070014004800102de01240c6400180060004002803b001a120402b80691416091c015818119c2295a006c00100ae2842005c00500060d6c0048761009900260008a0b000600045088481140a00041238a10800f) (q (ReplayFast.packedGroup 2 0x1c0008011001d00160058011000200da001c0050006003403b40138016004c2a44009801242ca00ac2690029005e0008eac802b006c1a5400d8022007c00a801b058d0026002800d00160064a974005800a00241de801680370014004800100260152003c0050012002c009805c800b007400d8005000e) (ReplayFast.packedGroup 1 0x40018012800305440004003820200060028001000500160028003802e002400a80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37942 : (runProg 6 (evenMask 217) (s37942,get4 s37942 0) p37942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h78 h80 h88 h100 h103 h104 h107 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7183,(R u1 Z3 1)⟩,⟨Z787,(R (R Z4908 u14 14) u78 78),Z7714,Z787⟩,⟨(R u29 Z1504 29),(R Z5395 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),Z6516,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z154,Z3880,(R (R Z7336 u24 24) u88 88),Z154⟩,⟨Z1019,(R (R Z5032 u103 103) u120 120),(R Z7836 u64 64),Z1019⟩,⟨(R Z1789 u43 43),Z5587,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2734,Z6748,Z2734,Z2734⟩⟩,⟨⟨Z347,(R Z4224 u103 103),(R Z7474 u80 80),Z347⟩,⟨(R u93 Z1292 93),(R (R (R Z5128 u14 14) u78 78) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5845,Z2156,Z2156⟩,⟨Z2997,Z6835,Z2997,Z2997⟩⟩,⟨⟨(R u107 Z557 107),(R Z4741 u100 100),Z7602,(R u107 Z557 107)⟩,⟨Z1413,(R Z5243 u120 120),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6256,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R Z7038 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z7220,(R u65 Z30 65)⟩,⟨Z894,Z4932,Z7735,Z894⟩,⟨(R u29 Z1565 29),Z5449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),(R Z6568 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z181,Z4062,(R Z7382 u64 64),Z181⟩,⟨(R u29 Z1050 29),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨(R Z2786 u120 120),Z6773,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),Z4326,(R (R Z7502 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1336,(R (R (R Z5150 u14 14) u78 78) u100 100),Z1336,Z1336⟩,⟨Z2185,Z5996,Z2185,Z2185⟩,⟨(R u60 Z3068 60),Z6864,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z578,(R (R Z4766 u14 14) u78 78),(R (R Z7641 u24 24) u88 88),Z578⟩,⟨(R u60 Z1429 60),(R Z5281 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),(R Z6326 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,Z7097,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7258,(R u65 Z63 65)⟩,⟨Z936,Z4964,Z7759,Z936⟩,⟨(R (R Z1631 u24 24) u64 64),Z5514,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6652 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,(R (R Z4140 u14 14) u78 78),(R (R (R Z7424 u24 24) u80 80) u88 88),Z247⟩,⟨Z1131,(R (R Z5086 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1960,(R (R Z5683 u103 103) u120 120),Z1960,Z1960⟩,⟨(R (R Z2861 u40 40) u64 64),Z6793,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z488,Z4424,(R Z7530 u64 64),Z488⟩,⟨Z1360,(R (R (R Z5183 u14 14) u78 78) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z6078,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3195,Z6895,Z3195,Z3195⟩⟩,⟨⟨Z600,Z4806,(R (R (R Z7659 u24 24) u64 64) u88 88),Z600⟩,⟨(R Z1461 u124 124),(R Z5323 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2397 45),Z6424,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3505,Z7122,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R Z7291 u64 64),(R u1 Z100 1)⟩,⟨Z986,Z4997,(R Z7793 u64 64),Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5544 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6704,Z2647,Z2647⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4172 u14 14) u78 78),(R (R Z7443 u64 64) u80 80),(R Z299 u78 78)⟩,⟨(R Z1173 u24 24),(R (R Z5106 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z5769 u100 100),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R u60 Z2950 60),(R Z6817 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z534 u43 43),(R Z4522 u103 103),(R (R Z7571 u24 24) u88 88),(R Z534 u43 43)⟩,⟨Z1390,(R Z5214 u103 103),Z1390,Z1390⟩,⟨(R u60 Z2261 60),Z6194,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6985,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z724,(R Z4861 u100 100),(R (R Z7682 u24 24) u88 88),Z724⟩,⟨(R u93 Z1487 93),(R Z5355 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2473,(R (R Z6472 u24 24) u88 88),Z2473,Z2473⟩,⟨Z3575,Z7155,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7192 u80 80),(R u1 Z18 1)⟩,⟨Z797,(R (R Z4912 u14 14) u78 78),Z7719,Z797⟩,⟨(R u93 Z1527 93),(R Z5413 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,(R Z6532 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z161,Z3884,(R (R (R Z7342 u24 24) u64 64) u88 88),Z161⟩,⟨Z1029,Z5040,(R Z7841 u64 64),Z1029⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨Z2754,(R (R Z6752 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z351 u103 103),Z4254,(R (R Z7482 u64 64) u80 80),(R Z351 u103 103)⟩,⟨Z1309,(R (R Z5133 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2165,Z5960,Z2165,Z2165⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6842,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z566,Z4749,(R Z7617 u64 64),Z566⟩,⟨(R u60 Z1417 60),Z5253,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6272,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R Z7072 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R Z7231 u24 24) u88 88),Z35⟩,⟨Z920,Z4941,(R Z7740 u64 64),Z920⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5466 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2555 113),Z6580,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4084 u100 100),(R (R (R Z7399 u24 24) u80 80) u88 88),(R Z190 u100 100)⟩,⟨(R u93 Z1077 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5633,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2796 63),(R Z6779 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4338 u103 103),(R (R Z7507 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1344,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1344,Z1344⟩,⟨(R u107 Z2217 107),Z6008,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6869,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z582,(R Z4774 u100 100),(R (R Z7646 u24 24) u88 88),Z582⟩,⟨(R u60 Z1433 60),(R (R Z5288 u103 103) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2337 45),(R (R Z6348 u64 64) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,(R (R Z7108 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z7273,(R u65 Z67 65)⟩,⟨Z962,(R Z4971 u103 103),(R Z7768 u64 64),Z962⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5522 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6662,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4146 u14 14) u78 78),(R (R (R Z7429 u24 24) u80 80) u88 88),(R Z271 u14 14)⟩,⟨(R Z1143 u88 88),(R (R Z5091 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1965 104),(R (R Z5713 u100 100) u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6799,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z500,Z4444,Z7546,Z500⟩,⟨Z1374,Z5194,Z1374,Z1374⟩,⟨(R u107 Z2239 107),(R (R Z6124 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3205,(R Z6940 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z607,(R Z4816 u100 100),(R (R Z7670 u24 24) u88 88),Z607⟩,⟨(R Z1465 u124 124),(R Z5332 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6440,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3528,(R Z7127 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R Z7297 u80 80),(R u65 Z115 65)⟩,⟨Z992,(R Z5004 u103 103),Z7819,Z992⟩,⟨Z1735,Z5552,Z1735,Z1735⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6712 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z309,(R (R Z4182 u14 14) u78 78),(R Z7448 u80 80),Z309⟩,⟨Z1192,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1192,Z1192⟩,⟨Z2083,(R Z5781 u100 100),Z2083,Z2083⟩,⟨(R u60 Z2961 60),(R (R Z6822 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4560 u100 100) u103 103),(R (R Z7576 u24 24) u88 88),(R u107 Z542 107)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨(R u107 Z2272 107),Z6210,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6995,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z750,Z4874,(R (R (R Z7686 u24 24) u64 64) u88 88),Z750⟩,⟨(R u93 Z1491 93),Z5368,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3594,Z7160,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7197 u80 80),(R u65 Z22 65)⟩,⟨(R Z803 u14 14),(R (R (R Z4917 u14 14) u78 78) u120 120),Z7724,(R Z803 u14 14)⟩,⟨(R u93 Z1533 93),(R Z5427 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z6544,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z165,(R (R Z3978 u14 14) u78 78),Z7353,Z165⟩,⟨(R Z1036 u88 88),(R (R Z5057 u14 14) u78 78),Z7849,(R Z1036 u88 88)⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨Z2777,Z6759,Z2777,Z2777⟩⟩,⟨⟨Z355,Z4266,(R (R Z7489 u24 24) u88 88),Z355⟩,⟨Z1321,(R (R Z5139 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2176,Z5968,Z2176,Z2176⟩,⟨(R u60 Z3054 60),(R Z6847 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z570,(R (R Z4755 u14 14) u78 78),(R Z7629 u64 64),Z570⟩,⟨Z1421,(R Z5260 u103 103),Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R (R (R Z6302 u24 24) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,(R Z7080 u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7238,(R u1 Z39 1)⟩,⟨Z926,Z4952,Z7751,Z926⟩,⟨(R u93 Z1590 93),(R Z5477 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R Z6600 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4124 u14 14) u78 78),(R (R Z7410 u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z1091,(R (R Z5076 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1945 u40 40),(R Z5655 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2807 63),(R Z6783 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z5163 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u107 Z2222 107),Z6024,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6874,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z587,Z4784,(R (R Z7650 u24 24) u88 88),Z587⟩,⟨Z1442,Z5305,Z1442,Z1442⟩,⟨(R u109 Z2360 109),Z6362,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R (R Z7113 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7278,(R u65 Z71 65)⟩,⟨Z970,Z4979,Z7779,Z970⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5528 u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z6672 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z285,(R (R Z4154 u14 14) u78 78),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z285⟩,⟨(R Z1147 u88 88),(R (R Z5095 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R Z5734 u120 120),Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4474 u100 100),Z7552,(R Z507 u78 78)⟩,⟨Z1380,(R Z5200 u103 103),Z1380,Z1380⟩,⟨Z2253,(R Z6166 u64 64),Z2253,Z2253⟩,⟨Z3209,(R (R Z6973 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z614 u80 80),Z4831,(R (R Z7674 u24 24) u88 88),(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),Z5341,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2458 u64 64),(R (R Z6452 u24 24) u88 88),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3540,Z7133,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R Z7302 u80 80),(R u65 Z125 65)⟩,⟨Z999,(R Z5014 u100 100),Z7823,Z999⟩,⟨Z1756,(R (R Z5562 u103 103) u120 120),Z1756,Z1756⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6734,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z323,Z4198,(R Z7455 u80 80),Z323⟩,⟨(R Z1197 u88 88),(R (R (R Z5117 u14 14) u78 78) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z5798 u120 120),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2979,(R (R Z6826 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z546,(R (R Z4636 u103 103) u120 120),Z7582,Z546⟩,⟨Z1405,(R Z5227 u103 103),Z1405,Z1405⟩,⟨(R u45 Z2297 45),(R Z6230 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,Z7017,Z3323,Z3323⟩⟩,⟨⟨(R Z773 u80 80),(R Z4881 u103 103),Z7691,(R Z773 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5375 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,(R Z7169 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z7205,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4926,Z7730,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6556,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z173,Z4002,Z7364,Z173⟩,⟨(R Z1040 u88 88),(R (R Z5061 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1834,(R (R Z5613 u100 100) u120 120),Z1834,Z1834⟩,⟨(R Z2782 u120 120),Z6766,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4314,Z7495,(R (R Z377 u24 24) u40 40)⟩,⟨Z1329,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1329,Z1329⟩,⟨Z2180,(R (R Z5984 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u60 Z3061 60),Z6852,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z574,(R (R (R Z4760 u14 14) u78 78) u103 103),(R (R Z7637 u24 24) u88 88),Z574⟩,⟨Z1425,(R (R Z5269 u100 100) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2326 109),(R Z6314 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,Z7086,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z7245,(R u1 Z43 1)⟩,⟨Z931,Z4957,Z7755,Z931⟩,⟨Z1606,(R Z5490 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z6640,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4132 u14 14) u78 78),(R Z7417 u80 80),(R u65 Z232 65)⟩,⟨Z1114,(R (R (R Z5080 u14 14) u78 78) u103 103),Z1114,Z1114⟩,⟨(R u104 Z1953 104),(R (R Z5668 u100 100) u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6788 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z475,Z4402,Z7516,Z475⟩,⟨Z1356,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1356,Z1356⟩,⟨(R u107 Z2229 107),Z6046,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6882 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4797,(R (R Z7655 u24 24) u88 88),Z593⟩,⟨Z1450,(R Z5317 u100 100),Z1450,Z1450⟩,⟨(R u45 Z2384 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3498,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7282 u64 64),(R u1 Z90 1)⟩,⟨Z980,(R Z4992 u100 100),(R Z7786 u64 64),Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z6694,Z2628,Z2628⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7438 u80 80),(R Z294 u78 78)⟩,⟨(R Z1169 u24 24),(R (R Z5102 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1999 u40 40),(R (R Z5757 u100 100) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2934 113),Z6811,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4498 u120 120),(R Z7565 u64 64),(R Z511 u78 78)⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨Z2257,Z6184,Z2257,Z2257⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6979 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4841 u103 103),(R (R Z7678 u24 24) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5348 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u104 Z2466 104),(R (R Z6460 u24 24) u88 88),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3566,(R Z7144 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,Z7311,(R u65 Z129 65)⟩,⟨Z1009,(R Z5025 u120 120),Z7830,Z1009⟩,⟨(R Z1762 u100 100),Z5570,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2714 113),Z6741,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z332,Z4208,(R Z7469 u80 80),Z332⟩,⟨(R u29 Z1255 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R (R Z5819 u103 103) u120 120),Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z6830,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4736,Z7591,(R u107 Z551 107)⟩,⟨Z1409,Z5233,Z1409,Z1409⟩,⟨(R u45 Z2305 45),Z6244,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3335,Z7024,Z3335,Z3335⟩⟩,⟨⟨Z783,(R (R Z4904 u14 14) u78 78),Z7699,Z783⟩,⟨(R u93 Z1499 93),Z5388,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,(R Z7173 u80 80),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R Z7187 u64 64),(R u1 Z4 1)⟩,⟨Z794,(R (R Z4909 u14 14) u78 78),Z7715,Z794⟩,⟨(R u29 Z1505 29),(R Z5399 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),Z6520,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z158,Z3881,(R (R Z7337 u24 24) u88 88),Z158⟩,⟨Z1023,(R Z5034 u103 103),Z7838,Z1023⟩,⟨(R Z1791 u43 43),(R Z5588 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2748,(R Z6749 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z348 u103 103),Z4228,(R Z7475 u80 80),(R Z348 u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,(R Z5848 u120 120),Z2157,Z2157⟩,⟨(R Z2998 u124 124),(R Z6838 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4743 u103 103),Z7612,(R u107 Z558 107)⟩,⟨Z1414,Z5247,Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7056 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7221,(R u65 Z31 65)⟩,⟨Z900,Z4935,Z7736,Z900⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5450 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2552 113),Z6574,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z4066,Z7384,Z184⟩,⟨(R u29 Z1057 29),(R (R Z5066 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1873 45),(R Z5625 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,Z6774,Z2787,Z2787⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4332 u100 100),(R (R Z7503 u24 24) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1337,(R (R (R Z5152 u14 14) u78 78) u100 100),Z1337,Z1337⟩,⟨Z2186,Z6002,Z2186,Z2186⟩,⟨(R u60 Z3072 60),Z6865,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z579,Z4768,(R (R (R Z7642 u24 24) u64 64) u88 88),Z579⟩,⟨Z1430,Z5283,Z1430,Z1430⟩,⟨(R u45 Z2332 45),(R Z6328 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,Z7100,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,Z7259,(R u65 Z64 65)⟩,⟨Z941,Z4968,(R Z7762 u64 64),Z941⟩,⟨(R (R Z1632 u24 24) u64 64),Z5516,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,(R (R Z4142 u14 14) u78 78),(R (R (R Z7425 u24 24) u80 80) u88 88),Z263⟩,⟨Z1139,(R (R Z5088 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u104 Z1961 104),(R Z5689 u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6794 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z489,(R Z4432 u100 100),Z7532,Z489⟩,⟨Z1368,(R (R Z5185 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u107 Z2236 107),Z6080,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3197,(R (R Z6905 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z601,(R Z4809 u120 120),(R (R Z7667 u24 24) u88 88),Z601⟩,⟨(R Z1462 u124 124),Z5325,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6428,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3506,Z7124,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R Z7292 u64 64),(R u1 Z102 1)⟩,⟨Z988,Z5000,(R Z7795 u64 64),Z988⟩,⟨Z1712,(R Z5546 u100 100),Z1712,Z1712⟩,⟨(R u60 Z2648 60),(R Z6706 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z300,(R (R (R Z4174 u14 14) u78 78) u120 120),(R Z7444 u80 80),Z300⟩,⟨Z1174,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1174,Z1174⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R Z5770 u100 100) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨Z2952,(R (R Z6818 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R Z536 u43 43),(R Z4538 u120 120),(R (R Z7572 u24 24) u88 88),(R Z536 u43 43)⟩,⟨Z1391,Z5215,Z1391,Z1391⟩,⟨(R u60 Z2262 60),Z6196,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6986,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z729,(R (R Z4864 u100 100) u120 120),(R (R Z7683 u24 24) u88 88),Z729⟩,⟨(R u93 Z1488 93),Z5358,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2475 104),(R (R Z6474 u24 24) u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3585,Z7156,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7193 u80 80),(R u65 Z19 65)⟩,⟨(R Z798 u14 14),(R (R (R Z4913 u14 14) u78 78) u103 103),Z7720,(R Z798 u14 14)⟩,⟨(R u93 Z1528 93),Z5420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z162,Z3885,Z7344,Z162⟩,⟨Z1030,(R Z5047 u120 120),(R Z7842 u64 64),Z1030⟩,⟨Z1821,(R Z5598 u100 100),Z1821,Z1821⟩,⟨Z2759,Z6753,Z2759,Z2759⟩⟩,⟨⟨(R Z352 u103 103),Z4258,(R (R Z7485 u64 64) u80 80),(R Z352 u103 103)⟩,⟨Z1311,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1311,Z1311⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R u107 Z3041 107),Z6843,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z567,(R (R Z4751 u14 14) u78 78),Z7618,Z567⟩,⟨Z1418,(R Z5254 u120 120),Z1418,Z1418⟩,⟨(R u109 Z2319 109),Z6280,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7075 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R (R Z7234 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z921,(R Z4942 u100 100),Z7748,Z921⟩,⟨(R u93 Z1580 93),(R (R Z5469 u100 100) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z6590,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z191 u100 100),Z4114,(R Z7400 u80 80),(R Z191 u100 100)⟩,⟨(R u93 Z1082 93),(R (R Z5073 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5645,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2797,(R Z6780 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),Z4342,(R (R Z7508 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z5158 u14 14) u78 78),Z1345,Z1345⟩,⟨(R u107 Z2218 107),Z6012,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6870,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z583,(R Z4776 u103 103),(R (R Z7647 u24 24) u88 88),Z583⟩,⟨Z1434,(R Z5290 u103 103),Z1434,Z1434⟩,⟨(R u109 Z2356 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3469,(R (R Z7109 u24 24) u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7274,(R u65 Z68 65)⟩,⟨Z967,Z4972,Z7776,Z967⟩,⟨(R Z1654 u88 88),(R Z5524 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2612 113),Z6664,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4148 u14 14) u78 78),(R (R (R Z7430 u24 24) u80 80) u88 88),(R Z273 u14 14)⟩,⟨(R Z1144 u88 88),(R (R (R Z5092 u14 14) u78 78) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1966 104),(R Z5721 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2893,Z6800,Z2893,Z2893⟩⟩,⟨⟨Z501,Z4450,Z7547,Z501⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨(R u107 Z2240 107),Z6136,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3206,(R Z6941 u80 80),Z3206,Z3206⟩⟩,⟨⟨Z611,(R Z4818 u103 103),(R (R Z7671 u24 24) u88 88),Z611⟩,⟨(R u29 Z1468 29),Z5335,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R Z6446 u64 64),Z2435,Z2435⟩,⟨Z3531,Z7128,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R Z7298 u80 80),(R u65 Z116 65)⟩,⟨Z993,Z5005,Z7820,Z993⟩,⟨Z1736,(R Z5555 u120 120),Z1736,Z1736⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z6719 u24 24) u88 88),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z310,(R (R Z4184 u14 14) u78 78),(R Z7450 u80 80),Z310⟩,⟨Z1193,(R (R Z5113 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2110 107) 109),(R (R Z5784 u100 100) u120 120),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u60 Z2962 60),(R (R Z6823 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z543,(R (R Z4576 u100 100) u120 120),(R (R (R Z7577 u24 24) u64 64) u88 88),Z543⟩,⟨Z1395,Z5223,Z1395,Z1395⟩,⟨(R u107 Z2275 107),Z6212,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3318,Z7002,Z3318,Z3318⟩⟩,⟨⟨Z767,(R Z4876 u103 103),(R (R (R Z7687 u24 24) u64 64) u88 88),Z767⟩,⟨(R u93 Z1492 93),(R Z5369 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3596,(R Z7162 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7198 u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4919 u14 14) u78 78),(R Z7726 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5432,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z6546,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z166,(R (R Z3980 u14 14) u78 78),Z7355,Z166⟩,⟨(R Z1037 u88 88),(R (R Z5058 u14 14) u78 78),(R Z7850 u64 64),(R Z1037 u88 88)⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨Z2778,Z6760,Z2778,Z2778⟩⟩,⟨⟨Z358,(R Z4276 u100 100),Z7490,Z358⟩,⟨Z1322,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1322,Z1322⟩,⟨Z2177,(R Z5970 u80 80),Z2177,Z2177⟩,⟨(R u60 Z3055 60),Z6849,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z571,(R (R Z4756 u14 14) u78 78),(R (R Z7633 u24 24) u88 88),Z571⟩,⟨(R u60 Z1422 60),Z5261,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R (R Z7081 u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7239,(R u1 Z40 1)⟩,⟨Z927,Z4953,Z7752,Z927⟩,⟨(R u93 Z1591 93),(R Z5483 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4126 u14 14) u78 78),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z5077 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1946 u40 40),Z5658,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6784 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4372,Z7512,(R u65 Z452 65)⟩,⟨Z1353,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1353,Z1353⟩,⟨(R u107 Z2223 107),(R Z6026 u64 64),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6875,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z588,Z4785,(R (R (R Z7651 u24 24) u64 64) u88 88),Z588⟩,⟨Z1444,(R Z5308 u120 120),Z1444,Z1444⟩,⟨(R u109 Z2361 109),Z6366,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,(R (R Z7114 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3826,Z7279,Z87⟩,⟨Z971,Z4980,(R Z7781 u64 64),Z971⟩,⟨(R (R Z1658 u80 80) u88 88),Z5530,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z6688 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z286,(R (R Z4156 u14 14) u78 78),(R Z7434 u80 80),Z286⟩,⟨Z1148,(R (R Z5097 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨(R u113 Z2927 113),Z6807,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4482 u103 103),Z7554,(R Z508 u78 78)⟩,⟨Z1381,Z5203,Z1381,Z1381⟩,⟨(R u60 Z2254 60),Z6170,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6975 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4836,(R (R Z7675 u24 24) u88 88),Z615⟩,⟨(R u29 Z1473 29),(R Z5342 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z6454 u24 24) u88 88),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3542,(R Z7136 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R Z7303 u80 80),(R u65 Z126 65)⟩,⟨Z1003,(R Z5016 u100 100),Z7824,Z1003⟩,⟨(R Z1759 u100 100),(R Z5564 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2682 49),Z6735,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z4200,(R Z7456 u80 80),Z328⟩,⟨(R Z1198 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z5807 u120 120),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2989,(R (R Z6827 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z547 107),(R Z4714 u120 120),Z7583,(R u107 Z547 107)⟩,⟨Z1406,Z5228,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z6232 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7019,Z3328,Z3328⟩⟩,⟨⟨(R Z774 u80 80),Z4887,Z7695,(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5377 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3616,Z7170,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,Z7208,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4927 u100 100),(R Z7731 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6560,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z175,(R (R Z4050 u14 14) u78 78),Z7377,Z175⟩,⟨(R Z1041 u88 88),(R (R Z5062 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1838,(R Z5615 u100 100),Z1838,Z1838⟩,⟨(R Z2783 u120 120),Z6768,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z380,Z4318,Z7496,Z380⟩,⟨Z1330,(R (R Z5146 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨(R u60 Z3062 60),Z6853,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z575,(R (R Z4761 u14 14) u78 78),(R (R Z7638 u24 24) u88 88),Z575⟩,⟨(R u60 Z1426 60),(R (R Z5273 u100 100) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),(R Z6316 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,Z7088,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7247 u64 64),(R u1 Z44 1)⟩,⟨Z932,(R Z4958 u103 103),Z7756,Z932⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5499 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z6644,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4134 u14 14) u78 78),(R Z7420 u80 80),(R u65 Z233 65)⟩,⟨(R Z1117 u24 24),(R (R Z5081 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 Z1954 104),(R Z5670 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6789 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4408 u120 120),Z7524,(R Z482 u14 14)⟩,⟨Z1357,(R (R Z5173 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u107 Z2230 107),(R (R Z6054 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6883 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z594,Z4799,(R (R Z7656 u24 24) u88 88),Z594⟩,⟨Z1451,Z5318,Z1451,Z1451⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6408,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3500,Z7118,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7286 u64 64),(R u1 Z91 1)⟩,⟨Z983,Z4993,Z7787,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2633 60),Z6696,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4162 u14 14) u78 78),(R Z7440 u80 80),(R Z295 u78 78)⟩,⟨(R Z1170 u24 24),(R (R Z5103 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2001 u40 40),(R (R Z5763 u100 100) u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2939 113),Z6812,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4506,(R (R Z7567 u24 24) u88 88),Z512⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨(R u60 Z2258 60),(R (R Z6186 u24 24) u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6980 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4851 u103 103),(R (R Z7679 u24 24) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R (R Z6466 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3570,Z7152,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R (R Z7320 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z1011 u24 24),Z5027,(R Z7831 u64 64),(R Z1011 u24 24)⟩,⟨Z1763,(R Z5577 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2719 113),Z6742,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z334,Z4210,(R Z7470 u80 80),Z334⟩,⟨(R u93 Z1281 93),(R (R (R Z5123 u14 14) u78 78) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,(R Z5821 u103 103),Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z6832,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4737,(R Z7596 u64 64),(R u107 Z554 107)⟩,⟨Z1410,Z5235,Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R Z7026 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z784,(R (R Z4905 u14 14) u78 78),(R Z7704 u64 64),Z784⟩,⟨Z1500,(R Z5390 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,Z7177,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R (R Z7190 u24 24) u80 80) u88 88),(R u1 Z5 1)⟩,⟨Z795,(R (R Z4910 u14 14) u78 78),Z7716,Z795⟩,⟨(R u29 Z1507 29),Z5401,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6524,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z159,Z3882,(R (R Z7338 u24 24) u88 88),Z159⟩,⟨Z1024,Z5037,(R Z7839 u64 64),Z1024⟩,⟨(R u107 Z1811 107),Z5593,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2749,Z6750,Z2749,Z2749⟩⟩,⟨⟨(R Z349 u103 103),Z4234,(R Z7476 u80 80),(R Z349 u103 103)⟩,⟨Z1304,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1304,Z1304⟩,⟨Z2159,(R Z5864 u120 120),Z2159,Z2159⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩,⟨⟨Z559,Z4744,Z7613,Z559⟩,⟨Z1415,(R Z5248 u100 100),Z1415,Z1415⟩,⟨(R u109 Z2316 109),Z6268,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R (R Z7070 u24 24) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R (R Z7228 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z906,Z4939,Z7737,Z906⟩,⟨(R u29 Z1567 29),(R Z5460 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6576,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z188,Z4070,(R Z7387 u64 64),Z188⟩,⟨(R u93 Z1070 93),(R (R Z5068 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z5627 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2794,Z6775,Z2794,Z2794⟩⟩,⟨⟨Z406,Z4334,(R (R Z7505 u24 24) u88 88),Z406⟩,⟨Z1342,(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),Z1342,Z1342⟩,⟨Z2187,Z6004,Z2187,Z2187⟩,⟨(R (R u60 Z3073 60) u64 64),Z6866,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z580,Z4772,(R (R Z7643 u24 24) u88 88),Z580⟩,⟨(R u60 Z1431 60),(R Z5285 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2334 45),(R Z6336 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,Z7101,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,Z7260,(R u65 Z65 65)⟩,⟨Z959,(R Z4969 u100 100),(R Z7765 u64 64),Z959⟩,⟨Z1639,(R Z5517 u120 120),Z1639,Z1639⟩,⟨(R u113 Z2603 113),Z6658,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4143 u14 14) u78 78),(R (R (R Z7427 u24 24) u80 80) u88 88),(R Z269 u14 14)⟩,⟨Z1140,(R (R Z5089 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u104 Z1962 104),(R Z5698 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6795,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z495,(R Z4438 u103 103),Z7533,Z495⟩,⟨Z1369,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1369,Z1369⟩,⟨(R u107 Z2237 107),(R Z6098 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3198,(R (R (R Z6934 u24 24) u80 80) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z605,Z4811,(R (R Z7668 u24 24) u88 88),Z605⟩,⟨(R Z1463 u124 124),Z5329,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6434,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3508,Z7125,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R (R (R Z7295 u24 24) u80 80) u88 88),(R u1 Z103 1)⟩,⟨Z989,(R Z5002 u100 100),(R Z7796 u64 64),Z989⟩,⟨Z1723,(R (R Z5547 u100 100) u120 120),Z1723,Z1723⟩,⟨Z2651,(R Z6708 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z304,(R (R (R Z4175 u14 14) u78 78) u120 120),(R Z7446 u80 80),Z304⟩,⟨Z1186,(R (R Z5108 u14 14) u78 78),Z1186,Z1186⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5772 u100 100),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u60 Z2958 60),(R (R Z6819 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z539,Z4546,(R (R Z7573 u24 24) u88 88),Z539⟩,⟨Z1392,Z5217,Z1392,Z1392⟩,⟨(R Z2264 u43 43),Z6200,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6989,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z747,(R Z4866 u100 100),(R (R (R Z7684 u24 24) u64 64) u88 88),Z747⟩,⟨(R u93 Z1489 93),Z5361,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2478 104),(R (R Z6476 u24 24) u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3589,(R Z7157 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7195 u80 80),(R u65 Z20 65)⟩,⟨(R Z799 u14 14),(R (R Z4914 u14 14) u78 78),Z7721,(R Z799 u14 14)⟩,⟨(R u93 Z1530 93),(R Z5423 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z163,Z3886,Z7347,Z163⟩,⟨Z1031,Z5049,Z7843,Z1031⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨Z2768,Z6757,Z2768,Z2768⟩⟩,⟨⟨Z353,Z4260,(R (R Z7487 u64 64) u80 80),Z353⟩,⟨Z1315,(R (R Z5136 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R u107 Z3045 107),Z6844,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z568,(R (R Z4752 u14 14) u78 78),Z7621,Z568⟩,⟨Z1419,Z5256,Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6284,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3376,(R Z7076 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R (R Z7235 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z922,Z4947,Z7749,Z922⟩,⟨(R u93 Z1581 93),Z5474,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4122 u14 14) u78 78),(R Z7402 u80 80),(R Z192 u100 100)⟩,⟨(R u93 Z1083 93),(R (R Z5074 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z5648 u120 120),Z1924,Z1924⟩,⟨(R u63 Z2801 63),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R (R Z7509 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1347,(R (R Z5160 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u107 Z2219 107),Z6016,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6871,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z584,Z4777,(R (R Z7648 u24 24) u88 88),Z584⟩,⟨Z1440,(R Z5294 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2357 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3470,(R (R Z7111 u24 24) u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,Z7275,(R u65 Z69 65)⟩,⟨Z968,Z4974,Z7777,Z968⟩,⟨(R Z1655 u80 80),Z5525,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2613 113),Z6668,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z276,(R (R (R Z4150 u14 14) u78 78) u100 100),(R (R (R Z7431 u24 24) u80 80) u88 88),Z276⟩,⟨(R Z1145 u88 88),(R (R Z5093 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,(R Z5727 u103 103),Z1967,Z1967⟩,⟨(R u49 Z2895 49),Z6801,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,(R Z4454 u120 120),Z7550,Z505⟩,⟨Z1376,Z5197,Z1376,Z1376⟩,⟨(R u107 Z2241 107),Z6142,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3207,(R (R Z6971 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z612 u80 80),(R Z4822 u120 120),(R (R (R Z7672 u24 24) u64 64) u88 88),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5336 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2448,(R Z6448 u64 64),Z2448,Z2448⟩,⟨Z3536,Z7130,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R Z7300 u80 80),(R u65 Z117 65)⟩,⟨Z997,Z5007,Z7821,Z997⟩,⟨Z1737,(R Z5559 u103 103),Z1737,Z1737⟩,⟨(R (R Z2678 u100 100) u124 124),Z6726,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z319,Z4190,(R (R Z7452 u64 64) u80 80),Z319⟩,⟨(R Z1195 u88 88),(R (R Z5115 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5791 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R (R Z6824 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z544,(R Z4584 u100 100),Z7579,Z544⟩,⟨Z1396,Z5224,Z1396,Z1396⟩,⟨Z2281,Z6224,Z2281,Z2281⟩,⟨Z3319,Z7004,Z3319,Z3319⟩⟩,⟨⟨(R Z771 u80 80),(R Z4878 u103 103),Z7688,(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5373 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,Z7163,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7199 u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4922,Z7728,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z6548,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z167,Z3990,Z7356,Z167⟩,⟨(R Z1038 u88 88),(R (R Z5059 u14 14) u78 78),(R Z7851 u64 64),(R Z1038 u88 88)⟩,⟨Z1832,(R (R Z5609 u100 100) u103 103),Z1832,Z1832⟩,⟨Z2780,(R Z6763 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z364,Z4293,Z7492,Z364⟩,⟨Z1327,(R (R Z5141 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2178,Z5980,Z2178,Z2178⟩,⟨(R u60 Z3056 60),Z6850,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z572,(R (R Z4757 u14 14) u78 78),(R (R Z7634 u24 24) u88 88),Z572⟩,⟨(R u60 Z1423 60),Z5263,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),(R Z6310 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7082,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7241,(R u1 Z41 1)⟩,⟨Z929,Z4955,(R Z7753 u64 64),Z929⟩,⟨(R u93 Z1593 93),(R (R Z5484 u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4128 u14 14) u78 78),(R Z7413 u80 80),(R u65 Z226 65)⟩,⟨Z1101,(R (R (R Z5078 u14 14) u78 78) u100 100),Z1101,Z1101⟩,⟨(R Z1948 u40 40),(R Z5659 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6786 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z455,Z4374,Z7513,Z455⟩,⟨Z1354,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1354,Z1354⟩,⟨(R u107 Z2224 107),(R Z6028 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3158,(R Z6877 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z590,Z4787,(R (R Z7653 u24 24) u88 88),Z590⟩,⟨Z1445,Z5313,Z1445,Z1445⟩,⟨(R u109 Z2363 109),(R Z6400 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,(R (R Z7115 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z7280,Z88⟩,⟨Z972,Z4986,Z7782,Z972⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z289,(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z7435 u80 80),Z289⟩,⟨Z1161,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1161,Z1161⟩,⟨Z1996,(R Z5754 u100 100),Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z6808,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,Z4486,Z7555,Z509⟩,⟨Z1382,(R Z5204 u120 120),Z1382,Z1382⟩,⟨Z2255,Z6172,Z2255,Z2255⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6976 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4838,(R (R Z7676 u24 24) u88 88),(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),Z5345,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2460 u40 40) u64 64),(R (R Z6456 u24 24) u88 88),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3543,Z7138,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R Z7305 u80 80),(R u65 Z127 65)⟩,⟨Z1004,(R (R Z5017 u100 100) u120 120),(R Z7826 u64 64),Z1004⟩,⟨(R Z1760 u100 100),Z5567,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2708 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,Z4204,(R (R Z7460 u64 64) u80 80),Z329⟩,⟨(R Z1199 u88 88),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨Z2990,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4733 u14 14) u78 78),Z7588,(R u107 Z548 107)⟩,⟨Z1407,Z5230,Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R Z6234 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3331,(R Z7021 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z776,(R Z4894 u120 120),(R Z7696 u64 64),Z776⟩,⟨(R u93 Z1497 93),(R Z5380 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R Z7171 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z7209,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4929 u103 103),(R Z7732 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5439 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2549 113),Z6564,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,(R (R Z4052 u14 14) u78 78),Z7378,Z178⟩,⟨Z1042,(R (R (R Z5063 u14 14) u78 78) u100 100),Z1042,Z1042⟩,⟨(R Z1841 u40 40),Z5620,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2784 u120 120),Z6770,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u104 Z383 104),Z4320,(R Z7500 u64 64),(R u104 Z383 104)⟩,⟨Z1333,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1333,Z1333⟩,⟨Z2183,Z5992,Z2183,Z2183⟩,⟨(R u60 Z3066 60),(R Z6855 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z576,(R (R Z4763 u14 14) u78 78),(R (R Z7639 u24 24) u88 88),Z576⟩,⟨Z1427,(R Z5275 u100 100),Z1427,Z1427⟩,⟨Z2329,(R Z6322 u80 80),Z2329,Z2329⟩,⟨Z3437,Z7089,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z7250,(R u1 Z45 1)⟩,⟨Z933,Z4961,Z7757,Z933⟩,⟨(R Z1629 u64 64),Z5501,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4136 u14 14) u78 78),(R (R Z7422 u64 64) u80 80),(R u65 Z239 65)⟩,⟨(R Z1119 u24 24),(R (R Z5083 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,(R Z5676 u120 120),Z1956,Z1956⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6790 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4414,Z7525,Z483⟩,⟨Z1358,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1358,Z1358⟩,⟨(R u107 Z2231 107),Z6062,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6891,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4802,(R (R Z7657 u24 24) u88 88),Z595⟩,⟨Z1453,(R Z5319 u103 103),Z1453,Z1453⟩,⟨(R u45 Z2386 45),Z6412,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3501,Z7119,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,Z7287,(R u1 Z92 1)⟩,⟨Z984,(R Z4994 u103 103),Z7788,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5538 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),(R Z6698 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4164 u14 14) u78 78),(R Z7441 u80 80),(R Z297 u78 78)⟩,⟨(R Z1171 u24 24),(R (R Z5104 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2002 u40 40),(R (R (R Z5764 u100 100) u103 103) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2942,Z6813,Z2942,Z2942⟩⟩,⟨⟨Z518,(R Z4513 u100 100),(R (R Z7568 u24 24) u88 88),Z518⟩,⟨Z1388,(R Z5212 u100 100),Z1388,Z1388⟩,⟨(R u60 Z2259 60),(R (R Z6188 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3306,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4852,(R (R Z7680 u24 24) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5352,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2469 104),(R (R Z6468 u24 24) u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3572,Z7153,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3878,Z7323,Z139⟩,⟨Z1017,(R Z5029 u103 103),(R Z7832 u64 64),Z1017⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R u113 Z2726 113),Z6744,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,(R Z4216 u100 100),(R Z7471 u80 80),Z340⟩,⟨(R u93 Z1286 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,(R (R Z5828 u103 103) u120 120),Z2152,Z2152⟩,⟨(R Z2995 u124 124),Z6833,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z555,Z4739,Z7598,Z555⟩,⟨Z1411,(R Z5239 u103 103),Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6248 u24 24) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,(R Z7030 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z785,(R (R Z4906 u14 14) u78 78),Z7712,Z785⟩,⟨(R u29 Z1501 29),(R Z5392 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z6508,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3632,Z7179,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7191 u80 80),(R u1 Z8 1)⟩,⟨Z796,(R (R (R Z4911 u14 14) u78 78) u100 100),Z7718,Z796⟩,⟨(R u29 Z1509 29),(R Z5408 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z160,Z3883,(R (R Z7341 u24 24) u88 88),Z160⟩,⟨Z1025,(R Z5038 u120 120),Z7840,Z1025⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5594 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2750,Z6751,Z2750,Z2750⟩⟩,⟨⟨(R Z350 u103 103),Z4246,(R (R Z7478 u64 64) u80 80),(R Z350 u103 103)⟩,⟨Z1307,(R (R Z5131 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2164,(R (R Z5906 u24 24) u88 88),Z2164,Z2164⟩,⟨(R u60 Z3003 60),Z6841,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z565,(R Z4747 u120 120),Z7616,Z565⟩,⟨Z1416,Z5251,Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6270,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z7071 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R (R Z7229 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z907,Z4940,Z7738,Z907⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5465 u100 100) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2554 113),Z6578,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4074,(R Z7398 u80 80),(R Z189 u100 100)⟩,⟨(R u93 Z1076 93),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R (R Z5628 u103 103) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2795 63),(R Z6778 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R (R Z7506 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1343,(R (R (R Z5155 u14 14) u78 78) u100 100),Z1343,Z1343⟩,⟨Z2188,Z6006,Z2188,Z2188⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6868 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z581,Z4773,(R (R Z7645 u24 24) u88 88),Z581⟩,⟨(R u60 Z1432 60),(R Z5287 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2335 45),(R (R Z6346 u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,(R Z7106 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,Z7272,(R u65 Z66 65)⟩,⟨Z960,Z4970,(R Z7767 u64 64),Z960⟩,⟨Z1645,Z5521,Z1645,Z1645⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,(R (R Z4144 u14 14) u78 78),(R (R (R Z7428 u24 24) u80 80) u88 88),Z270⟩,⟨(R Z1142 u88 88),(R (R Z5090 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1963 104),(R (R Z5709 u100 100) u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6797,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z499,(R Z4440 u103 103),(R Z7538 u64 64),Z499⟩,⟨Z1370,Z5193,Z1370,Z1370⟩,⟨(R u107 Z2238 107),(R (R Z6122 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3199,(R Z6937 u80 80),Z3199,Z3199⟩⟩,⟨⟨Z606,Z4815,(R (R Z7669 u24 24) u88 88),Z606⟩,⟨(R Z1464 u124 124),(R Z5330 u100 100),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2412 109),Z6436,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,Z7126,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7296 u80 80),(R u1 Z104 1)⟩,⟨Z991,Z5003,Z7818,Z991⟩,⟨Z1734,(R Z5549 u100 100),Z1734,Z1734⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6710 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z308,(R (R (R Z4176 u14 14) u78 78) u120 120),(R Z7447 u80 80),Z308⟩,⟨Z1187,(R (R Z5110 u14 14) u78 78),Z1187,Z1187⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R Z5779 u100 100) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R u60 Z2959 60),(R (R Z6820 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z541,(R Z4556 u100 100),(R (R Z7574 u24 24) u88 88),Z541⟩,⟨Z1393,(R Z5218 u120 120),Z1393,Z1393⟩,⟨(R u107 Z2269 107),Z6208,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6994,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z748,(R Z4872 u120 120),(R (R Z7685 u24 24) u88 88),Z748⟩,⟨(R u93 Z1490 93),(R Z5365 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2484 u80 80),(R (R Z6477 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3591,Z7159,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R Z7196 u80 80),(R u65 Z21 65)⟩,⟨Z802,(R (R Z4916 u14 14) u78 78),(R Z7722 u64 64),Z802⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),Z6542,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z164,Z3974,Z7349,Z164⟩,⟨Z1035,(R Z5052 u120 120),(R Z7845 u64 64),Z1035⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨Z2769,Z6758,Z2769,Z2769⟩⟩,⟨⟨Z354,Z4262,(R (R Z7488 u64 64) u80 80),Z354⟩,⟨Z1316,(R (R (R Z5138 u14 14) u78 78) u100 100),Z1316,Z1316⟩,⟨Z2174,Z5966,Z2174,Z2174⟩,⟨(R (R Z3047 u124 124) u127 127),Z6845,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z569,(R (R Z4754 u14 14) u78 78),(R Z7622 u64 64),Z569⟩,⟨(R u60 Z1420 60),(R Z5258 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R Z6300 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R Z7078 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R (R (R Z7237 u24 24) u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z923,Z4950,Z7750,Z923⟩,⟨(R u93 Z1582 93),Z5476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),(R Z6598 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z4123 u14 14) u78 78),(R Z7405 u80 80),(R Z193 u100 100)⟩,⟨(R u93 Z1088 93),(R (R Z5075 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,(R Z5653 u100 100),Z1943,Z1943⟩,⟨(R u63 Z2804 63),(R Z6782 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R (R Z7510 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1348,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1348,Z1348⟩,⟨(R u107 Z2220 107),Z6020,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z585,Z4779,(R (R Z7649 u24 24) u88 88),Z585⟩,⟨Z1441,(R Z5303 u120 120),Z1441,Z1441⟩,⟨(R u109 Z2358 109),Z6358,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R (R Z7112 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,Z7276,(R u65 Z70 65)⟩,⟨Z969,Z4977,Z7778,Z969⟩,⟨(R (R Z1656 u80 80) u88 88),Z5527,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z6670 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z277,(R (R (R Z4152 u14 14) u78 78) u100 100),(R (R (R Z7432 u24 24) u80 80) u88 88),Z277⟩,⟨Z1146,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨Z1968,(R (R Z5728 u103 103) u120 120),Z1968,Z1968⟩,⟨(R Z2916 u61 61),(R Z6805 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z506 u78 78),Z4462,(R Z7551 u64 64),(R Z506 u78 78)⟩,⟨Z1378,(R Z5198 u100 100),Z1378,Z1378⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3208,(R (R Z6972 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z613 u80 80),Z4824,(R (R Z7673 u24 24) u88 88),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),Z5340,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6450 u24 24) u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3538,Z7131,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7301 u80 80),(R u65 Z118 65)⟩,⟨Z998,(R Z5008 u120 120),(R Z7822 u64 64),Z998⟩,⟨Z1755,(R Z5561 u103 103),Z1755,Z1755⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6733 u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z320,Z4194,(R Z7454 u80 80),Z320⟩,⟨(R Z1196 u88 88),(R (R Z5116 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5792 u103 103) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R (R Z6825 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4634 u103 103) u120 120),Z7581,(R u107 Z545 107)⟩,⟨Z1402,(R Z5225 u100 100),Z1402,Z1402⟩,⟨(R (R Z2294 u100 100) u124 124),Z6228,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3320,Z7016,Z3320,Z3320⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4879 u103 103) u120 120),Z7690,(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5374 u100 100) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,Z7167,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R (R Z7201 u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4923,(R Z7729 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5435 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,Z3998,Z7363,Z172⟩,⟨Z1039,(R (R Z5060 u14 14) u78 78),(R Z7852 u64 64),Z1039⟩,⟨Z1833,(R Z5610 u100 100),Z1833,Z1833⟩,⟨(R Z2781 u120 120),(R Z6764 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4306,Z7494,(R (R Z376 u24 24) u40 40)⟩,⟨Z1328,(R (R Z5143 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2179,(R (R Z5982 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u60 Z3060 60),Z6851,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z573,(R (R (R Z4758 u14 14) u78 78) u100 100),(R (R Z7636 u24 24) u88 88),Z573⟩,⟨Z1424,(R Z5264 u120 120),Z1424,Z1424⟩,⟨(R u109 Z2325 109),(R Z6312 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,(R (R Z7083 u24 24) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z7242,(R u1 Z42 1)⟩,⟨Z930,(R Z4956 u100 100),Z7754,Z930⟩,⟨(R Z1604 u127 127),(R Z5486 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2579 49),Z6636,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4130 u14 14) u78 78),(R Z7416 u80 80),(R u65 Z227 65)⟩,⟨Z1102,(R (R Z5079 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u104 Z1951 104),(R (R Z5664 u100 100) u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6787 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,(R Z4392 u103 103),Z7515,Z459⟩,⟨Z1355,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z1355,Z1355⟩,⟨(R u107 Z2225 107),Z6036,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6880 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z591,(R Z4795 u120 120),(R (R Z7654 u24 24) u88 88),Z591⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2382,(R (R Z6402 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3496,(R (R Z7116 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,Z7281,(R u1 Z89 1)⟩,⟨Z979,Z4991,Z7784,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,Z6693,Z2626,Z2626⟩⟩,⟨⟨Z292,(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7437 u80 80),Z292⟩,⟨Z1167,(R (R Z5100 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1998 u40 40),(R Z5756 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2933 113),Z6809,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4494,(R Z7556 u64 64),(R Z510 u78 78)⟩,⟨Z1383,Z5206,Z1383,Z1383⟩,⟨(R u60 Z2256 60),(R Z6174 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6978 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4839 u100 100),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z5347,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2461 u40 40) u64 64),(R (R Z6458 u24 24) u88 88),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3564,Z7139,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z7308 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1005,(R Z5021 u103 103),Z7828,Z1005⟩,⟨(R Z1761 u100 100),(R Z5568 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2713 113),Z6737,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,Z4206,(R Z7468 u80 80),Z331⟩,⟨Z1200,(R (R Z5120 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2145,(R Z5812 u120 120),Z2145,Z2145⟩,⟨Z2991,Z6829,Z2991,Z2991⟩⟩,⟨⟨Z550,Z4734,Z7590,Z550⟩,⟨Z1408,(R Z5231 u120 120),Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z6238,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,Z7022,Z3333,Z3333⟩⟩,⟨⟨Z782,(R Z4899 u120 120),Z7698,Z782⟩,⟨(R u93 Z1498 93),(R Z5386 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,(R Z7172 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,Z7217,(R u65 Z29 65)⟩,⟨Z883,Z4930,Z7734,Z883⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R Z6566 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z4058,Z7379,Z179⟩,⟨(R u29 Z1044 29),(R (R Z5064 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1844 u40 40),(R Z5621 u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2785,Z6772,Z2785,Z2785⟩⟩,⟨⟨(R u104 Z386 104),Z4322,(R (R Z7501 u24 24) u88 88),(R u104 Z386 104)⟩,⟨Z1335,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z1335,Z1335⟩,⟨Z2184,Z5994,Z2184,Z2184⟩,⟨(R u60 Z3067 60),Z6863,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z577,(R (R (R Z4764 u14 14) u78 78) u120 120),(R (R Z7640 u24 24) u88 88),Z577⟩,⟨(R u60 Z1428 60),Z5278,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),(R Z6324 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,(R (R Z7095 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z7255,(R u65 Z62 65)⟩,⟨Z934,(R Z4962 u120 120),(R Z7758 u64 64),Z934⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5504 u120 120),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6650 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,(R (R Z4138 u14 14) u78 78),(R (R (R Z7423 u24 24) u80 80) u88 88),Z244⟩,⟨Z1128,(R (R (R Z5084 u14 14) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1957,(R Z5682 u103 103),Z1957,Z1957⟩,⟨Z2841,(R (R Z6792 u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z485 u14 14),Z4422,Z7529,(R Z485 u14 14)⟩,⟨Z1359,(R (R Z5176 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u107 Z2232 107),Z6068,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3183 u61 61),Z6894,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z599,Z4804,(R (R Z7658 u24 24) u88 88),Z599⟩,⟨Z1456,Z5322,Z1456,Z1456⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6416,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3503,Z7121,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R Z7289 u64 64),(R u1 Z99 1)⟩,⟨Z985,Z4995,(R Z7790 u64 64),Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5543 u100 100) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2646 60),(R Z6700 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4170 u14 14) u78 78),(R Z7442 u80 80),(R Z298 u78 78)⟩,⟨(R Z1172 u24 24),(R (R (R Z5105 u14 14) u78 78) u100 100),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z2071 104),(R (R Z5766 u100 100) u103 103),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2946,Z6815,Z2946,Z2946⟩⟩,⟨⟨Z524,(R Z4515 u100 100),(R (R Z7569 u24 24) u88 88),Z524⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨Z2260,Z6192,Z2260,Z2260⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6983,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4860 u100 100) u103 103),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5353 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2472 104),(R (R Z6470 u24 24) u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3574,Z7154,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R (R Z7332 u24 24) u88 88),Z141⟩,⟨Z1018,(R Z5031 u103 103),Z7834,Z1018⟩,⟨Z1788,(R Z5582 u120 120),Z1788,Z1788⟩,⟨Z2731,(R Z6747 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z343,(R Z4222 u103 103),(R (R Z7473 u64 64) u80 80),Z343⟩,⟨(R u93 Z1287 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2154,(R (R Z5833 u103 103) u120 120),Z2154,Z2154⟩,⟨(R Z2996 u124 124),Z6834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4740,Z7599,(R u107 Z556 107)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6252,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,(R Z7033 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z786,(R (R Z4907 u14 14) u78 78),Z7713,Z786⟩,⟨(R u29 Z1502 29),(R (R Z5393 u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),Z6512,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,Z7181,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37942 ok37942)
