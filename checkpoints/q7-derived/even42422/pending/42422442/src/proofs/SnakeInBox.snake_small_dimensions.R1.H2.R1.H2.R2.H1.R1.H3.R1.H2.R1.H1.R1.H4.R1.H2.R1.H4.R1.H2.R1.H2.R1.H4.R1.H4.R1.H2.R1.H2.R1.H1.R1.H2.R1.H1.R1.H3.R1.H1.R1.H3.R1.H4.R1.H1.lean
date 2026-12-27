import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s22303 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822284265248361283614) (lf 155653) (lf 155653)) (node (lf 126455515504774) (lf 6124958618387998687240) (lf 126455515504774) (lf 126455515504774)) (node (lf 15906480331) (lf 1099005860212703264) (lf 15906480331) (lf 15906480331)) (lf 141304224719037)) (node (node (lf 13624500363) (lf 1062934733338279944) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9076861008551869251592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401685) (lf 9076861025044543668262) (lf 5973401685) (lf 5973401685)) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 10402267168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 738668407435853838) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 9003056061838852423768) (lf 1892581) (lf 1892581)) (lf 98965710602256)) (node (node (lf 48930482233353) (lf 1130511270958104632) (lf 48930482233353) (lf 48930482233353)) (node (lf 532543) (lf 972859988790083606) (lf 532543) (lf 532543)) (lf 1135037413930401964) (lf 105563719991326))) (node (node (node (lf 4630618117) (lf 7896026214343152943150) (lf 4630618117) (lf 4630618117)) (node (lf 3825508361) (lf 6789077433839769534472) (lf 3825508361) (lf 3825508361)) (node (lf 15034056848) (lf 882795691481890852) (lf 15034056848) (lf 15034056848)) (lf 3162371)) (node (node (lf 918813498284261508) (lf 137998104920076) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 738667307118886924) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493337) (lf 1044943972181000240) (lf 123709622493337) (lf 123709622493337)) (lf 3490127)) (node (node (lf 954862087250813074) (lf 828752501791981604) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 466969) (lf 9002983963562884136974) (lf 466969) (lf 466969)) (node (lf 15638241477) (lf 1153056760509939822) (lf 15638241477) (lf 15638241477)) (lf 9297933711458680799248)) (node (node (lf 7969822186296669536392) (lf 1130533261996294212) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806208975238779568160) (lf 1153040261929697302) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9224480056519836713138) (lf 100067235512366))) (node (node (node (lf 1543577607) (lf 117659958689846) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 6125057697579801018376) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330671253) (lf 7969885242734605287460) (lf 121510330671253) (lf 121510330671253)) (lf 3293453)) (node (node (lf 6420178585566483398790) (lf 137998641659924) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 828739301008605196) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 140753998102576) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 100615582834823) (lf 882796796832153638) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 9002758786880050085908) (lf 1564861) (lf 1564861)) (lf 16040927463) (lf 86871619387416)) (node (node (lf 999903581552459926) (lf 1130533263338471512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565911115702276) (lf 91262686642208) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1135041811574325428) (lf 117659958689846))) (node (node (node (lf 1122313) (lf 738675560167014408) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 972852292208689160) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881943) (lf 1044926379994775590) (lf 122610110881943) (lf 122610110881943)) (lf 3277089)) (node (node (lf 26940249612297) (lf 1130493676490096662) (lf 26940249612297) (lf 26940249612297)) (node (lf 101717107957911) (lf 9003074034455920082956) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321375) (lf 1153049060304551992) (lf 15101321375) (lf 15101321375)) (lf 3391869)) (node (node (lf 1253401) (lf 108862053597232) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 82466593570838) (lf 4362575925) (lf 4362575925)) (lf 15906726059) (lf 95667712540696)) (node (node (lf 10773348927599370608644) (lf 1130537662861443182) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1777861) (lf 1044936275599491104) (lf 1777861) (lf 1777861)) (lf 7986913337) (lf 1753174)))) (node (node (node (node (lf 1138821) (lf 138549069316126) (lf 1138821) (lf 1138821)) (node (lf 3825524773) (lf 7969633025762309292040) (lf 3825524773) (lf 3825524773)) (node (lf 13758931085) (lf 140753461166112) (lf 13758931085) (lf 13758931085)) (lf 9335178535360133824700)) (node (node (lf 9887652990688889487364) (lf 1098963530357309448) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477615) (lf 639588115048153100) (lf 4362477615) (lf 4362477615)) (node (lf 5973401625) (lf 891813885987192880) (lf 5973401625) (lf 5973401625)) (lf 3195205)) (node (node (lf 10182981059645284720658) (lf 138003205521440) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 4362543159) (lf 1071934784022118414) (lf 4362543159) (lf 4362543159)) (node (lf 1990887) (lf 9076861052532334362712) (lf 1990887) (lf 1990887)) (lf 116557896908816)) (node (node (lf 84122774184073) (lf 1130531062167699512) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 7305739397988488773654) (lf 4228243487) (lf 4228243487)) (lf 16040935654) (lf 123155906297886))) (node (node (node (lf 10000343173) (lf 116559910174766) (lf 10000343173) (lf 10000343173)) (node (lf 7046897713) (lf 1153003977105915912) (lf 7046897713) (lf 7046897713)) (node (lf 14295916691) (lf 1062939679261065252) (lf 14295916691) (lf 14295916691)) (lf 3416479)) (node (node (lf 1171471) (lf 1062934733606715404) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 1044912086343483404) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 1062968266563715120) (lf 761939) (lf 761939)) (lf 3359063)) (node (node (lf 1237015) (lf 972867689868099620) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 9003083042754686468110) (lf 106115288703129) (lf 106115288703129)) (lf 15906676901) (lf 7822203192758487072784)) (node (node (lf 1302683) (lf 1130522267014070342) (lf 1302683) (lf 1302683)) (node (lf 141300197744825) (lf 1153055655092715542) (lf 141300197744825) (lf 141300197744825)) (lf 7852433461) (lf 117659421818926))) (node (node (node (lf 4764917767) (lf 9298113881832055013440) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 8560027915313891016712) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406036) (lf 9002983975657512042532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490065)) (node (node (lf 783713206245908614) (lf 1130504671472320532) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 1098955282677366796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 8560181064089500958776) (lf 6510321749) (lf 6510321749)) (lf 3244397)) (node (node (lf 118208171532435) (lf 1130522264866586662) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 1098959680723877908) (lf 2056381) (lf 2056381)) (lf 16577847527) (lf 100065759117336)) (node (node (lf 35736342749209) (lf 140754334449752) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026937276964839556) (lf 1071947978161569824) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986667575) (lf 116561118134336))) (node (node (node (lf 10268778631) (lf 85221278351368) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122169870) (lf 1098953083654111240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 7969822193439333613606) (lf 118211661586583) (lf 118211661586583)) (lf 3457325)) (node (node (lf 79724190736521) (lf 891797948437413910) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505339063) (lf 747675606019473422) (lf 135802505339063) (lf 135802505339063)) (node (lf 193520556802136) (lf 9076870042139403075640) (lf 193520556802136) (lf 193520556802136)) (lf 3539325)) (node (node (lf 48929945346069) (lf 127553751547952) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107765) (lf 1044917583901622294) (lf 8389107765) (lf 8389107765)) (lf 1941613) (lf 9297978751853001097240)) (node (node (lf 125356406571173) (lf 5239505895649074839560) (lf 125356406571173) (lf 125356406571173)) (node (lf 1777801) (lf 1107993268392067104) (lf 1777801) (lf 1777801)) (lf 7852597337) (lf 7084324430306089467934)))) (node (node (node (node (lf 1204363) (lf 7896017206044386557996) (lf 1204363) (lf 1204363)) (node (lf 3288653833) (lf 9002650693891923230728) (lf 3288653833) (lf 3288653833)) (node (lf 7449665551) (lf 747687701318516772) (lf 7449665551) (lf 7449665551)) (lf 210014640652350)) (node (node (lf 95117487743115) (lf 140747891343368) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 7305550241306580729868) (lf 3288702993) (lf 3288702993)) (node (lf 12691792317210438565912) (lf 1071957873766367280) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3342661)) (node (node (lf 117108257235091) (lf 134150821412896) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543157) (lf 8560117990604973473806) (lf 4362543157) (lf 4362543157)) (node (lf 7315726437) (lf 1153056759033544792) (lf 7315726437) (lf 7315726437)) (lf 138548129792016)) (node (node (lf 119309428007063) (lf 1130538758749208632) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 1153029266813255702) (lf 12953575599) (lf 12953575599)) (lf 131407344877742) (lf 100067101294636))) (node (node (node (lf 11074117765) (lf 9298023803242437673012) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 828737101985218568) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 7305739405685070168100) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 3154370575) (lf 85221680873486) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 140746883858444) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810643) (lf 1062977062656868400) (lf 1810643) (lf 1810643)) (lf 3277145)) (node (node (lf 47832447049751) (lf 1071946881670430756) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532881048) (lf 1153003977911222292) (lf 105565532881048) (lf 105565532881048)) (lf 9003074085041038983332) (lf 7084369458605781860368)) (node (node (lf 18144022421519) (lf 1130533262130511942) (lf 18144022421519) (lf 18144022421519)) (node (lf 1153027620231151800) (lf 828752495148040224) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 134706483601589) (lf 105565196386356))) (node (node (node (lf 11208302727) (lf 1130480481410842632) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 747672308155727880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 9076843009546522525732) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 18143082831885) (lf 1130531059751780372) (lf 18143082831885) (lf 18143082831885)) (node (lf 1499191) (lf 8707691942095406694412) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 8707836081472738623544) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 118209782210711) (lf 1071947981182058534) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 8560181044298291658772) (lf 2056383) (lf 2056383)) (lf 16577781927) (lf 117657945423896)) (node (node (lf 53330676293663) (lf 1130534363923857512) (lf 53330676293663) (lf 53330676293663)) (node (lf 14430036103) (lf 127550328537120) (lf 14430036103) (lf 14430036103)) (lf 135805928259798) (lf 138551351017536))) (node (node (node (lf 10268844169) (lf 882790748243132424) (lf 10268844169) (lf 10268844169)) (node (lf 131403384971431) (lf 8560117987306438590472) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 8560172046994641551398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359031)) (node (node (lf 79724123619464) (lf 1062934734277804054) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 972855590743441422) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556769312) (lf 9076843027138708570180) (lf 193520556769312) (lf 193520556769312)) (lf 3441023)) (node (node (lf 48929945346057) (lf 130852286480432) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980123837) (lf 738672805482364950) (lf 16980123837) (lf 16980123837)) (lf 130307900154029) (lf 7896161310237346398232)) (node (node (lf 1368103) (lf 630578717843881992) (lf 1368103) (lf 1368103)) (node (lf 630859) (lf 1107994367903711264) (lf 630859) (lf 630859)) (lf 1693418338862694456) (lf 7084333437505344225310)))) (node (node (node (node (lf 1409359877) (lf 7896125292435443646508) (lf 1409359877) (lf 1409359877)) (node (lf 7046750217) (lf 6789068426640514777096) (lf 7046750217) (lf 7046750217)) (node (lf 183625824387086) (lf 9002758795676143108132) (lf 183625824387086) (lf 183625824387086)) (lf 141304157438144)) (node (node (lf 112709673787525) (lf 137998104789004) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 8781289767206029213708) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 1044942872669356080) (lf 15101272279) (lf 15101272279)) (lf 3375437)) (node (node (lf 117110136316053) (lf 747687708499165220) (lf 117110136316053) (lf 117110136316053)) (node (lf 466997) (lf 7969885230639977381902) (lf 466997) (lf 466997)) (node (lf 7852564549) (lf 1153055660595642472) (lf 7852564549) (lf 7852564549)) (lf 6715389541134645952528)) (node (node (lf 119309428007049) (lf 1130522266879852612) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819226783) (lf 8560262110191096102934) (lf 12819226783) (lf 12819226783)) (lf 16443662547) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 1071931485487104008) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 9076626836764408348708) (lf 64327135043605) (lf 64327135043605)) (lf 3178765)) (node (node (lf 96216999387271) (lf 1044920335231418382) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859493557) (lf 7969732107153134878732) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827019) (lf 140753058463792) (lf 1827019) (lf 1827019)) (lf 3408225)) (node (node (lf 118207768879251) (lf 91269867372582) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 1062930883167911956) (lf 516139) (lf 516139)) (lf 7449927751) (lf 9298023783451228373008)) (node (node (lf 105014031999119) (lf 140754334302278) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 1062939679260966944) (lf 1613893) (lf 1613893)) (lf 1135041812513980628) (lf 138550545711156))) (node (node (node (lf 13355835527) (lf 698140414741495816) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9002758780282980319240) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 1153051257985663012) (lf 65426780905495) (lf 65426780905495)) (lf 3440927)) (node (node (lf 26940249612303) (lf 1130538756333289492) (lf 26940249612303) (lf 26940249612303)) (node (lf 93696104730989123407855638) (lf 8707836057283482812428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 8707908139066776682552) (lf 14832804045) (lf 14832804045)) (lf 3539321)) (node (node (lf 7896026205551489900690) (lf 140754334040102) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1400987) (lf 1153049057888632852) (lf 1400987) (lf 1400987)) (lf 15638249700) (lf 7084261376612771282968)) (node (node (lf 53330676293649) (lf 140754334580840) (lf 53330676293649) (lf 53330676293649)) (node (lf 1777863) (lf 135247849455648) (lf 1777863) (lf 1777863)) (lf 135805122822326) (lf 138552156323916))) (node (node (node (lf 11476770955) (lf 972862740790706184) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1153040260990173192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 9002983976757023670310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 14161191059) (lf 90170355646496) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1098956382188863502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821469) (lf 9003056051943247773766) (lf 17248821469) (lf 17248821469)) (lf 83572547584016)) (node (node (lf 31337759285257) (lf 138005219033136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1153011674626949142) (lf 1564735) (lf 1564735)) (lf 139104127393965) (lf 94568603549726)) (node (node (lf 127005875364007) (lf 8781280757807751200776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1071975465952673824) (lf 1679437) (lf 1679437)) (lf 2072701) (lf 9297969747952281223198))))) (node (node (node (node (node (lf 90119) (lf 105563719991326) (lf 90119) (lf 90119)) (node (lf 126456052375686) (lf 639585917098639368) (lf 126456052375686) (lf 126456052375686)) (node (lf 13758980237) (lf 1108013059601661984) (lf 13758980237) (lf 13758980237)) (lf 141304224653501)) (node (node (lf 7453250302387237781643) (lf 1130533257969762312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 9003083039456151584776) (lf 3288719405) (lf 3288719405)) (node (lf 48934106603545) (lf 9003083055948826001446) (lf 48934106603545) (lf 48934106603545)) (lf 3522881)) (node (node (lf 1220629) (lf 16844718112) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 747675606690611214) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 9076843038133824847960) (lf 1925349) (lf 1925349)) (lf 100065222246416)) (node (node (lf 48932092911641) (lf 1130512370469748792) (lf 48932092911641) (lf 48932092911641)) (node (lf 4228309039) (lf 1071939182068629526) (lf 4228309039) (lf 4228309039)) (lf 1135037413527748780) (lf 112160789856286))) (node (node (node (lf 4630683653) (lf 7896071250339426730030) (lf 4630683653) (lf 4630683653)) (node (lf 7046897701) (lf 7969669054559328321544) (lf 7046897701) (lf 7046897701)) (node (lf 5839167571) (lf 891802890870849572) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 918828891648401546) (lf 828747552983023628) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308953267) (lf 76969035431948) (lf 16308953267) (lf 16308953267)) (node (lf 14564368537) (lf 1071965570347876400) (lf 14564368537) (lf 14564368537)) (lf 3539279)) (node (node (lf 7822230218758660702340) (lf 882795697320525860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 9076770939857856561166) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638241445) (lf 1153056760912593012) (lf 15638241445) (lf 15638241445)) (lf 6641611572038928285712)) (node (node (lf 972878684850667656) (lf 1071964473856475204) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806208975238779502624) (lf 9076843001849941131286) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 2007157) (lf 105564793733166))) (node (node (node (lf 4764803079) (lf 9298122883533751631926) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 738665108900970504) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 8560181053094384680996) (lf 134704470204565) (lf 134704470204565)) (lf 3162383)) (node (node (lf 711647915559436422) (lf 738675560972320788) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 972854491231944716) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 7305793459875714990136) (lf 1728667) (lf 1728667)) (lf 3539297)) (node (node (lf 118207768879239) (lf 891803996086911014) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 828743699055116308) (lf 1548467) (lf 1548467)) (lf 16577798375) (lf 94568200896536)) (node (node (lf 999903581552459918) (lf 1130534362850115672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14295867589) (lf 828753594659684384) (lf 14295867589) (lf 14295867589)) (lf 2023543) (lf 1490998))) (node (node (node (lf 1677860873) (lf 1130493675550572552) (lf 1677860873) (lf 1677860873)) (node (lf 91276186993368266130636814) (lf 1044909887320358920) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441649815) (lf 1098969576328527910) (lf 119311441649815) (lf 119311441649815)) (lf 3309861)) (node (node (lf 10035172900632860393480) (lf 747682760361295894) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 7305586271203111387150) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967038111) (lf 8781713129760258621496) (lf 14967038111) (lf 14967038111)) (lf 3416479)) (node (node (lf 18143619768341) (lf 138001997414448) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575917) (lf 828744798566613014) (lf 4362575917) (lf 4362575917)) (lf 16040943819) (lf 6715425574329711493144)) (node (node (lf 99517413499013) (lf 140754334629998) (lf 99517413499013) (lf 99517413499013)) (node (lf 1908933) (lf 1098979471933243424) (lf 1908933) (lf 1908933)) (lf 7986815065) (lf 138552827412566)))) (node (node (node (node (lf 1204357) (lf 6641611587432091074604) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 8559928836122088685576) (lf 2617548809) (lf 2617548809)) (node (lf 15906480269) (lf 1108019656671526944) (lf 15906480269) (lf 15906480269)) (lf 25636552814)) (node (node (lf 9887797105876965343236) (lf 1130537656016338952) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719377) (lf 6051171644292049518604) (lf 3288719377) (lf 3288719377)) (node (lf 6510288981) (lf 972878680487821360) (lf 6510288981) (lf 6510288981)) (lf 3227973)) (node (node (lf 83418980840614172431630340) (lf 127553751547936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 1098956382188994574) (lf 4362543159) (lf 4362543159)) (node (lf 1990891) (lf 9076870059731589120088) (lf 1990891) (lf 1990891)) (lf 117657408552976)) (node (node (lf 101715094462613) (lf 1062950677531951160) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 7969822184643240591382) (lf 516143) (lf 516143)) (lf 131407344877742) (lf 1294366))) (node (node (node (lf 11074084997) (lf 117659421818926) (lf 11074084997) (lf 11074084997)) (node (lf 7046832137) (lf 738665108095631368) (lf 7046832137) (lf 7046832137)) (node (lf 16309215443) (lf 1098968476816900132) (lf 16309215443) (lf 16309215443)) (lf 3449251)) (node (node (lf 25840603766799) (lf 1130533258238197772) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 1062926485121400844) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761931) (lf 1071975465952673840) (lf 761931) (lf 761931)) (lf 3424599)) (node (node (lf 30238650343447) (lf 1130522264732368932) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845495992472) (lf 9076897040647423164430) (lf 864792845495992472) (lf 864792845495992472)) (lf 16443547845) (lf 95667175669776)) (node (node (lf 1269907) (lf 1044943975603830854) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 1153056754604359702) (lf 141300197728441) (lf 141300197728441)) (lf 68727329169461) (lf 1425454))) (node (node (node (lf 4765048839) (lf 9298122900026426048596) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 9002749773083725561864) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 9076770951952484466724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522833)) (node (node (lf 783713206178758790) (lf 1130512368053829652) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 1107962482066325516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 9002902921859335503928) (lf 6510321741) (lf 6510321741)) (lf 3309933)) (node (node (lf 118209782145171) (lf 1044926383417786406) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 7305739396888977145876) (lf 1564851) (lf 1564851)) (lf 16040911047) (lf 105563317338136)) (node (node (lf 53328528793625) (lf 1062977065811017832) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 1107976775717404704) (lf 1630279) (lf 1630279)) (lf 7986667575) (lf 117660629778496))) (node (node (node (lf 84122371432581) (lf 137997836484616) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122137102) (lf 1107960283043069960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164759) (lf 8560118003799113007142) (lf 135804116164759) (lf 135804116164759)) (lf 3359023)) (node (node (lf 9731956877) (lf 1130522263792844822) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 78068547059726) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401323098144) (lf 9076897063737167347768) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359103)) (node (node (lf 18143619768329) (lf 138004279394352) (lf 18143619768329) (lf 18143619768329)) (node (lf 8389107757) (lf 1071939182068498454) (lf 8389107757) (lf 8389107757)) (lf 68726792233005) (lf 7527136356769936703512)) (node (node (lf 125355869642884) (lf 630578716770140168) (lf 125355869642884) (lf 125355869642884)) (node (lf 1908873) (lf 140750642249760) (lf 1908873) (lf 1908873)) (lf 7852597305) (lf 7527046288075924013086)))) (node (node (node (node (lf 80273610948740) (lf 98967589650476) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046832167) (lf 9076437670186895654920) (lf 7046832167) (lf 7046832167)) (node (lf 183625824419910) (lf 6789149506826970382372) (lf 183625824419910) (lf 183625824419910)) (lf 141304224555201)) (node (node (lf 112709673787531) (lf 140754333794312) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605713) (lf 7969633027961332547596) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709622509781) (lf 1098979471933243440) (lf 123709622509781) (lf 123709622509781)) (lf 3162439)) (node (node (lf 117110136283283) (lf 135250333057056) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 8781478919489890746382) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852597349) (lf 9076861061328427384936) (lf 7852597349) (lf 7852597349)) (lf 6346391609265000529936)) (node (node (lf 101715094446217) (lf 140754334187576) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 8560181045397803286550) (lf 12953575583) (lf 12953575583)) (lf 1990771) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 7896125296833490157620) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 972852292208558088) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 7969822192339821985828) (lf 64327403610181) (lf 64327403610181)) (lf 3178761)) (node (node (lf 81604190059559036492267526) (lf 747682759824424974) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322573477) (lf 6125057699778824273932) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 1071984262045827120) (lf 2056413) (lf 2056413)) (lf 3359067)) (node (node (lf 84022336846697872777953286) (lf 1098968479434702884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516157) (lf 81367081943060) (lf 516157) (lf 516157)) (lf 1892455) (lf 100065222246416)) (node (node (lf 10551816850933027127318) (lf 1130534361642156102) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 140750441922748) (lf 891802890870751264) (lf 140750441922748) (lf 140750441922748)) (lf 139104664461525) (lf 112162266251316))) (node (node (node (lf 13355786375) (lf 698136016694919176) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674252) (lf 6789149491433807593480) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254343) (lf 1153049058962374692) (lf 65426915254343) (lf 65426915254343)) (lf 3162391)) (node (node (lf 26939175854093) (lf 1062934734143586324) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508503) (lf 9002839847275296391180) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305045) (lf 8781623057767711047736) (lf 15101305045) (lf 15101305045)) (lf 3424633)) (node (node (lf 118209782145159) (lf 1130537658029604902) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 9002983966861419020308) (lf 1466539) (lf 1466539)) (lf 15503777959) (lf 123155503644696)) (node (node (lf 35736342700049) (lf 1130537662458789992) (lf 35736342700049) (lf 35736342700049)) (node (lf 126458200121478) (lf 129749620228128) (lf 126458200121478) (lf 126458200121478)) (lf 135805928259766) (lf 116561923440716))) (node (node (node (lf 684626317392527492) (lf 1130511267736879112) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 1153022668803866632) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191327264458147414166) (lf 7969885243834116915238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424567)) (node (node (lf 1543675923) (lf 1071941933532561430) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 1044913185855111182) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101321433) (lf 8560262136579375169606) (lf 15101321433) (lf 15101321433)) (lf 3473791)) (node (node (lf 18143619751945) (lf 134150821412912) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058221) (lf 7305649325995941199894) (lf 12685058221) (lf 12685058221)) (lf 139104127590605) (lf 116558433779736)) (node (node (lf 3691372583) (lf 7969624018563054534664) (lf 3691372583) (lf 3691372583)) (node (lf 15772262603) (lf 140750776483872) (lf 15772262603) (lf 15772262603)) (lf 2072827) (lf 7895990176750040891422)))) (node (node (node (node (lf 4630585349) (lf 6715425586424339398702) (lf 4630585349) (lf 4630585349)) (node (lf 3825606693) (lf 7969660047360073564168) (lf 3825606693) (lf 3825606693)) (node (lf 1843405) (lf 9076545771971115532324) (lf 1843405) (lf 1843405)) (lf 141304157438144)) (node (node (lf 112711552868493) (lf 738675560435449868) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 666609712812425228) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509721) (lf 1071964470836232240) (lf 123709622509721) (lf 123709622509721)) (lf 3490125)) (node (node (lf 117110136283269) (lf 1130494776941264932) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639449) (lf 9076689875064563744782) (lf 3825639449) (lf 3825639449)) (node (lf 6778560549) (lf 1153056760107286632) (lf 6778560549) (lf 6778560549)) (lf 7084324422609508073488)) (node (node (lf 828746454143238280) (lf 1044942876092203076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 8781623039076013375510) (lf 1581121) (lf 1581121)) (lf 16443662515) (lf 123156845821996))) (node (node (node (lf 7231862348606289805445) (lf 7822284278442500816950) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1098953083653980168) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 1153022670682914852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195149)) (node (node (lf 96217938927759) (lf 1062934733740933134) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 8560027917512914272268) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 1108015258624950320) (lf 2056415) (lf 2056415)) (lf 3440993)) (node (node (lf 87421443301511) (lf 137999849750566) (lf 87421443301511) (lf 87421443301511)) (node (lf 516123) (lf 1107966880112705556) (lf 516123) (lf 516123)) (lf 7449927719) (lf 112159850332176)) (node (node (lf 122606218043535) (lf 1044953871208480856) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463857246212) (lf 1098968476816801824) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1135041812513980596) (lf 105565330604086))) (node (node (node (lf 11208417415) (lf 1130485978969063432) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 9076545756577952743432) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104419557713788998) (lf 9076870031144286797860) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3473695)) (node (node (lf 18143082815497) (lf 140754333892628) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104703966975552176150) (lf 9002983962463372509196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980353237) (lf 8781695115361749106744) (lf 16980353237) (lf 16980353237)) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 101165472088112) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 1153055654958497812) (lf 2056363) (lf 2056363)) (lf 7449976939) (lf 7526983234382605828120)) (node (node (lf 10625612834976808763408) (lf 1099008061853302892) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1908935) (lf 17180262432) (lf 1908935) (lf 1908935)) (lf 1112522164304265398) (lf 117661971955796))) (node (node (node (lf 13624254603) (lf 1130522262853320712) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 9003056017858387312648) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 9076770953051996094502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375425)) (node (node (lf 12013723795) (lf 137999715434528) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1107963581577822222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821465) (lf 9076843028238220197958) (lf 17248821465) (lf 17248821465)) (lf 86871082516496)) (node (node (lf 48929945329673) (lf 17181138992) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 9076545764274534137878) (lf 4362592311) (lf 4362592311)) (lf 1135037413930598604) (lf 95668115193886)) (node (node (lf 127005338427527) (lf 9002641686692668473352) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 1098997064119549984) (lf 59928551661581) (lf 59928551661581)) (lf 1711436585662906428) (lf 7084369466302363254814))))) (node (node (node (node (node (lf 1161938600137375748) (lf 112160789856286) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981531652230) (lf 6789041405042750504968) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 140753058463776) (lf 130305886871693) (lf 130305886871693)) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 1071941932593037320) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 9076870015751124008968) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288983) (lf 9076870032243798425638) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 29138736029715) (lf 138001057775648) (lf 29138736029715) (lf 29138736029715)) (node (lf 3825655861) (lf 828740400520232974) (lf 3825655861) (lf 3825655861)) (node (lf 1990885) (lf 1153049062452035672) (lf 1990885) (lf 1990885)) (lf 105562780467216)) (node (node (lf 48932092846089) (lf 1130522266074546232) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309023) (lf 1107967979624464406) (lf 4228309023) (lf 4228309023)) (lf 1957999) (lf 116558836432926))) (node (node (node (lf 4630814725) (lf 105564793733166) (lf 4630814725) (lf 4630814725)) (node (lf 7046733833) (lf 8781325793804024987656) (lf 7046733833) (lf 7046733833)) (node (lf 14430150867) (lf 972867685371478052) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 918828891447050372) (lf 1044920335097200652) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089971177462849682) (lf 882782497342226444) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15101272217) (lf 1107994367903711280) (lf 15101272217) (lf 15101272217)) (lf 3375445)) (node (node (lf 954862087049461892) (lf 891802896575283236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974297) (lf 9003056021156922195982) (lf 101717107974297) (lf 101717107974297)) (lf 16443613413) (lf 7084333429808762830864)) (node (node (lf 972878684850651272) (lf 1130537660042870852) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11806208975238511067168) (lf 1153049058022850582) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8389566549) (lf 112161863598126))) (node (node (node (lf 1543626759) (lf 7896125303430559924288) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 6789140484234552836104) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9003002018649834406084) (lf 9076689887159191650340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535)) (node (node (lf 783705509597364358) (lf 747682760227078164) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 1044912086343614476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 9076680890955053170744) (lf 1663131) (lf 1663131)) (lf 3162467)) (node (node (lf 118209782161559) (lf 1130512369261789222) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 1044916484390125588) (lf 1548459) (lf 1548459)) (lf 15638257863) (lf 95667712540696)) (node (node (lf 8191210140077751713934) (lf 1130537661385048152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295801989) (lf 972868784883023904) (lf 14295801989) (lf 14295801989)) (lf 974935) (lf 138550679928886))) (node (node (node (lf 9739988966106397196292) (lf 747682759421771784) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91277957943850287122169894) (lf 1062924286098276360) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415255) (lf 140748628820006) (lf 135804250415255) (lf 135804250415255)) (lf 3162407)) (node (node (lf 10035244966473436872712) (lf 85222217875478) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 105015777091751) (lf 7969669057857863204878) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 9003074058645175894072) (lf 1843297) (lf 1843297)) (lf 3441021)) (node (node (lf 13745439023113) (lf 118757658394672) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 891795194289324054) (lf 8389140541) (lf 8389140541)) (lf 15772246187) (lf 7084360455804573614104)) (node (node (lf 125906229502117) (lf 140754334679156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613961) (lf 1107986671322202144) (lf 1613961) (lf 1613961)) (lf 7986815033) (lf 1835104)))) (node (node (node (node (lf 1138823) (lf 7527055302971760164908) (lf 1138823) (lf 1138823)) (node (lf 7046750245) (lf 8707502788712033533960) (lf 7046750245) (lf 7046750245)) (node (lf 8707854107422429315212) (lf 140753863868448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 25636552766)) (node (node (lf 81000834017446539126980612) (lf 1107970729612066824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622097) (lf 639588116121894924) (lf 35737416622097) (lf 35737416622097)) (node (lf 5973385241) (lf 1044936275599491120) (lf 5973385241) (lf 5973385241)) (lf 3260741)) (node (node (lf 10182981059645284720644) (lf 138004279394336) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 466999) (lf 1107963581577953294) (lf 466999) (lf 466999)) (node (lf 133056612319460) (lf 9076897081329353392216) (lf 133056612319460) (lf 133056612319460)) (lf 123154966773776)) (node (node (lf 119307280507029) (lf 1071957876786708536) (lf 119307280507029) (lf 119307280507029)) (node (lf 516127) (lf 9076626829067826954262) (lf 516127) (lf 516127)) (lf 16040935598) (lf 138549069316126))) (node (node (node (lf 13221568645) (lf 7084369478396991160372) (lf 13221568645) (lf 13221568645)) (node (lf 7046897673) (lf 747672307484590088) (lf 7046897673) (lf 7046897673)) (node (lf 14430134419) (lf 1107975676205858852) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 2080514063) (lf 1071941932861472780) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025198314593222676) (lf 1098955282677235724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1558296054108602394) (lf 1098997064119550000) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3490135)) (node (node (lf 47830836387863) (lf 1044925283906158628) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717040857240) (lf 675621310113693716) (lf 101717040857240) (lf 101717040857240)) (lf 16443547813) (lf 7822230214356251344912)) (node (node (lf 1269899) (lf 1130531063107223622) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 747687700647411744) (lf 106115624304824) (lf 106115624304824)) (lf 139104664576213) (lf 138550143057966))) (node (node (node (lf 9597689991) (lf 138552693194836) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 9076536749378697986056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 8707908128071660404772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 1187857) (lf 1130522263658627092) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 7969822179145682452492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 9076689898154307928120) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 100615985488007) (lf 1130531060959739942) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 7969822183543728963604) (lf 1564843) (lf 1564843)) (lf 16040911015) (lf 112160387203096)) (node (node (lf 35736342749201) (lf 1130533264412213352) (lf 35736342749201) (lf 35736342749201)) (node (lf 1468229559387742214) (lf 140748628738080) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 135805995245751) (lf 123158187999296))) (node (node (node (lf 9731907717) (lf 828747552714588168) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943849737030778894) (lf 140746615554056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068487) (lf 9076626837863919976486) (lf 135804653068487) (lf 135804653068487)) (lf 3457327)) (node (node (lf 9731956873) (lf 1044920335768289302) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 882783596853854222) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401323098144) (lf 8560181070686570725444) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3383707)) (node (node (lf 48930482233367) (lf 129752774836272) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559221) (lf 1107967979624333334) (lf 12953559221) (lf 12953559221)) (lf 13429720636300764741676) (lf 7896071238244798824472)) (node (node (lf 125356406513796) (lf 6051162634893771505672) (lf 125356406513796) (lf 125356406513796)) (node (lf 1044953874094915720) (lf 972886377069330464) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 7852466233) (lf 94568603549726)))) (node (node (node (node (lf 1089541) (lf 7084369473998944649260) (lf 1089541) (lf 1089541)) (node (lf 3825524745) (lf 5534689829625983565832) (lf 3825524745) (lf 3825524745)) (node (lf 183623408467982) (lf 7969741127546529169444) (lf 183623408467982) (lf 183623408467982)) (lf 17249042656)) (node (node (lf 112711552835723) (lf 698136016963354636) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 8559928838321111941132) (lf 4362477585) (lf 4362477585)) (node (lf 14564384981) (lf 1107986671322202160) (lf 14564384981) (lf 14564384981)) (lf 3211591)) (node (node (lf 99516071190661) (lf 17181138976) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 9002839848374808018958) (lf 4362543157) (lf 4362543157)) (node (lf 7047258181) (lf 9076870068527682142312) (lf 7047258181) (lf 7047258181)) (lf 6715326490739862650896)) (node (node (lf 119307280490633) (lf 891820488761327684) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 9002902903167637831702) (lf 12819292335) (lf 12819292335)) (lf 7986913395) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 112162266251316) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 1044909887320227848) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 8560118002699601379364) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 87420906365067) (lf 85221681004558) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 738667307924226060) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 1099005860212703280) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 87421443301523) (lf 1107975678689460260) (lf 87421443301523) (lf 87421443301523)) (node (lf 499763) (lf 828743699054985236) (lf 499763) (lf 499763)) (lf 7047274567) (lf 7822284257551779889168)) (node (node (lf 10551816850933027127310) (lf 1130537660177088582) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 140750441922744) (lf 972867685371379744) (lf 140750441922744) (lf 140750441922744)) (lf 139104664461493) (lf 116560312827956))) (node (node (node (lf 10134610055) (lf 698139315229851656) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 7969741112153366380552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 8781713118765142343716) (lf 48934106488855) (lf 48934106488855)) (lf 3424537)) (node (node (lf 18143082831881) (lf 1130533258775068692) (lf 18143082831881) (lf 18143082831881)) (node (lf 65424633159703) (lf 9076626823570268815372) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 9002983986652628320312) (lf 15101305037) (lf 15101305037)) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 1130538757541249062) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 9003056024455457079316) (lf 1466523) (lf 1466523)) (lf 9076870068535266164902) (lf 1245208)) (node (node (lf 53328528744465) (lf 1108013062084804712) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630405) (lf 130849266073632) (lf 1630405) (lf 1630405)) (lf 135805928128694) (lf 117661435084876))) (node (node (node (lf 1006739467) (lf 891797947497889800) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 8781623031379431981064) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 8560181054193896308774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522871)) (node (node (lf 10134659219) (lf 1130537656955863062) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1062927584633028622) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821471) (lf 9002983994349209714758) (lf 17248821471) (lf 17248821471)) (lf 3506559)) (node (node (lf 31338296188949) (lf 138005084799024) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091061) (lf 7969732112650693017622) (lf 16980091061) (lf 16980091061)) (lf 139104127590573) (lf 117657945423896)) (node (node (lf 10847144912193109417990) (lf 8559919828922833928200) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758980235) (lf 1044953867785797664) (lf 13758980235) (lf 13758980235)) (lf 2056435) (lf 95668115193886)))) (node (node (node (node (lf 1409392645) (lf 7822230230848925761582) (lf 1409392645) (lf 1409392645)) (node (lf 3288637449) (lf 1153002877594271752) (lf 3288637449) (lf 3288637449)) (node (lf 1679505) (lf 1153012775078117412) (lf 1679505) (lf 1679505)) (lf 17248813248)) (node (node (lf 112711552835717) (lf 747682759690207244) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 9076473701182937939980) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 1098986069003108400) (lf 14564384921) (lf 14564384921)) (lf 3359055)) (node (node (lf 810731505810817156) (lf 90170355744804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532537) (lf 8560262105793049591822) (lf 532537) (lf 532537)) (node (lf 15906709733) (lf 9076897092324469669996) (lf 15906709733) (lf 15906709733)) (lf 7822194185559232315408)) (node (node (lf 972861642219094152) (lf 1130531062973005892) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953509409) (lf 9002983967960930648086) (lf 35737953509409) (lf 35737953509409)) (lf 16577880243) (lf 1409068))) (node (node (node (lf 1105927) (lf 7896071254737473241142) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 1107960283042938888) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 8560172045895129923620) (lf 117112149942421) (lf 117112149942421)) (lf 3244301)) (node (node (lf 96217938911371) (lf 1071941932995690510) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 747674507178983436) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 1099009158747635760) (lf 1826971) (lf 1826971)) (lf 3473761)) (node (node (lf 100615985504407) (lf 828753601303609382) (lf 100615985504407) (lf 100615985504407)) (node (lf 417835) (lf 140747420729364) (lf 417835) (lf 417835)) (lf 7986798663) (lf 9298113855443775946768)) (node (node (lf 855771350710796430) (lf 1130531064315183192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1459221259950268420) (lf 1107975676205760544) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1135041812513849524) (lf 112162400469046))) (node (node (node (lf 13355901063) (lf 85221278220296) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 1153012773199069192) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104419557713788950) (lf 828753594659766310) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3490079)) (node (node (lf 26939175837705) (lf 137998775877654) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 9003056020057410568204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353229) (lf 9003056044246666379320) (lf 16980353229) (lf 16980353229)) (lf 3219847)) (node (node (lf 7896026205551489900678) (lf 138001057775664) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056347) (lf 1153056754470141972) (lf 2056347) (lf 2056347)) (lf 16040960235) (lf 7822131139562495524888)) (node (node (lf 1351717) (lf 1130537662727225452) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 891813885987192864) (lf 1630345) (lf 1630345)) (lf 7986913385) (lf 1736788))) (node (node (node (lf 11476787339) (lf 1044920334828765192) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1153049057083326472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 9003056034351061729318) (lf 1777753) (lf 1777753)) (lf 3408193)) (node (node (lf 14161207443) (lf 91269867290656) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 140747018076174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564942040) (lf 9076897071433748742214) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 94567664025616)) (node (node (lf 48932092846101) (lf 17181925424) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 1153012774138593302) (lf 4362592303) (lf 4362592303)) (lf 1135037413930598572) (lf 98966650126366)) (node (node (lf 100067236438150) (lf 639585916024897544) (lf 100067236438150) (lf 100067236438150)) (node (lf 12249124504285601153036) (lf 1108004263508508704) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1711436585126035516) (lf 9297978755151535980574))))) (node (node (node (node (node (lf 1106053) (lf 9298113863140357341214) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 7305550239107557474312) (lf 3288653861) (lf 3288653861)) (node (lf 15906480325) (lf 140753326932000) (lf 15906480325) (lf 15906480325)) (lf 9445872513899808129212)) (node (node (lf 42334217707533) (lf 1130534357481406472) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189365777) (lf 5534662810227242549260) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332287348761) (lf 882806686598234160) (lf 53332287348761) (lf 53332287348761)) (lf 3178821)) (node (node (lf 46732801155093) (lf 118757658394656) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 972855590743572494) (lf 3825655861) (lf 3825655861)) (node (lf 1925351) (lf 9003074076237361938520) (lf 1925351) (lf 1925351)) (lf 112159850332176)) (node (node (lf 84628054252200188107194376) (lf 1044936279022436408) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 140747555078166) (lf 516151) (lf 516151)) (lf 909359) (lf 117658348077086))) (node (node (node (lf 9463472261) (lf 7896161322331974303790) (lf 9463472261) (lf 9463472261)) (node (lf 3825606665) (lf 9076473698983914684424) (lf 3825606665) (lf 3825606665)) (node (lf 16309199059) (lf 1044925280483147812) (lf 16309199059) (lf 16309199059)) (lf 3219847)) (node (node (lf 918828891648401540) (lf 1130531059214909452) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 972854491231813644) (lf 1482805) (lf 1482805)) (node (lf 1008925627905638552) (lf 1044953867785797680) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3424597)) (node (node (lf 954862087250813060) (lf 1130512369127571492) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288719513) (lf 9076842997451894620174) (lf 106115288719513) (lf 106115288719513)) (lf 15906676933) (lf 7527055287578597376016)) (node (node (lf 253979) (lf 140754334285892) (lf 253979) (lf 253979)) (node (lf 11806208974138999439392) (lf 9076897045045469675542) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 8389566517) (lf 116559910174766))) (node (node (node (lf 4764852231) (lf 112163071557696) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125925) (lf 7969732104954111623176) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117540287063797563540) (lf 8707836070477622345764) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3457297)) (node (node (lf 783713206245908618) (lf 85222083657748) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 1062926485121531916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 7969885253729721565240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178861)) (node (node (lf 100615985488019) (lf 972868789379727398) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 1071938082557001748) (lf 1548443) (lf 1548443)) (lf 15638257831) (lf 98966247473176)) (node (node (lf 18144022437905) (lf 1130538760896692312) (lf 18144022437905) (lf 18144022437905)) (node (lf 117111747289221) (lf 1044926379994693664) (lf 117111747289221) (lf 117111747289221)) (lf 974903) (lf 112163071557696))) (node (node (node (lf 9731907719) (lf 1130494775062216712) (lf 9731907719) (lf 9731907719)) (node (lf 91277957880799342247591950) (lf 1071931485487235080) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 135804116164807) (lf 7305739406784581795878) (lf 135804116164807) (lf 135804116164807)) (lf 3391789)) (node (node (lf 10035244966473436856328) (lf 1130504671606538262) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 105015777091735) (lf 9076473702282449567758) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555800609) (lf 9076861034940148318264) (lf 53332555800609) (lf 53332555800609)) (lf 3506557)) (node (node (lf 31337759301653) (lf 138003205521456) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 972859988789952534) (lf 4094074925) (lf 4094074925)) (lf 9224444023324234301610) (lf 7084369463003828371480)) (node (node (lf 98967590576260) (lf 140754334695542) (lf 98967590576260) (lf 98967590576260)) (node (lf 1908953) (lf 140749836845088) (lf 1908953) (lf 1908953)) (lf 7986683961) (lf 2064508)))) (node (node (node (node (lf 1204359) (lf 95669054717996) (lf 1204359) (lf 1204359)) (node (lf 3825606695) (lf 8781289765007005958152) (lf 3825606695) (lf 3825606695)) (node (lf 7449698375) (lf 140753998102560) (lf 7449698375) (lf 7449698375)) (lf 25636487230)) (node (node (lf 9887797121270329483268) (lf 1130538755527983112) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362477613) (lf 6789041407241773760524) (lf 4362477613) (lf 4362477613)) (node (lf 6510288921) (lf 1062950674377408560) (lf 6510288921) (lf 6510288921)) (lf 3293509)) (node (node (lf 99516071190675) (lf 138004547862560) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 7969822180245194080270) (lf 3825655833) (lf 3825655833)) (node (lf 1876069) (lf 1153055659521900632) (lf 1876069) (lf 1876069)) (lf 1179664)) (node (node (lf 101715094462601) (lf 1130537659237564472) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 1153022669743390742) (lf 12953575607) (lf 12953575607)) (lf 16040902830) (lf 95669054717996))) (node (node (node (lf 10000375941) (lf 7527136372163099492404) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 74770012176392) (lf 3154485291) (lf 3154485291)) (node (lf 1089988771796639890) (lf 140748494602276) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3514795)) (node (node (lf 3154255887) (lf 698140415144149006) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740197) (lf 1107962482066194444) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 1108004263508508720) (lf 1827037) (lf 1827037)) (lf 3211609)) (node (node (lf 47832447000599) (lf 1062939682415673380) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532897432) (lf 7969669061156398088212) (lf 105565532897432) (lf 105565532897432)) (lf 15369543845) (lf 9297969740255699828752)) (node (node (lf 1302559) (lf 1062958374113345606) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 90163174998048) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104664576181) (lf 100067638165556))) (node (node (node (lf 10134560903) (lf 698134917183275016) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 1153011673687425032) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834291348) (lf 9003056033251550101540) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157)) (node (node (lf 9346855575561) (lf 1044920335634071572) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 8560117989505461846028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369941) (lf 8560262128882793775160) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 118208171532423) (lf 1062940781927301158) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 9076626827968315326484) (lf 1564827) (lf 1564827)) (lf 16577781959) (lf 116558433779736)) (node (node (lf 53328528793617) (lf 1071984265065775208) (lf 53328528793617) (lf 53328528793617)) (node (lf 15503909063) (lf 118753161773088) (lf 15503909063) (lf 15503909063)) (lf 135805189939383) (lf 1572928))) (node (node (node (lf 10268778629) (lf 1130504670667014152) (lf 10268778629) (lf 10268778629)) (node (lf 96218744414351) (lf 7969822176946659196936) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 1153022670817132582) (lf 135804116066455) (lf 135804116066455)) (lf 3391797)) (node (node (lf 9731940489) (lf 1130531059885998102) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 891790796242812942) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556802080) (lf 9002902928456405270596) (lf 193520556802080) (lf 193520556802080)) (lf 3408255)) (node (node (lf 31337759301641) (lf 138004547862576) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 140747554947094) (lf 12953559213) (lf 12953559213)) (lf 139104127639725) (lf 105563317338136)) (node (node (lf 1026919682631049348) (lf 6124949611188743929864) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 1044943972181000224) (lf 1663051) (lf 1663051)) (lf 7047159865) (lf 6715398556030482104350)))) (node (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (node (lf 7046897703) (lf 666607513789169672) (lf 7046897703) (lf 7046897703)) (node (lf 183625824419854) (lf 8560036937906308562980) (lf 183625824419854) (lf 183625824419854)) (lf 17249042624)) (node (node (lf 95117487743109) (lf 85221546655756) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 8707502790911056789516) (lf 1466419) (lf 1466419)) (node (lf 119311441764505) (lf 140749836845104) (lf 119311441764505) (lf 119311441764505)) (lf 3260743)) (node (node (lf 117108257235077) (lf 17181925408) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 9076626824669780443150) (lf 3825639449) (lf 3825639449)) (node (lf 7315693637) (lf 9076897090125446414440) (lf 7315693637) (lf 7315693637)) (lf 7084261372214724771856)) (node (node (lf 119309428007061) (lf 1130512371275055172) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292319) (lf 1153030366324899862) (lf 12819292319) (lf 12819292319)) (lf 16577896691) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 9298077846437966217268) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 1062924286098145288) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610133) (lf 8707691955289546227748) (lf 64327403610133) (lf 64327403610133)) (lf 3326217)) (node (node (lf 87420906365063) (lf 137998239137806) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447589) (lf 6789140486433576091660) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 1108013059601662000) (lf 1827027) (lf 1827027)) (lf 3375457)) (node (node (lf 100615582834835) (lf 1130538757407031332) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 972858889278324756) (lf 516147) (lf 516147)) (lf 7047274535) (lf 105562780467216)) (node (node (lf 10551816850382935736334) (lf 1130538759688732742) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441906360) (lf 1044925280483049504) (lf 140750441906360) (lf 140750441906360)) (lf 139104664330421) (lf 1474612))) (node (node (node (lf 11208351879) (lf 1130484879457419272) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 8560036922513145774088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254295) (lf 9076861023945032040484) (lf 65426915254295) (lf 65426915254295)) (lf 3359007)) (node (node (lf 26939175854089) (lf 1130537656821645332) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855654) (lf 8560262104693537964044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980386013) (lf 9076770962947600744504) (lf 16980386013) (lf 16980386013)) (lf 3506553)) (node (node (lf 7895918115861830975622) (lf 140748629696550) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056371) (lf 9076843000750429503508) (lf 2056371) (lf 2056371)) (lf 1908841) (lf 138548666662936)) (node (node (lf 53330676293657) (lf 1130538761970434152) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277897) (lf 134148203610144) (lf 13356277897) (lf 13356277897)) (lf 1112522164304265398) (lf 1671244))) (node (node (node (lf 9597722763) (lf 1130512367248523272) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 9002983960264349253640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076770979996205891734) (lf 9076689888258703278118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359035)) (node (node (lf 12013707411) (lf 1130538756467507222) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 1071934784021987342) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305049) (lf 9076770970644182138950) (lf 15101305049) (lf 15101305049)) (lf 3539327)) (node (node (lf 48930482233365) (lf 135250333057072) (lf 48930482233365) (lf 48930482233365)) (node (lf 16980091053) (lf 9076536757075279380502) (lf 16980091053) (lf 16980091053)) (lf 130307497500845) (lf 9298122867041077215256)) (node (node (lf 100617059360903) (lf 8707493781512778776584) (lf 100617059360903) (lf 100617059360903)) (node (lf 128656552321162) (lf 1062968266563715104) (lf 128656552321162) (lf 128656552321162)) (lf 2056427) (lf 7822230222052832739358)))) (node (node (node (node (lf 2483134469) (lf 7084369475098456277038) (lf 2483134469) (lf 2483134469)) (node (lf 7046832165) (lf 675614713043927048) (lf 7046832165) (lf 7046832165)) (node (lf 1843345) (lf 828752495148138532) (lf 1843345) (lf 1843345)) (lf 141304157438144)) (node (node (lf 774698310208405636) (lf 85221546786828) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 1153003977374351372) (lf 16308936883) (lf 16308936883)) (node (lf 15101272277) (lf 972886377069330480) (lf 15101272277) (lf 15101272277)) (lf 3457359)) (node (node (lf 954846693886673028) (lf 137999715532836) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 8781623034677966864398) (lf 4362543129) (lf 4362543129)) (node (lf 16443580645) (lf 9076897093423981297774) (lf 16443580645) (lf 16443580645)) (lf 94567664025616)) (node (node (lf 972878684850667668) (lf 1062957274601717828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806208975238779568176) (lf 9076770944255903072278) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16309182643) (lf 138550008840236))) (node (node (node (lf 1006706695) (lf 9298023804341949300790) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 140746615422984) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470319253) (lf 9002893903664964468772) (lf 134704470319253) (lf 134704470319253)) (lf 3260685)) (node (node (lf 96217938911367) (lf 1130534357884059662) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 7969741114352389636108) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 1108016358136594480) (lf 1728715) (lf 1728715)) (lf 3490145)) (node (node (lf 118208171548823) (lf 1130504672680280102) (lf 118208171548823) (lf 118208171548823)) (node (lf 11584834534455200006170) (lf 738671705970737172) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6912794663) (lf 138548129792016)) (node (node (lf 999886538786652302) (lf 1062968269717995608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1459221260487139332) (lf 140748494503968) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 1103514964915290292) (lf 116560447045686))) (node (node (node (lf 13356032135) (lf 137997836353544) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 828737101985349640) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311441748119) (lf 972868784883105830) (lf 119311441748119) (lf 119311441748119)) (lf 3522847)) (node (node (lf 26940249612301) (lf 738675561106538518) (lf 26940249612301) (lf 26940249612301)) (node (lf 101717107957927) (lf 9076842996352382992396) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321431) (lf 9076843020541638803512) (lf 15101321431) (lf 15101321431)) (lf 3375485)) (node (node (lf 7896026205551422750854) (lf 107762541953072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 738672804677025814) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906726091) (lf 7084333434206809341976)) (node (node (lf 3557138469) (lf 1108015261108060268) (lf 3557138469) (lf 3557138469)) (node (lf 15637995657) (lf 972878680487821344) (lf 15637995657) (lf 15637995657)) (lf 7986913369) (lf 138552693194836))) (node (node (node (lf 13624270987) (lf 1130531058946473992) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 8781713103371979554824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348821) (lf 1153049059096592422) (lf 53332287348821) (lf 53332287348821)) (lf 3473729)) (node (node (lf 14161436819) (lf 137999849668640) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 6125057700878335901710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1594336947366314084) (lf 8781695132953935151192) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 95667175669776)) (node (node (lf 31338296188937) (lf 882806692436803640) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592287) (lf 891795194289455126) (lf 4362592287) (lf 4362592287)) (lf 1067481769849749676) (lf 100066161770526)) (node (node (lf 126456052433063) (lf 6051171642093026263048) (lf 126456052433063) (lf 126456052433063)) (node (lf 13758980293) (lf 140751984590880) (lf 13758980293) (lf 13758980293)) (lf 141304224719085) (lf 7527136360068471586846))))))
set_option maxRecDepth 524288 in
private def p22303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11062208e089c8f0dd41af4e238a4a388a722c4550799390e17686e29c830bac3714e3f80b20f4a712c5511c4938f62a885d088db157c263446788da119a71dc4d90891190e36d86428cef090428b856d87f615b219fc6ed0cee0cfa71cc0f302d210d4011810a9c6f0dcc1664e358b2e174a227c02900e5112e22584b1089d38ce28f8de69c63147c717c5430ab138b625f84b908e138ae1c782f906860eb2329c6db0ca515b62ad856c9c530b841af446788ce131a70dc0431c35389e17882f506bd389617682029b5b062c6d64e199c3215ea711c5970bfe16e2710c23906bd11e600d84789c3f165c2e84e1d8a8e36ca70dc53d08a60f322c8c6890d2911862a48d6b0a16164222fc46108be131a70cc50b0b7111e628c8433077d11de23b84b708f1385e24b8e15884a11d2709c435077d384629e845907990b3e005800702a90b2e167834305951b8e02f86e29c1f04fc2718474966b057459a817b17bd05760bc8185166d05660ae800f02b138367068e0f176e08845f04e0f844a08b45d84e0d946a28c41118a2a9b9300c40f345c186fe3722190c321063a1d922dec0f50239160e2e085050b7916062c185030b01382e1f484fc8cd31b3c33441ef8a5e07ba704c43d098d162e2ae858a964b01dc04f4b1d8b2e16ea588c5970a5616ea56dc39505f12b4e58e8b1082af03d40ab4acf95b62b345698ace96232c3c58885e916292c7658e85ef0bd62c8258ecb1d0bda2c9254ac5ef15292b76245874e95b72b7456d85eb15ad2b762f785ed15b92b4e2f48ad29c0f01dc0624e0580ee03022ecc5f30c3117562ea85090bb1380e2bc86149aab06a46aa84c69c030e446ca4dc19b82380236ac2d90de219ce36a86729c031d4c0e387889bff174c2e882f708e537f617784728c4f189c0ec81d50e9537ee6fd81d3039a1d026fdc74b038e1e026fcc077014137de0d680a09beb109c2d04df380ee030a6dbc277019136d66da8db6846708cc0094df187220eb2675cceb0bd617a466b4ceb99d617bc6864def8a961622667c04b07991cbe14d835e8e5b17842ef8cce8dd71bac39785a50e591bae2d385a90e791a4e34986db0c651a9637586ed0d4937b60078011018537ae11882768d4f1b543534de99b861c3a6f3c5410ab137966c081e08dc30df41cf46298dc218a435c84ec8da71b942f8862b8c561b4a6f1c6db0d2537866f08de3178e081c5db4de3843e084c5d64de1975e2f441068bc09bbf153428645998bea16642634ddd846201f40604ddb8b6e18126ecc0f5023d375e0e083990191029e09f84e30389028e0518009014d19961cb86649b9337242764dd5834e0e1409581b29ba7069c1c480b1036937462d985ad0a19373e2e2860a9b9b0dac2b585fc9b9713bc6e4c3a31b8f1afc3608680838306a40e04dc588ba1aac32c4dc38eaa071c3c54dc183aa073c3a046278ea6074c3e6460789ba181a093c5f30c0a181c2cb85250a190486090800b024d0ede015852d057a07b21dac3b706820ed2312c0050c4e18926dcc05d1b7136fe2778dbd8c1e36ee69886b68cab1b5432a4db988de36426dbcca7191a179c65b4db59b6a322c2f28cae9b6b17bc2f18c949b670bac1014db18a8e080a6d3c2f71b4d36be03e826f018131b628f855885470a8c1af4c6998d2178c6364c7b8bde179463d4dad81ea056a593cdab164e2c8c2f78b169b5736ac58e85e5161d36ae2f385e3162136a601c8012917f1094263464f8dba193a45ec8bf117a131a347c6b50d1d369e2cb85d6810706b404146b18d9a1ac26cdc07f0185197e2a5855304f118c632f84ef0c621b0a32bcd9b0cad36962c2827c9a8b18b432d469f9a8a1a7a6d1c55d0b1136862a882029b3f03ec0aa4d9d81ea05526cdc6ed0d6d366608881170025365e28585ba9b2b08c413e4d9389b2111a6c8c54f07a5363e6c284ee9b1b154c1e942058aa60812368c68b0c7b1b4431e469d8dda1a72328c6cd0ca11b2636886c89b17165c2dc4d899afa12426c3c5f30c0d1a2636e86888dc7154c10146a98dda1aa2316c62d0d3d199e37186669b0b34ec35c4d838d521bb436f46ad8d821ab2355c62b0d55360634786b50cc535fe1b78d609afb1a2436e86ae9af706a40d680c29af3169c1b485fa9aef08c413c4d758a02174a6b9cd730bd217ac5ef4d7397c217b45fa4d7197c62fec2f78c009adf142428585889adb140428185889ad715242e94d699a621b7a6b3c36f075935961948d2c9ac70c541cf4d618462094a6afc5e10bbe2f7a6aec3f5098d356e2f983770af218226acc5df0bba2fd2324c37b1a8d18be31786489aaf102c12741c3817e070a6aac0fd038119be371866e9aa7108c22e4d51861a2f7a6a7c2af1a95353614d8d4b84620dcc1af4d499a7619f26a3c29905b11b1608c81a48ccb06a409e81c08b1f1b6c332458d8c1a0e9c1d240c98b1a141c2c740c7818e003406446838dee0e7c311c6310d0513fe31186c509fd351636786f284d3183c1348d438de619b6367866c8cd71bb43354d4181ea004a69fc1a9038534f621284489a771b8c3704d39809a030a69bc67b1a6b1bb432b4d338dea1976360865c9a631bb437542fb86860bea697c4ab082d34b61b683ac9a570dcc1274d2987460e9e37586ed0cf50e961d383330749349e0d3837f036534962b38359098d) (q (ReplayFast.packedGroup 6 0x96c4a848bd898a12f425a84c31166097445e4f59835a06a40654f57841621a27aac37f0741246648c8207043a219248cc919042221827a9cf53043e084c48c4f53925a081c4a54f5181da35ea7a7c0ed01813d360d581ad00253d2e11f889a8d0b136c1ba86849e4b07647924f49857a07a2293c5270a4a11127a3c1d70df1053e0a4814f00253d162128495088d3d0e11b827c9e8316bc2da850c9e7f3a8c6dd84ec9e7b0a4403180e69e6308bc0578f309e770e5c271815103813ce628485010b7d3cde1cb813d03793cd6271813f037d3cce271813f03813cc6143838b0b0e09a2797c397029a06f2796c1cf015a06d4795c65709e1192e32586c29e5306d4793c65709d93c960e787809e47157c1fb427f89963b3213dc27f069a09ea6e6c4cb1d9e3732790c3a70c193bae14c8eea9e1f135c7874f1f872209e278ec4cd1af13c6e21681009e330dc430983b2836f0e342e581b69dff015c0fe46e59dfe1b9278bc38d0c1d3c5630a83b4855b0d9c0ef831905593c4e29481ea9e230e446b24e878a4a3a1c2bf4f0f8c26361a786c2bf0b753a262ce8e888c230db475441b78262184469981b69b4b02a46d24f0b80b607f2784c52903d13a862698ea09e0f132424584e89e0b0ca41da4f0389a237321fec3f107f93c06211848108b93bfe353843a9dfb07dc56d4efb8b8a3be61c0860c9cc70e3c7314ef78d5a117277ac6b71de734c475146a5884612042e2843b0d4a1832778cd31012f0e347714091812e02440094eef85360b22776cd490bf93bae1c281310b9206dc16c86730cb13ba621481009dcf082c6304ee581de094a771c5c50c193b86126852903d93b7e37285fa9dbb0dbc7544edb884a11ca76cc1f305ad3b5e14c85c703e60b5c33986f11d453b5626f849b09f9105e1f884169da704641644ed180ae004a74ac5051d293b3e3738ecd8d3613a2765c09b04a53b262678d789d8f0afc2c14ec580ba36726a2cd45082d3b0e27086649d8312142784ebf871a183475ecd3303693aee1f8869e9d73161c3074eb78dde3ad669d8d788d3f183c34f84169d670204758c56507ed3abe26785a50bf53ab62c387aa9d5735a42fd462b8be218ac3784ea987220eca753c39104f93a962e5860c9d470e1c2e3860c9d43137c24984fc83ff151c0ff4e9f8ad61f9a356c6ad0de919c633886e69d3b14b40f44e9b87ee131a74cc24d046a15ea74bc5250b763a56285857a9a5b0e3c1918d2c9d2700d40f34e918252170c17e4e8f8a4607a2746c6470cb53a2e01581ea8b3312c421f85989a8301546a04e478b7e16e414d8e469d1303dc1524c7b887231ea743c50b0b7d32ee01a8cba9d0b138c69f4e838a46379a2cdc59b05493a0601781249b67016c6d94e7f806a14b416181ec9cfb14bc01c83c89cf70e3c6b24e79881237e2689c5230ab132ee2918c81857607b22b3c3f30acd315e14d82fc96ef154c1004a8196ee2a046408c57043a32ea640cb771502344c64082111975344e5bb8a81197608ac6898e778a4639d62a385588d271a4c0324b7787d22dda739c52d03d939c614d839505f9360625784748c8714040f5463b823234f20edc1390201011629181ea803f06c403a823d003e011404486390c7e190c31d80b30512076a684cd81077d2dde68483eb1a2632ec114821f16ed39be0d886fa9cdb151c2918203040207b46a681ea9cd714bc0f64e6986de0eb4733c34d04a5399629781ea8c4b03cc03a801d0c493476027818f00e518963128e4499cf00ac0f34b7798ae339c1db85e91a392dd65ba845516ed39160248e449b4f15446d34e63864e0eb21d7c38f075d398614d82c49cbf15441004e5d84721432300c6010b05110e22183c8988b141c2bd4b73988a2dca3bac39307651b4624784850ee9162e2a0858a811b145c03a80210482023436883bc9cb735b46f34e518a3a15626ffc2e102b5376e15f84449ae7134c2234d7182260402692c5971ca131ee28c83be97670e4c0de4b7788b2312a5bacb7508a62dda396c72d17651b363668c351826084c60f4c698b220f32622c45508ae31125afc4e1037d1cb65da845516bd1bb66218c410bde30c2322c3f50105188604586210c891b766b78e508db7138469f46cf8a82368a366c6cd184e083c60b46cd842e08a460846c18aa237fa2e0c1d10b811afe63d8c688d6b17dc69246b39ae635c2350c5dd0e5905760bf815c8d0b17cc6ed41b5834e06d2324c3030c9106de0d381b68367069c0d941c38732070a33ac6850ce9192e342864a8d371b0435f46798d821a82338c6c10d3518de33c86368c831ad432046478d9e191a256c6ed0959198637686708c771b3433046218dba18ea002c6db000912b635984ac800b18840024df58bea37d2053c1a9014d181e2f986069acf0e446b34daf80ae36ba080c1ab020116862fa85a09a4f074469345678bee159a302c5f30c0906fe0d481be838b06a40e241bd835206f2304c5f30c11368602d8da09c3b016c70e420580be08126adc4dd1ab53966212847084af04d4009425184a20d1412b4e498046392272bc55d0af535361ca8d4c9cab01447124e53896211c216fc2df06bd39462a485d09c9f01cc00480c49b430bdc6d046258c4a1a52726c2ed1c9715440ff4e498a2a384a2ccc599098e03f42174d8d80be3632704c0f9098d) (ReplayFast.packedGroup 6 0x8741138693125a261c4ea8691119e05cc03286331bc60414708845111da0bac0af4691835600d415d81970239032e31b84390cc6273c0d681a90822032c45c44398cc600140018359068e147421c824d0d22156444281ad035636a41ac834f0a8e15142a18f4d10ca09e401a825d07ce2154446887510e212f425a84c310f211c4223843508a6209a348c0050d22198c40c85470a8a1ca240cc0050d220d64331834f04fa0f6c1008729842225444a1841111651a46001851d0cc606b41ac834f0352032c31cce7504f110e633183e3087218e434846b5868e0d3c1d64639883a1ad431c46cb8e561cdc142871e8c73001431c8359069e09f437f8f5f11791b1e6cb857c8d23000c28e857f0a0e156221cc663109e000c28e8005035606b4348857d0b02141c00984390d8e219410789191e9221b2363c0050cc6000c28e86910b0215f42838359069e1b1a21cc359069e10e4363c6b504fa080235ac41d1af510e64428359069e219413c825d1eb2214c0698919111221c425a84c3006a21542268439083a1ca2348c871110a14741ac834f096a130c3488e7510ca09e412e86b51e9232ec4448855089a10e441446b5912217fc1a383551d1e3d3401a82c88d2314742ac85471231198e34880030cc618dc002887d0aba084410e8227129624b44c3854d0a521ad42864663800618dc00286630d22368c2a688188d270844113894b1c4a261a348c6cf0005198e31b8003068e0d64126887d0a8214a42ac4637800a08ac31b463981ae037444a46379122001431b88790006084c4328639045221b231cc4fb1c4a223430a85ff0bba222231bc005035606b431b863910e236a4320c21f10c118f601b85bc8c7308ac002463788fa001400183b90bde17a42f1822b096a130c4368889112222342928e230b2e17fc7868446820b010c1e640898aba377a002c00512d2022408285ef12b5164e0d584b50986047c6ed811c820b3d34044800512d2000c23e8359068e12d426185e312ee17a44b9897b0a4a165c2ff8e230b76046c15e8447049a0f1c2c0408b88ea0f4a044c00512d2227c4b28f4d0112258404583e910d1022e00a8225045a0864021891d12b624e401a8e25118e25dc04581610322240447280db0d263842045c043002a06a4045889d11ca38440b2869281130f644b240478a0e15fa002c0030a3a15641ac834f0a82151c2a2897104f225847ac84111169000e1a3835904a63d34002896d113e000c4af83e1005a21a44b28039123a090c25e84c3044a0884105896912b624e47128e1d12ee11d447284570f31000e002889f12da3d3428b83fb008e090c48e802b10d200541de868b0d2218f431b80890006022e06d890080070194001808a811300d4463802b10d205cc4804047896a13141dc840d000a227c4b683fb068e0d641298794800b3d341a3835904a6164c45486c7133e1b2c440802b1e9622b445189af005624bc28d802911a6005403a80d3008e1bf4044806b0c7219043a180050cc604140f048ad8b261b2c1ee888091473d4445d401f82c6007a365c5930d9608ac4e546cb843a24bc29182111cea253a363c02d110200e410e892e8b273d341a3835904a6131425a85930d8e1b2c016840d1eba22b41f5821f13351b2e7a685930d8e131425a88a307720fec20686ca914722b47b188708d973d342c9834706b2094c7b286c7909e00ac44d821f07d622922c9c6c70b2608ac4528541114a0874689889a8d8f164c7a686c70d9608ac45c8f5904ea2066108894a8d9708ac365899b0072203610e892c8d97037404646c7843a1b1c03089191d06164a363c2270b26150468986c6811b0fec04646c79242389449a83e71c6624a42ef89328d6b0d542618e2511bd164e1a3835904a6131425e834f096a0d5426186b5101a09e47a7821d0456089c36585931262273c363898c8d970d54261889b114a228c363c5230a8e38947b34593896a13147a684bd09861ad41ac834f101a09e47a7821d0456089c7b0840d002a0d1c12982410b261b1c7b283fb07b62652363cf5b1335164e2c9899b0a2e19dc1fd868f8d961a3c1de45938a7209042ad8547103224844bf85230a2e19dc28686c70b2613fa40cc54706aa130c70e8e251032148c7b3c50d11bf3d242d04819897a0f2c261847b1246237c49a83fb08b220627b0c03907c624b27a7cf4d1e9e3d841dc88ad1ec7087c1f1887c9ec33d3c4278241068e0d6412984c5096a10347ad88709e9f0d641a7880d04fa03b40d681a906b20d3c40680c304f922b64568039005a2182456c8710056248a44ec2eb059d203644e880d115a218448c822b0402151c49648ad901a227448c821d043e08042a3887c901b0d1c1ac8253113a22b47a5880d1346225412f878e934706b40d48f4e901b12d42628f4d005a10341a3835904a622744568f4b005a20347b08922901b00b410f8207101a0fec4cd8f5f128122b6498821f040e3d8a44ec34706b2094c26281ab096a06b46d4840d113a268c7ae88ac9ecb09043ca4f6392a2273c7afc5470401227625a84c5035a06ac6d4840d1e9a00ac1a3835904a63d7c4278211113a08042a3822b11493d7e1208f5f1ec30fec406c58710193d7e4388211128208042a3822b13353d761208f5b87f61e527a5cf5b1e9622a27adc23d048224ba45ec8bd04be))) (q (ReplayFast.packedGroup 6 0x30142f78bfe91db0a7c2d048e997ce30142f28c0e91cb00d40f548e3853a004a46fc119116518be317868091a709e4463827c919f39741af48c780ae080a462c29f06bd02ae05581b48baf141428085d6915f0dcc45748c3838234fc02a80c4917b00440ad48bb80a207f245cc23106e6000c6a7824c916b02b40da48b38786128c22548b1922a3532457c24f055f0abc1af48ad810e0ff22b3c427088908d611a856691530e5c1af48a5826206ca451c0871e79166625f8598897b071c25e489f83b23d1a046c0d3011922760118e12913703ec6ff4897870e3a9244ac02318f522462328da6911b148c0f6488987261b6a15acceb0bba17942f18cd4838706a40e140f7856a03da221c52b0885221601c8e6491030dc478741ef807207ba43ec3931e6521e626584ee90eb138425084fc90e30e34306486d86ea04642db82c890d30e042e28f2110d10b4e69a8d3103660b4c306445d890a04c422e8d2709523c9a434c31f074921966e281b290c306d474680e490b304b40d9485589da213e6dd860c905311fc6a9482789520e042e28ef70c19208609e839705f1206613c827d00ee3b42303c3651d5d0cde2298ae485bb15e430342db85ba0cdc16d40f781ee166a221c0370885203602780f50312056a394ca01040e27fa349cb011606082c5014669835606b412546638a4a3862320c5ff0a6f13ec30a44bd83961c3223dc05502bd10e601983ec877b07443a043558e02041c37c424b8062004a036c0071af500f628a83bc8007000c036803d01960d54125800500be01b401e835504960014065805708f608ac45c89ab082210e44e7447b80da00f406583550496001402b8961116a10444b884398a9a368a1aac35512d2089448e43558456203201ec06d007a007c434887d04961902036c06d0a3a38ba036c06d007a1a4c125801f000a016c02e80550d9e198c1aa841112c208444a14355916a0844459406d807a1a4c125801f00da2394108843911c501b61f38e5106aa0d3c2a382ff097a1a4c28e824b000a001c0f6803d003e01b415e8cbb0986151423d8507008a12d4224866910420ca440c8d5b1cfa1ca41088961118e14dc4b24821833a0cba40cc615083615ea334c693007a092c00f8e510a8e19a2036c81900da24e240cc211042a256a125c03104951a4e01e84390c4b246449c8f571239164e0a2819e80cf0624039403d8d26014c028804d007a20641f580670b2618942088951042e273a2c9c9870b26256a40cc34f0d2601341ac80511b6d092e294824b03d51a4e00280271e9918964a1820f12c1164e1148213127910e628e8e74807b10e401e806f1e9910e6034803d807a10e4026805100a6013c47188e5115e23a410988ed0d9e10444794439800a009c0778072807b00f400380270009019e21c88b4807b00f40778067000914de22a81690ea100f61f28129097a12d4261807307d20fac1ee803d009a01442398593088e1ca440c852903d6092c29b899b119e26ac34989ba8a6f14dc10988b5113e25944b08625118d206626184b5088e12f40948473103220844138693125208344dd4827935608344924821924608344cd4819919e08344614729898612d422384bd025211cc4a3894312822314349c455086a05a43b840038e5222041ee89af07d6272c29a83e9137e06ac0d480030d0e378c72285e311e2277c2f7804f13160bbc0c7815480071ca444083eb13960fa44df8821133e000c497851b004a06ac1df8e130862234c014811f03261a4a394c003125e08744b640038e52001c01880028e531ca44e583e7137e209c29181ed057a262c2f38818904f1ca44e583eb11020f6c4d78821133e0f9c4df852313b611e43438de31c36206671789de8e53206444083e9137e1ca440c888107d226fc1db869290430f9444083e313962066115896c8e5317a44ed46938bde262a348c033081237da33fc359068e06b405080a30062093a334c97b0422255a331c9710422254231bcd37074118ce02f8b768a7319a433f44399172084c45942d59202242c10988fc8197032c49c822b1295032e108821912d101b6113893c803f00140038869003e214c02b80cb068e0d640368253008a2462036c0cb000a007c429805900ae219402a886906b20d3c28e82d5110a09e412e8e2f00d90b5636780cb800a007c429805701172194434821310f901b642c886510ea12f41a783550986223417f847b08b20b54410401f800a007c02d88590152005c0d480f11cde217200fc0a910d20d641a7886504ee096c00b80f10dfd005e00b8005003e227c06d80d110d2013445a401f81c2037c06c884f009a225200bc0051202225c06980dd1162013442e4005802e3d34015801f000a087c44d88f9002e001406f806d0e1d007e21c88a5002e00140d581ad01163d4445c890b0196007c46780290025007e0698f53125a153410d801f130e36cc476408b8872005c002808b0c660d641a7827d0a7118ce7a880168a7310e44e7801713462ddc45c84111355022e0d581ad01163d4a21cc3eb002d032e0158f4c811700ac0094017802e18dc21c887d000a12f426183d90422089c349894b130e154c720808a802f18dc21c887d000a2294331835903560d3c0d689ab019609e400b8da91019005e4e789ab0a7221f406e801707da242c02181ab0352) (q (ReplayFast.packedGroup 6 0x1d2a7e2c029059927ae18e8fc481a7035c06989ea9fa70d8c1b2879e8ee3123c3b84f279e4e06ca6d1c0870f051dc6242848b0ee10abe15b82ae986b067415d81a2982f305c7e98c35041a08946d14fd3982e08b410b8da2986b291410c8c12982f305c61a82090442368a61acc6b041629c260bcc35182e0854524489f89ca227c313870488cb11940e04c619fa63174630822d14a13f4e7e98a63042e297a7e9c219042a32327e8c13f093a11ca7e7c05500ae2c02792cf250e0a074437d48e391c60d7a5e4c25f04b62f227e6c69b09dd3f2e6a483a49f93142428085b88ebb123c245875c9f8f2b0c1218c248fd30dfc0dac4ef0cae06d238bc7e905221c5a7e2c30d0ff53b661c18ed89f870dfc7944fb98d3613c2390c36306ca1c82335c66b074922f600688bc8d07003c003812485070e043418ee284cb0a0c11782649f6f14b42dd447b9f7211ea6ffcfb91bfd0bce1798fb69f832a8c51780cf15d5009e0138df89cdf00247374fbf8012001c0614fbd9eda25da7ddc02b00e53ee6008800f01813ede07d859d8b3a0a927dac0af1f693b5e0fe88bb00b6066a6a1c683112d099e6a18266860b0c141c58ed698cb0864632428185020a92055c38b01553d3e2718e1484d70e541354dc99d3a3c246e481ef1d263d3a2fec3650bf9247625c891c9f6b161c20b4859871a21647714e579ada395a16ec37705b93ece1bb835e9f6313641e1840c9f5f14a42bd4fad8b9212042f84fab8022003c0624fa98a0616ea08ec02f02393e9e2cf842d05493e961bb8f6b8af23dac6ad4fa3874e3a8a7d0cbdb15fa035c51f4f9f8022002c0504f9d80220282494cd351a6224a27cdc6151db93e661b08f949f2f0e4c1b783b29f2b0e047c64f938cf63e466988ee2850335bc1404f8f8a8a14320e2c39703893e3618a83a09f1710a421382a49f1300bc5924f87870e172c36a88968d8f149436342019e6e04f410088209f0b09347bcc5291ef13e0e0fb82769f030a841af4f7f8b0a373a7bec2311ac23dee127803111193de601581ec84d734d4698892f06a624a2133c26b0672099a7bbc51f0ab214242dd4f758a8e231a7b9c37b074124a61c689289ee300a408e48a5870a2292735c5010b7500e601c8e6a9edf147c2dd4f6d8016003c0394f6b84a6093c7b4c0311ce53d9e1ee84729a9f353c5f04f65806200bc1624f6387320eb27b0c363048916361bd85c70b193d7e003811e9ebb0b2401a82c69eb709f413c80571be53d661c681b29eaf0dd42db84db0c110b4e1c682d29ea70e340da4f51878e046c6c94f4f89b2103425f844c9e9b3b9c01582c49e97147c7a4c5b91e8f14242ac4f2186da37c252ec21714b934e613c827b046e34e2787c585015209ea786c495084a1b661e18d928afb14942be46758cea1b6277ecc8f183e090c5604ebd9e2e0e3475e4ee7858a388c0f54e218bee3882768c425092a13641e184449d4b36a413d414d829a051c0094e918a9a016c13b4e83870a22d2462c5f51189153613e82770a9a080a45fc4d9117d28ae51a8a2d041a28aa737c007018939962cb8d750b71393e1b183a29c67172c44b8483084604bc77b492f871a34d4698892e9c470b1429682c891530a6c4544e1986d63aba709c38d11693846014811e90b31bd432e885898f731ec1634e0787020e8a6ffc05502a9376e02680729b8b0e4c69f41c589c605440e24db78a9e174a6d4c5510ba5369e1c98d649b4b088c630420184020bf26d1ca531482088c52b4d97898212cc223499b933628c45e1821917c1354e30e868499d718746c3496193be009c4b04c119822309c7738a62982333ac10c82251821353e1068bc29a97050477e4d138be60dcc457824f096a0af43044ceb948608345284cd5879239f4019824c992b0e4c1d84c7b86960ec24c5c5431316174a607c227045608446354b778b8a3afa581cdb3118e06f2536ca5d14da084c53e4b0185360be2572c1c100aa34fa130cbc115d609845ea4a038c2a0eca4ffce070379277e013807293b72574437822910fd2576435895d045a25aa4eac5c91929273e6ee8e0504a5272e2e38ebe937f0d4c12649bb8c322ffa4abc95714b908062a88057040126ae02689ab00e526be2a185d29357002406049a3859e013c0394931871a225c0988930933f267c11082151759267e51682091455266e4cd8217042a28d24cdcbc7045a28b24cac38b1dc5263630a83b0931714142ac4987809a393a4bfcc6f14ba088460e497b84462eb24bbc04f02b525ce33982da92e301546ee496d80a2397a4b4c27d04ee15344b2c0510405258600680a0852f0a5c166495f8732352a4adc4831aa50816725820503fa016c23b4957949e083453e495186ca17ea4a7c5d9122d252e2e188708b270c942c949478c3a2f9a4a1c5b7116525062588472927b00cc2234939809a01540ce493583220702499c37f1169043637184768213050c1e88476800304340008108926334cc0d9492f90e23a440d9492d896212fc20649299e2e36940da4923922a245c6a6466b8c5e039212bc13b04ad1986330866b03e60c24491492583560a746a54919893a068a338c0bf12311346781867109a1248e76c833d04c5248669f8077118522b6165888508951346268856b115924761fa88c2923302f400948f3838235540ad48f197ce) (ReplayFast.packedGroup 6 0x65c23988ef08aa38e42d3884a832f00ac1ad84bb06a2065c0c78d1d129a03b407783fb083e34fc816890d08a205641918752895b012423e84c109661114015835b06a214d480b84ad134a190472288f50d2a065c2a489528d2b12b42ec80488c831a54344889d11ae048c2ecc5ef131d048e64082bb024614a47728e92895b17a4024419780a2347417580ed0a9a22ea024c1970092407c25685eb130912b680f8049032e1764320440f881e12b22ecc1970bb119062f589928093407c02485150a22405c4cc86411341012681989491cfe14b429a819713ba17d42f986dd1322260446480230b7210c41df86871bc625644488e3d11ce114402483cc92b324fc10c83e910dd1b7611682170dba0fa443346dd8a5a17d42f983e9111e16e424a8e3c832f1b744be8197129340bc4f24549842625d20cbc6dd13ba065c81789e6832f1b7434785f5205e065c2a489590ba60bb44a449598aa21b74347902f032e15244a4c6dd205e0fa44ac4549933a234444a86870b1e378c4a485330aa215244a689d100960fec22890350ba925262fa85d10ba6114417683fb1299065e34782bb032e0cb417683e912b221fc4a6821112d51b764ee868f079617d425d84c1137a26644e3853512fa271436e88cd190214042e88dfd0ba51b761e585f5098212ec360894900962254343858f1bc60fec22886dd0baa270c81ac2d10b0e07d2091c02b0576064c7b68122a0672714811c52d2069277680f902313ba1774817903293bb277480f50238d1e408c4ec4959912608644ac50238b8625544be9022990300d4640503392fa271280fc68f137a40bc4ec49dd8b86407c811495593b217744f2468f87ce40dc2918955206a1a3c4cc89c513ba233465d85e11309277629e8043112a1a1c6f185c507991a3e4aa85df206e25541f385c30a4640d42f38e1b0d2a1a244d2898f0d1e32ec21a88d68d1f006c34783bb13ba0fe481949558a4638bc291903712f215642a3821112a927764ee89c10bbe2a0281ac5f50be639fc81a503787d640da772c35b06923b9281bc523206e222c2ac83e70a8621ec2ef888ea06f148c2fa85f31cfe0f9c81acd970b7140ce2fb85f30af540c64dc902f89f618fe2f98614811f243406d8173011e0004328863e9b83370425e870c8c4f189c44f870ca05b0d6c1a481e703da14a41294f8f8a463e3a814d0291513263c2f489848bb717dc2fa8a888bb30d241a884fb075a176217bc5f50aa20bdc2ed4e3d8bea38f26dbc5f51b6d26a62f489a89f6f26d42ee89b692fb17d42f98fb68a6f17d42f985371f6e25d229bc5f30bd2259c29b897c9f6f0af47db4f8f8bee17d47c7502b81ea06340ad50298bde17ac4e2501f8be614dc80f50278bee37ba812c3510be61f361d686168f1311cc2ea4753877a1d4c3c481c90f99408e4c985e513cd269e80c89a7130940862f789a8a03f17942f18984a03b14042e8501b8bee17d4297850ca03317bc2f18990934f17944e346418c82269a80bc5150a26269280ac41b1cf940261b89008a01f134c8075007898e00341fb473f847e2ae239dc73f0ad61cea5d6ca2b044a08645d64f73870213348034f698916333e26484ec978713340da47e9815a1fa2527c30b1ee525fe270839303811a3e00d8517077d0f0628d83c08cef0af47b4453f92fe08541048a4e87f714fc667402187f600843478676944305b45104bb197622f0c1058a3083c300940f04fcd9f9a3be2809c4df1db5379626c8444878337941e04f5f801e3d7a808c09b04a131ee1b68c7aa01f111425b84fca01b123c278500b82560e1479350098c26181269ec4d3092634f2236c5270af617dc2364f1586523c52803c36509da215435c86c31a76188c4a885e107413b4e14d83251da540161b78e62a007371c2784283862a0a0a7f0cfe11d8116ce2b985b30c113e361b08f8ca00313947ffc61d05b93ff624284ec8dcb3b242d586e49ff70e2c42a49438232250a75cc38b1d7121d626988749ff3147c73a4ff786b2000c2b4834704a511762e4845c9feb0f146b8801294e30e1c40f4a47948e29c26decdbd09d93fce1b585fa9fe33c0c3c94fef826e04027f6c00d000e02927f5c48b0f09076e08781da9fd301e41af4fc1801a001c04f4a898aa61432069cfc101a627f406e8a889fcf36842384fcd9f9a1bd2427c84f09dd3f961a58341058d372e1c08dca9fc713c47f0cdc70749276e1c08dbe92bb276c4ae4fdf80fa0d7a703c3530536234a14ec00b053a044c77347159e7e1c5225ec4e5097935c62148d7098c310a40af4a55945e2f4410c8bc08b630a7c2d848a9835222a24edc9db044e08ac4c4471794aa3182389c717052a1c4a146c3651c0d076e21681da850f0a1c3c9828d0f1d0a1e14982870f453f7669389eb07493f6e0a28b009e83147c29182c69093133426488488df3132c26487d2897b370425e84e51b821bea25ec4bd0df130562e387c0981f0dd47a0860894e3309462f820b14c129566078a55042608a45294a55981e295c1078a70948f305452a8207148d305610e82111829026604c80129ae30a746b841db853a076a7eccfd903a212143e54fd9890a1e1a6fac4cd09961f62389c713051e1c5a2d8c5b11be9353e6a78bb09faf133426487de9fab1f1c0e88782877b0ef47ea8781077b075c1de4fd58396)))) (q (q (ReplayFast.packedGroup 6 0x396072864b09dd2e06338827c8143003400380a096ef0e4c78c463782620c1c2e483851a8d06ce31b81b296cb2f945ef85e317c12c1e1cc86da95b304b42438f26958f0e6405d81bc952f132c0e8837f0ad62a5a141c361050518c63188e129533192c072433b88fe0cea501c97f1406222254bc3651dda0e8a314c4c90c523b22516c23114592a261188d95145b09dc6b08a2d049918f6224863d0889070e27081c294cb161c75d462f8c5e039a124c4e10db635040e04247848e09241af4a5780de01a40094a0380ee00bc6a048fb89be3962470c55f00f60fda17ece5f05fa07f241cc02111f50bde010845108a6115449b82f711c11e262fa84bb09821b044d345bb897613046db87888a5717d425985f3098216ec2c1852b088d20d62c18b11088d204e41c88130ad620d22bdc5f70be614742bd479b94061e6a48fc021043e08ac43148878042247a433c02110ce218c443888304ba08fc4074a55840e0874433493b804224ec48f820b10d520ae2c3882a948b17d42a185d0946b1094249844494130e54118829b1a9a24940d68ff71eca004c7e78f82813328243cd409381260262516c529011119a63348004941b29545068a3504222f1a506c22b042628b2504c77903a21e4a501c77903961d0a4fcc311051e0e924f2ceb91a66374a4f1c3251ce1278618e89c893bb11645f649d98526393a4e8c4ed139b1adc354cd311df5182e1cb813d064a315a22dc0bb1e6d103e14d892e8677171421184c909d21adc69886a90c1a182c22d833b081d1a962d284cf0d49272614a83a4938f0dfc79649c581760e646ca49c386c20c4c1d049b989c61652130c0a904c126de24284e8935b0e3c4d649b5872235da4d9c48b1e7d09865e482609363224475149ad8646315a430c063052221824bec9570416089463f46cd8d9a25f410d821f040e31aa4bec97d041236924d4cdbb1e0d26966bc84851d9d268624784ec933f0e2c2c380af0d3d25be1ad896e933b02b45bb49999ad23c0a372c4cf0846041c3724997872e07024c7c21d040e087c52b49819826307c1088a4492fb31741068c8c92f30c9c6b340ab839e02aa4bac34b1ac90ebe1b683ae8b2b02ec2ca496f8042093a4b5c02106b60d241274967890a2ffa4b1c29b1dcd25761478e4e92b3371c1d049539d6a1ae24a6c6b709e125261c98a02928b35247aa493f870224fa1d7c323075d23261b688c885930dd4164493f86c23e4c7ca48f5985630641088a4a91df0d2c1fd48e786960eb2468c4591739232e2718fd091930a6c19182c8914f0a6c191838f05f122764cf8bb0912336ec274487790ee27e406a8a9890ef036c0688a0e90e721cc06d80e1158d21ce53280df13ed214606880d513ed212e50680db152d1f3626f84708dbb10dc5b345498a92327a34ac4df08e51a3e1c98e848cef0d341d645898b1209ea320c3911bd5176e1cc8f32878308f456c4025804a0f022eccc69007916561cc8d3e8ac30c947ed455d873207022adc17500011526657845917010b960e5875485bf0b9416f45418aba158413e40478a02011a299c5330a6e28cc06b8af08a6f038406c8a088a672c1c53080d5179d14be2db8ed2895b14942ff8b1c886f10dc5b2845717e110de22a845316d910262f28cf687f70ed41d683710c29023e26b90088043008401c808f057a0fec1f183e520360d241a885f3086e1f342044437931221bc80c8551043224fa204c5ef13b10fee04783fb004200e415e898507ca0f8c43d822d1379023e1fd80210a5e12cc2f984c1095a32042249015011e18544e4408f804200e4442823b07f612b42978c8109661304224901507ca0f8c73e83f90812023c2f985e90c2a2792047c2a711a2274c4de887f114e10dc00c808e895b0fec01083e3095a2a244c444ad80420f8c1fd853307f612b2299c5eb0246271228bc88f10f6114c43b44ad895a274a288c185121113fe4e98989095b17b44de43fb87c200820cbc9b108a62a0202fc96312f2114c4b340498bce275a010c0490042017c0cb84ad1359065e7c783eb10ed017e01081970092017c4cb89ad0a2e148c1fd8cbb12fa232c4da88950d0e156429985410a8626cc4db855b0b2a13fa1fdc04913060124113896280bf00847c7896b00c22574108805f1299008601083fb0a21019e02780668a230124288853710ee260c1f490208a6f17dc29b45118bee144429bc3dd1bde221a288c97d009221dc4da83e913510fee1fd804900c2155c81883ec87f700841fd897d204e27844f1902f0bd2270a1fdc55700c22572010c55700420fec29b895c87f701241ee896280430fec1ee8021045621ca02fc4bb0982154c371805f1c820bb41e983d908e900861fd81970a2200842a4822b10a219dc44585dd111e084c72188668a93155c4ae43fb809208a4109822b130625142a48876832f01240cb83fb1361152672a83b71f6d0fee2f983fb083618544dc41979f1e065c4e685290bb625ac4a68211095b0f7443f4197895a176c29483dd032d12b6256893b04320f7443544ad842608ac1ee886687f717dc2f98fae824717a42ec40498d1e012423e83cb02460fb20cbc883045625ba091c04908fa408c024847d0d1e12cc2608445095a26744e981230bda2622091c4330a3211f41e584bb0be6130409188d1113a1a1c3468de30ca2) (q (ReplayFast.packedGroup 6 0xabc6958569049a021404e874d09960ff477986988557171c36a8ea284db30ec15542678b0e099c75c42639c72227c79a80a91e7609b40ec87bb0f46171c751830d0de21bcc339866d1db20cf4131426d9e7638e444f8f35015209b437f8703063a0a242e38ea30cc21bc433d86730dc20cd476c426d9e6a02a479983791e761cc439285c71d460c340f986f10de619cc3368ed9067a161c1364e399e76138c43e8393038204a41b78e39075a0c0437f87030b8e25cc7514e3983aa1d143a485c71c723a8a4b9c1f312e53a761b88e629d1b3c447d284209b7736ec8064e8588021082738c92f0d6d34ce69982769a931dc46a445278a4e15fa736c4cb0fa915be2ba856f0a19397e2e3883c9c8b35bc1524e3983e60c344b9c9730de138a6027815e8fe702846f940af815e20ac584465789de195c74140af815a02bc3f94a5d845a29726a0c36b1a810a8e2fa82a29c0f0e441b782311c52359a6fec3e3088937ae0b88b6e9b973d4c74680e29a3b347459d4dc7924a35340ad4bd985262f62635cc6b1f6936fe18d86d29b6f13343184da58ee2129c5e7426b84d61ada6cac48f12a713344a94201853608026bcceff03fa016c5d9494b9a62252a6bbc399160e070409a86709ad33abc6b48ea29a8b0fc46e980b10b0e35126a4c4a717fd302e18f8c0a9a6703ec6994d47863e2562694c38106c63ae41428d2899cb13346724d419d5e36147b44d3380b6056a4edc58713b534766e38be89a0f1b0c67bc6231f312f0e1c480b117852ad633d86b70dbe0e8455a85ed12a133966c78f029227079c74e8912971b1adc43c428d971a0a320d0c4a30341338615e8d2a99a30c8c790455f8abe361a64fcdd11da132062ef85fa92a7254c27649bb892e26ea635c62d0de63ae2634c0b7016a004a631c3990ce206f262ec0b71e5d2a862668aa11af1316626b861309f928f626f8a3c98af366400983c7088d0e7e2db8d5a85b70b445b642d985b20b6c19a825b073d314e1e28f4496db17545b64c41893e13f20d0c071034130ee081819c983b138c76d418780c60c5c0c34c1b86da1cba609c0af015a1fd2605c48f1fc529f66708a7d042a31fa12fcd351a62097a164c29b0591300e32b8ec0933f2f84255899e84c70e0c0f9828b04c51d96185830f060e1d925fec02f1f3a047a5f8c4cd1d6e3a8a5f4c38106ca3dcc26683a10bce17b47558ef897cb04f479b819b016a02dc6cc4be18716161c6df4bd986c6372a5e9c211043a306a5c4c45708a62e225e5c03511192e36340869b16752e2e05d827a93bf2e245c68453171503be077802681d303a44ef4aff8396402a123c24703d51ca63948211043a2bfa107c20f04362902134c38b04d12ef625b844c96db1724032497d88920f2229fc53f18de30ec1058a7292af25f44ab8c1d0432314a59dc4cd09dd2bee2668ecf1d912abe2e28064947b10942498474946b0e645744913910a00d422548958dc63f9a31ac4dd0c110ede0188df880cb01946018bd90456087c1148a3d177a2f941db8c0b00ca300c1f48bfc837317fc331406597a601945e5821117b105e602a81b91bfd01965ec8065177a0fac10e8a3c80cb01941f58a3d12262f6406e80d7155e2bec0188057146901960bc83eb147a2f845f48c131676008c1ed8bf10086019431a8689112a3fe4605417987d628f46098b3b02f205945f28e1d16d9304e6208cbb177a304c5e94c4187d628f45f2822717b1304e10e8bd897fb17a45fe4be197c22f620dcc0c503723f7a5f0cbe107ca28f25f0c3e30456300a5e9c3eb14791b4e26685a70da635e25e4c3270ba92ee6005800702b52a260d580911fed07de1ca823104ee07dc2f98377151202440d58f8095130ddc2f9839504623fdc1518a888cc30e0c33042478042091a31dc4970c75257e0d4895e8b3312dc2cc4a35804239b2033c02900cd23ee24988fa91c3134c51a452f86ea14ba2d9c4dd0b65078628d81e0880b101447042358ae208d248dc0211235249e010892690c70084431492b804224aa49bc021126d23ce57288f28cc30a243304bb18696381a5d6c1d11f851636185858c88bb074422e459989861662157c021055d2e767608b559de21ada57bc37f13b110a6214844692b325642764137854204dc56d4aeb86ee15e47654ae98be63eca12fcf5304be3c5a529c587181109861308ae893032604103821d14a52ba65748af704ba2baa5a6c191065d2d066988ef8965f081c10f8c7c954701c40ce4945899a07441b28315128a35e2550cd851ff9090e5ce8aab04862a8c5504951899a2542568cf531e1e3c5a55ecd3b1e392ad626684ec94df13347f941b78b0e02c40db4a5f87ca0fa42254a49957a27c41058ab491eb084c524417591ea05d4631820b14d1288e5a08b4904262d5250dcc4f0426306211ecc37191e08f45684a199302297c1058c5c82eb08741038a5882bb05740bb8181030628620aec15d14de05d450d415d82ba05cc5a64a15942a288c0b58173165d288e50a8a1b02c6288a50ac177030205b450a4b7582fe05ac5c54a2b83be3162428cbad14562f1c1058bb6909721444254b7396ea2dcc6204aa3847e2a8a5cec243177208f45e94243848609045d7463b8b6e18ea2a2c5451c7d1cee39d8cd10bbe339239dc5e10bce341a38fc73b0e3d022613e808904ed) (ReplayFast.packedGroup 6 0x132c4ed43fd8f8e132c18582d9091e13ac35b8d311e76201a185c75f0ed60b642658be085b30ff40eb84e50ea61d343a284e31e761d24185837d0b8e299475c80a90de21bdc0df86730c4604a416c43fd87fa3cec3ac81cb0fe21ffc247876f8996183e1c585871122183a3acc76b0ebe0cd43ac43fd8f8e1dbc26583fd100f29c440f475d891e26c233fcef509e118ce2db844c8213000c0848ff68b9f1d74506459d856a340218ec6331c9a0bac23b414f9d96255a012c0250e1d014e6838bcf178a0844519404f809e014c03940958b3a0c72012c025012a3b740a745cd8456084463f4571846207e42b882de85ff247c435414f812a00941b785cd1f2e053c02689ab05fe273c7828f78829f009404a8f97029e304c57e45cd8b9a031c04a814f1f41173604a8a7c8a5b2c447a243cf879e15621dbc52505990bfe6ee8e0504990a8e1c782a2812b232c012809509ca380c6bf809d1ace05247018d7f04620e447ad809d06de093c30a8d6d1a2607b211ac23106de0eda0a9c0551b3d052e0018017021315a433f40ab8b52201a04ac025015621f4063849d06de053c27284210c2a356c0848e63040a3784506802b1ce601a40ed8094815700941b780ab018e3eac73781a909c60e4c4908c5f0e620eb4071c2af049902ae272842107f200941b7814f08a21a3c055838f1a5a0eb40648615046a15e46ad8fa506a6052c0a986331c9a0194071847682a70bfc2e685cf1c6214342968de08297054c0a5809d01a63eec128475d9f763782055c0250d1e139421083f9029e114430a80ab040a392c03280e39826010a055cd5b0af20dbc6838d2b075a39a41a680851f4a3d5c05580610eba038a695cd07065a0af47ab8de104a20fac04285330eba267c03187609a0f0fa41f38a0c821313746ad8579093a0f6c1f18e31021238b423b840d027234aa1e7c3cf0a8611da67bc4b1095e11ca071cc1301c531be03f8f2298bf0e4c43e8f3b065a0eb2325c5051ae9038e278864b01c52be62a78e3480a700b40148446809f013c0298eda946b2be45eb80d7147520d641a844882ab0b3c05081548ebb1d740568dca815702ac2648a34815714cc27786b71a6a02aa622c477085635aa1dbcd7f076e093a60ecf7b04a5303e6458ca7042e317a5e3cbf5178a084c5e74aed86be2bb42ce847482ab3e740aa4a7d9f2e00922b8c5f50ae225aa539c1a508860fb24bdcd4f14e6085c4bd4a73976e08245e34a5d94fa2974539821918dd2cd6118836f1dc235fa0becb35142e28c40be8a329683140462244c389862bb2520ce9904a123d603188f4923f247c43f48f59822263c47a8a4095e70e441b78e010c822bcc6b78d6d1c42377a579c39104621534700800f1c892bbe129852904992bb62608fa706bd27f66f282c31b25009601287ce8c77122c3e445d989b618ea021c3e907b20f841f389fd15de2bb457980430a7a006c2ec414b82a6052c04a494782323c32093c2890dfd0176212847100ba3852012c947024e232c1cf83f9084a10c409382a7029e08ec272861f1da20f0c5f58025092a1b641618bbe946b267c3d349479196053c272861d05ba3f5c27786c30c462fa43f340ab89161e1405587a69197139421046a39e761e8234ec4dd181d157e1f88414824f049c3874315862a0fbe1c089588657122c3844127829e049c19587811b0a18c427284cb1ffe1f1a195c4e30352157c24a8425024e053c2728d850be6136c26383ef1ffe1f1c26584ef0d6e34c434e8ea306561eea2afc127029e157c3e48781099218c22afc1270f923c1c35b8d311dd90cae0e2815101523bcc60e4127829e049c1958f990cf634d4499878a865713943be87e9099a132c3dc8fff0f65049e27181a9029e13943db8a35084a125419585f306ee136c26386a31196383c2a7861d0abe049a351cf3b128d0cae24a842509ca186419588cb1c1e0f2c2a785c3168207140548fcd0956105467b86a29683170c71a8ed11bea3f3251ac14f0f6e341c272861d065628d416e849d0df2383c27785c316821ada683cfd71a0d3bce1e584149b0b1ec46c287d09a6f34dc7c64d079a0e13ba6c2cf1d1b0a2cea778c4cd0fa1361e26487c89a57027404a4a3586ee12c421586051a56361a3b1c23114690cae79d832b0ec62f9a776cea31e761eea75ac3c507d9251e1958763128d025675a809500253b9e7738af086ab0d543844ee7819e2a9a772c32b0ec62f7a416c5630ecb01fc1fb47638ec61d9441647638eca1d8a76cc1530296004a3b1c31f062a1d8a416c767063620b2769c2a50a12080a6c0c4b11b0115de24587348ae315dc2b8850c9d6b3ad4009473d899a132439e49c38702270a765c03907d9297652e8a7c95332a64278443b8b4a10ea75dc3e907c200ea40fc60f0b0e3a8c40f4a71871629c275bc0391ce61112073c4f10c96039a75ac2330c893aae0a289e29c731b0c3118f8c9a5715d42df4ae985422ba261dc3cb08ed20061fb850b0a0e174a398c34d15ca08ca0a4c4e3073234fc0e081490ce11b5624588008d3307c44da8585082d053e0a7870e8cc32fc4381414f829e073c3c543fd891e224219ecea30b8e0c1c3154335871202c4532431d84660d7a131c0590025053e79d84e30352098c1cc8f331a7e070405e814f09ca189c6b3836f04621c3c0ea8749065a))) (q (ReplayFast.packedGroup 6 0x76c08a81db027e01ac0ce4151909e0a1c39181d9070205444ec880b0f4e255a0a8c84f050e1c8c0ec867b0d0234c434d8efb1df23a8c7b487e10b86206c40e81511e9e11f42784287909e1bfc42787ad050e255c0ec87a7939a3b02143c2870f1e0764149858d17b21e84264852f0f4d0a1e1cd82868f5b213c3d64287850e270c3a247ad83b234743d6484f909e1c3a59cc4850fc12cb626e857915ad213e0ec899e90533ff47c886b68d5b172c44b86ad105119d62e5884e88ff1a6c23f46378c6e19d47d64a7b89b2315a525c395125d23e647c8a4b189e086460c4a598016001c0af490b8886067247cc8f9041a089452c48f998fa082c53d485d9216217411288f895132fdc51b817b1671285e59b8b2d02e2285a0fbc5f303ee353405c8a8897d3068c15f819c97c30af41fd48d38a0235b44694bb780b6068a0edcf3503b631a25c5cf4d033524f62b18dde814b3fb40528d9912790a8615081111dd12e0603884a303492ba672d8e1d17152b662db8ed095af0dd46754201864a080234ec5c31d5515fe2b9869c8a7308bc3af85391ec1149629285410afd2466038891895a317143158994853f0d4c14f80888ec3004c6cc876084d309a479b4ab984622ae24a5c3811a8504364a5810c957f3ce46364ab988b60e644924ab5821e04540094a99892e396221dc5c51e02360c7574423884610ea53ec1e3002529c62ea80650b8a1d42188c3110e8d1da6269844886130c243b44a4f9c023d6c7df8b34948301946ac8bfb0bc630024e8c47308ee10ac6b58ea486630cc418b832e8ecf08c41ca8ae88da70c343b343b794820d4c1db45c98b921b4a2fec4cd0bf9121e24383870b961e6c254885480c7018c3eb4865870a1724432479b912e04bc3cd495b8de21aac4ad494d890e25324d6c23700251b2e14386ca91470c8c730462789ca35221c1cff10fa10a8e11b831680c7018c0eb84cb04be1f8424389d080c7097c1c182a30fc2121c27286270c3a1c145ff83e900c628fa3cdc5cb1ded0a8e1c18a6513420a8c38784cb090e13b435e864711461e72151c9a1090e132c27486b71a62225c527879b035226b43e1823106de0a8c7bf8e01136a08d40fc856e94cb07543874a4f8ad626b64d08487099613a435b8d31132a1eaa1c1c9a10f361f3c243838309961f0c3b7c891112d0e0e1c981a909961dbc27487ab0d6e16545638d310976381c1c187e706e20eb41758dcf0b0a2e2a3cdc4cb13421e6c3c549a184be1f824a6c5c51b7d1d7644b875c924b02ec7488ac691732244416c897132a1e82404c89113291fbe2ea8aae8f370e344a6475d932a1fba397c9950f451b7e2e28ffa8d470e244a6436586ca0e047b98be9156a19f46988d3b19023be234fcfa3149d1a4e03182911531097e12f87d68b430dac6b4425f84be232a2bac6e504de229a156c75d0e0509ae41682ad07ed097e13584e30b2a097a2b5c4e51f3509ae135875486431fb42b58808821b34c469a8f5915a204a40864317872a1cba169c703010e1e42156c23904f109ae15682d3062e0ab4190825f062e0ab41de86a30d86188c13583010f9e3d541b1879c862f0ab418b82d385a613941de861d07430cbc4f58be685a713941de861d0d460cbc1698be6862f097c15683bd09ca1874272894f122a353418b42d38d6e0b4c18f87ba86430c8418f878086430ef424784cb09da1b0c311878107020e841b18778862f0cc45f3831706410ab63c581cb0d26097c1c8869f0d461adc35c8d351baa1f9c3e18d3110e2170c0e58d3515a23d64094866f03f226b42e1823904620d141a9879d0f6e077c15687dd084a136c6e885a10c123974784851d177617745db4091924a344c2b48575000622e4462809101720222351c1cb0996268234fc92917191a4e2fc825f09ca185476e848f0d2637343cd46938bf21604603856b0f390e0e6e6879c84cb0e0c132425f8d461e94351874d04be1a4c34780a91e760e2c35187bd0b0e1a7c255875c84cb07cc13246938d261a8c3a646938d461a4c0e587828d471b7c3514a0983961dea36fc25f0d261d540e5878b0d1e02a429446a38d261d1426581cb0d461dea13fc27f0de913ae27586de8fe32ae455f820d15ad1a4e34987f093b7021c3bc45658aca0fda4e7cfed01e11a4e349876b0f5515962b2835e8ec3136c62946938d262e32394c38f09ca0fea349cd311d721d82232c46517fd18c60e786308a530e2c53242ab870e0aaa123c529048d0c76394869282fb0c74102415d82ba05f223fc47f199d270e0eb8c0a8dcb0e3c60d42db88a20b6a241c4830dc926ae0eb89c2926707344994957804a1f82074c04d01d116662608598829703340a540e39ace08c41c88ff706de038a0d9c37f036522be4b588ae929b072c56c491f87322e023ffc37314111fa60e887e884d302a413443fd899a0ff23adc0b11e510ff61b2848f1a8d0c2e2478dbc85b3132c3d2425f85b2097c18587590f490c2e3d1825f86160ff416c87ff0eb6097c40fc4cb0f05097e605848f04be25323ffc3fd05b21d6c26589e50ffd201e69a8dd2855b16a408382ac8eb70b645f044eb9a623ae2185c30b07fa0b644f284eb0eb51d7e1be875e87fb0b641fe87f18f4a1d343b5cdbb1d711d7e1428e4e87fb132c1fe82d909d61d14351c48f13621a8a3acc7ab09d7) (q (ReplayFast.packedGroup 6 0x1a1c2c781f50096173c2a28bf281130cbc14e815a806300c420e87228063022403a803f020a114415386a3073206a448b8afd17b634fc31381bd096e12bc1008d4d08be0d1411b814d02360f14226844717d611940188c0701460234558445f84ee09f46d082eb1cb623a2018c3c30352245c6a683991a7e12e425784b7037a2f6c18b8237029a046c22684651f620f9c0188c05043e2efa100c32f1f7a2f9c0ddc227147d022603a8c0b020901d601f82a70a821a8a01fc4e5007e0a9c35180750176108203ac4e50c3a0db430a803f0c7e041422882a70d460e640d4807506462ecc1c58e2112be02247ab80471b661622044c4e50c7e0a9c3518399020a114430e807506462ecc1c5895f007e0224210407589ca117c30e403f89ca187415386a30352139431f803f00ea15d41cc81bb09b235c4338811b078e070425b86330c2906ee08284510ee213942538075007e17545b3806508b22fb46c68545178d01d65d9803f854e1a8c01f80bb00e900fe1b6810508a20a9c351839909ca00fc26e8d2d0c2a2ee41c580890b6e3d5c78982cd101a02ce20580f081130a9c3518399020a11446968bb91e422ba427284a70ee236945fa8bc7160614040f5821f176901d615386a3007e02fc0dd836d020a11441cc84e5075a34b46d68fbd02b601d430a84d90be616dc1008d5480eb04142288d2d17720a9c35180bf017a0db41cc81a909ca129c3b88da514662424471826f04222f1201fc36d020a114415386a30732139401f845f064637145d984b70c2a17545dc8fbd0b6e3d5c1cf85b31e2623b40448353059a36b402d827b1cb6283201fc10508a21dc427284a707f20a9c3518399035e06a412c845f06462ecc57886151f7a28cc299803f046215e4457403f807e114445e8bb91bb2027c59b8aa7003201d431080b288bf0a9c351836d1ec50e2e1a98d32820b041415386a3071626e469685d5182a01921c5c9a10fc2255c15386a308be02a405e80bf0716213c3aa870f0d261e721c5c4951e1a0e2c231454186da0e641d944638226004a22fc68f020b041422f846317c21504031876d06ca1dda2a0c41d020914f613b8d6f1ada152c72e44dd81760e640d4823106e6271404d88c5145911962a0857c88c70a9c4dc86a288bf041415386a313721a121dec2370c890c3e23e838b109d041618782a70d461f84272825f02920054271839903820fe40d483bd0c3e041423e848b07161dca1dec4e5129e097c26e8ad70c3a3a1422f8b8117fd0c3e15386a30fc2139412f8149002a0fe41cc830f0c3e123c082438b884a3d42082c4e3038211945ff806508c62fcc29e803d87ce0f841f48c0517d628fc01e859102090c3e27182a70d460e64272825f038206a42f984dd15ae123c272861d17fe3a1422f41b790161eac0a886a3061e0ef41c58d2d036e1d221c5c741061f0ef469681cb0efe0e2c77185c5025e0c3c4b94c03899a1d5a351c6a30ea9216660188a48d47202c351815110b11ff624387fc90b3216469684870efd1d7635b8d310eb9315e2728d5298a7132c3a64c4f89920b62351c80b0f56054462787550f161a8c26687e68ff7121c3fd4c4f9016302e228868589ca1874342480b90161f82342c6850c4d26ce3c889b30f2d16863bc878d0f0a16843bf480b8cda1eac60589490bb21f745c0880a9837073c3874c198e221c246a086fc981729941728a6513ca1eaa39ac3890eb51c6e38d8d410e693006266878c97ef13243c24be1899a1f8a5e1c06b002519b60a8866d0f9e2b760e8878a8cdb19b43f0476d80c61db2336ca650cda2b745d6cd1d0fcd2b763d58bc30fa119b653287ab0cda2b745c0c48f09161d542ec87dc96ab13243ee4add95ba02c43eb84cb17592b766e980b11a6a2eb433d84c90ebe1f741cf879c8cdb1eac5328add091e122c336874a95bb3cac6e94a6582a21e2a4cac119170125262728f1491df2d547fe48a791de21b244ec29b028a2e2a432c13110c9206e44880968dbf39c427642fd85fa229a33cc4cb105105460a887aa8b3f1424735415182a21eda16ec59f054909963a381d50e01080625f84d9078611320edc045113905460a8826505ba369c272861d040203240ed85d51036171472f41db83b62b7423e8d870c1d0b7613281511b4e0b72274c69b0cf234bc274466d8bb21f2216ec4e505ba00943e589950dea1a6c3368d531e0e1f22336c7cb132a1bd434d84850fa2133427442dd8e0a3cc43c9426582a21b7c3aa80630f9e0e4c272894905ba34b42c38eb90de619b43ce82650f8525261b684e512911b7e36f875490131214404480b8992183a36fceb90dea1a6c2478a6509e10b766ad857917c240420a8c1510f6d0b6624286de82a3054416e841d17ee0b6410087a110161e9c3d44bf7883a018c3a24add892e076a4e1cd71022603f471d42dd85ba0542427c48f15b920762428dcc85bb0e6c272861d05ba080440585d50192207406485d5182a20ac690481d8b8a206e2c38d20901712740ed47d5890a122c3ed47ad89961e9e24289b084ff2654242827e84030e5c10042dd85ba1c8e03187548617171460a42dd8e460e6c272861d0d0a0b74185875486fb097c3a8874d090a132c274430b83ae0c2c2648d290f2d0c2e0eb837d0b0e0c2a391c75506fa075c1fe87e6850f3ae44cc87d483b7) (ReplayFast.packedGroup 6 0x43c1c28d87029904ce00a803f0652006402985d90216361c1928f3f0f75042e04680150032014c2ec810b0656005400c80530bb200fc1928301026613243df8fa3139104ce3f4808c8217271c387408d802a006402985d9007e0ca4180801b1fd609ca029c05308fa005401f832506520c04085808d0232067409481330e0a06d677886570f7506ce32b881482673f4c0d9408d8216014c00a803f064a0ca47eb8133021e0e140a6808c82673f5c3f48c188217005401f832900361e04029847d002a006c01f83291fd604640ce81290e260c9414e80f396761e32029c019002a00fc19484e5137603cc00a803f064a0ca4180805281e7006400a803f065203cc00a84e5137503ce00a803f0652006c1808272803300fc00d87e1090a005419487e1064a0c040ed801901e608b43dd40f3808206d47f04041914a1964355845c8033046421883290fc20c940b082a70e262f3c5998a2f169a00645b080f30082042c326865316da04ca0edc27303b6361c27686b71a6a22943dd41db83b606d41d2868108fe1efa139c71317ee13b43618623074a1e02116c385026221942548f2683b70dfc45281311a6a3c9c0d9867b09920d8c4e4871c836b0a541478718829b02b40da410f891620ea029c05309da1adc35c8d351a76043c0468f2d1d060ccc41d8eaf107d043e27686c30c460dfc4ac89c90e41014e42489c70e7900fe00d801509ca09cc0d181a5021e045401f829f0be60dd410081db0286014c10185010a8e2394706403f802a09cc0d2811503462ffc51f8be7007e0a8c116814c8547051459c429f9e42186208fc6e3023e080a14ec6c30c461adc69a8fdc84030a6c6a582711569076e0af820100b6076a139c01504e6127401e427d8bb204647ab85b703360b2c52c8f1284e700541ca829b1a9609cc2f9837504e22ad416485af1aca0a6c00a8d4b04e22ad47118e61072a139433488cf03f2187451f8be7042a2f32139c39509ca09cc1b6898c84e7139430f8a3f17ce089c5ed414d829a3012138c1ad05450806706899b00b6057c101800b0c85023638d873880d72b1c09d813508b602ec1cc806b011904160c88ac701760e64078808d15d200c421c409186ea187456b85250c09006e1cc801500360a6c09e860b064a352c56d81f91e66199479b84b7017a2ad40cd810118c600ac70f82ca80370e6400a8f330079005600d82a70d460414272801503ee334430c8cd1129e22c200ac2010122139430f8015065e300c5f386d306ca0c22100c01b054e1a8c082801504622bac10040918036041415386a30ad63c841c88373046217cc0484105854e1a8c00d84e504e20414668894f02123532138c01b004a0a9c35184e504e6253c0828d4d122a006c272861f04e20e7c3b88906820b006c082895684e7006c4ab82a70d46334408242718c3e0e7c253401580c6006c1b982a70d4608c427282710c2a3b7400a8957129e041448a8316802b005427282a70d46006c03182710c2a3b741b9823101363fdc1268021062e0cc45f3831f091e3bc457f87ba802b139415386a3002a006c03182710c2a3b741b9823104e6255c4a78915062e1fec3fe838107f909ce15386a3002a006c76e83730462026c7fb824d00420c5c1d0427184622cb46ad857919c23c8212cc9b10e91006e00d87228403097c53841fb880e11120ddc6e312ca047e2a8847681133764777401b883a006a021c5010a0615fa00dc01b0086022423e84850fc2109476883c31e1a27f415f8bbf17ce086c5ed408980862ffc00a801b008612543f08bdb054e1a8c3088b9d0e25010e272801b011234b401e801b09ca2b6430a401b89ca010c30e862708a20fe400d40439a5a010c01ec1050fc1006e4278bff07b20f9c1f083e917e630145f58a3f0a6a006c01e405383b6266a021c043054e1a8c1c880151a5a014c6d7884f01521d5427886b712522fdc16786930fd9014e00a8043109e3efc6ed805280870a9c351839106da0ecc3aa84e50c2a18fc15386a307220db402186350ad215cc14f800306be0a9c351823709ca185431a8573037607ac04f82cd023e3db413941bb89ca185431a81bb081609ca021cd2d09ca18542d785b50c7e0a9c351839106da005412c82bf05620af413e8f1b008602341008de71bc209c40fd896510ba0d7a021c84f04fa0fe4003854d1cba001c22884f10d7a191c14e827b1b52154c032847700863aec04282b70e1d0b3e38a8aff0e650ade79e80ad0fd90a766f382710b9d09f61678e91134608dc04f827381a61c3a12cc4e5054e1a8c1c883fa84033a9c13d81fb1cb907d632f8e3e837700ac7e2416794da17346328cb8829b016c6d8410588a21fba046c9ad0a9901ce11c827c80a3014403940899aa6186203ac2db0f8900fe52e80450a7d00c66c6853d04f5005603a803f020a114415386a3073206a42728031017602f405f8bdb0c4e10c404481c116de3fd46b884b7095e2fac338801502362cf422680f3011a2f9c0b3810b0ca2108434683f90775023648b82b906620af413781ba811300fc082845100ea0a9c35180310176189c5ed80bd0e460fe41e18beb011208040a6808d17ce0adc17581bb977e081c5e6408d84362efc01581ba811306a448b80bf0732371c21880bd0176096404482d111520534139826f002a30245e683bb0a76))))) (q (q (q (ReplayFast.packedGroup 6 0x13242668091014a024c4a480f1865225d4436409389ca024a052cb5500350246272839b03a20242015c01900363c4401584c9099a139404881d11b0e024e6a98ef081231e346a98784805701ac56380bb027604d404980f080370264015801b113e0062015c41d0036018c04c874b04be018c3a889cd06f9006e015841d00560a9c00d81510b2a12ec25784b7017601ac1cc8f330352024423e87d502321b1422482b105720d7c11b80a501e10246153801b02a200ac22d83991e66165425780bb0132139404881150f3a37343eb41158b0217543cf87e30b8a2a0474f87d8821f045403781a48203390470e83ec8057006415380991e4a05441cc8f330202199414d8f370c160c946a5813d096e02f44108ab503f209bc13a802a820302640878019054e3c940a883991e6604043f0410f80320a9c792815107323ccc59c4101803202643b780f38f760764381402b8202066c70f891f00560b2a04cc2a7013206dc0798d2d0722006c492823913722b1c5dc85d50b2a12bc25b80bb06da3aa46f881a909ca2ba430a810b021e0964031804303d61f842e28caf1a06087c625410f8ee23d5c20e852682170e2c5dc84a70b6e3d5c12382cd101a40ac20e89ce81e7006404c810b1a5a03cc3688258821700641538099036e006c79d814904be03cc187825881e7075415640e7861a275204ccda70037006c3c5405393323a8a00dc01b054e014c3d588091015014e27281af003202640e880530fa20dac3a980e70dde34ec1c18eaf14de3f543e485a311bd039e751809710e21eec34e87ca811b04c43564053803600640e881af09ca1d4c029852f0bb21eec7ec89b080a7006c00c81d10c76206c0e881af09ca1d4c153866d0f96014c1ba85f3064a080444e405393621eea00dc01905ca006c020c4851035006e19482a71e42202a00cc2a70032054402980411802006a029c08d0996014c02082a70032054400a89430f050236153801910161214153801902a2010400a80530a5e202c3ae84ec80830a9c00c880b090a023402080e700321eac778810b0329023600c808c80830a9c00c880b090a0a9c00a80e70032202c22880f3099a39ec02040f3802a0ca41b6805300321eac1c481191e4e04a44738b8a81cf0a9c00a805301ce3d5c2b4852f0b6e0dd400c87ab0712069c08c880b08a203cc087822f0ebe0a141b185390cf60cfc0ee8296821f21643c840e7802a014c2728329114d014e15380191016054402987ab189e1e12029c0190f56014c07384c91b0e1e5c085c75f100e19ea073c2a70032202c22887d5011b1cd43d5405380322d54153880b0f560e24029838f053611443ea801506521b7a029c4510faa20a425484c910ca1efa00dc2a70032202c16c87aa80330064029801b011a1de41b180e718020d943c640e7802a14bc34f877e811b006400a801b1e221e02020c7c510b21f8a00cc01500a6006408c808d06fe0104192879d12ba19ec69a8d2702520682020c08d06fe039c020895d0cf634d43e188a50fc1010604680e70f2201043cc408d81ce00540298f11021614bc778808d1ffa1f2a046c015011a042e07380151e2203ce3dd88590f95039e00a805302321764073879d0fce0a3c54b8f0d0fad039e00a80531e2217647788425092e04643c987d101e61b9c34d80151e22039a079cff31e06168c71d884681cf3bc4277408d811a1ada029c01b00a61fb4029810b00a61e5c2648015071a215441489b30b863aac3cc405380361e2c07380530fb9039e07380f30f91039e26480151e22005431d838d10aa3cfc79385c30f7604a44f1408d85360c9452540538992122c1b1828f0b81006600a801900a617cc1ba808d01ce176401e40e780a6039c5c087d48217122c3cb40e7802a014c1ba84f10d6e34c400c85f3011a3a8c3e1408d85360c94073405380a6042c087808d00a604cc0798015023211f459c8593036904ce0998015021e0464046847d00a6006c3c08329115a168c600878d1b1e3fca099c015021e04640468053026603cc0a64195899a1e7a0a6c47d002a3bc424287e10b2606ca099c01b0ef1043e0878fd70c61043e04680530036005478886d4821703cc382408d811a014c079801502323bc43e884ed0d7234ec3c98ce51fe61f1c2d188b281e73c4400a408d80a602343e88391002a0ca41b684e5053e0ec2073c2011e9902360468fd709da1ae469d80530032039c079801506520db40858f4d032a3542085c35305a23f5c1c28f2901520e444b440f387220054194836d1fae13b435c8d3b0d6e03cc7f985a302160a6c46482c700420802085c5a50f7d03ce207879081cf1e4c7f985a50f91023600c8053003600543c0836d011a0ca42d0829b1e9a2424100408d802a06647904053802a014c073808d167230644a3837f1fa603cc1d1867d1a761c4437e8f030e0d03ce14786fc81cf3f4c046837f052a0e8c072c67b1a6a24ca046c05308fa0e6c00d80150e262ce47f581190b2627ac1d286810d3603ca029c70f138e0e6c00c801b0e26300427686b90d8634ec31183a5060227ac3c685fd12a215a42d180150536352c030801b01ce039404280a9007e0ef455a82cb00562214009892d1fdd00fe4ed8da30fd5006600a803f0652006402985d9021604cc2bb808d002a00fc19483250032014c2ec810b0266) (q (ReplayFast.packedGroup 6 0xcf43e18327028a2462029c097003202cc7eb80530fbe26943ed4053812e0064059805315f61f8a029c01b0126025c00c80b30f1603c402983270e51014e7eb805281673f5c3dc87b506d63b3c757409781661f743f089a9012d02ce05a809300362fdc1b887870f0a16a4059877f064e37c43bd811586322b42059c0b31d9a1b5a079c0f502bd03c62d483070c6d03960e78db6817f0e3405688b509de3cb475f865b095611f42e1862d032902de3e28ec90f7d024e3e7801b01263c943c5879d0e1e039457b40a5814a13ba049c0930f9d010e0d680428127107405b80190f3a1edc3eb809310f102ee4a287e6816f0744053c01b0f1502961bf8e3881271b0c31189f880ef0d8418a406b824a06ac704404389b2131c1fa8a7a803701ac052801b00d6010c3f084e3027e385c03b80a7017602fc6fa85c3003213bc7e686b91a761e4c05b8f1d012502fe05d806b00861f840ec85db029902ee03b801b00d6010c3f084e3027e385c2e18497084a11cc1e58f3501523ccc2ed83790c1a1bcc31684190b0e157c39340a7803601ac3f080770175029643e87e080ef006c021806b00321f8479a80a5017e125c21284e3027e11cc02c80c51da20fd403b86c71f61029624b842509c604fc2398399014e016405e80a4817f125c21284e3027e11cc70b854f035217cc45f83f3193d02ee271813f1c2e125c2128473035217cc26d846701760714150805900fe1d8205dc4e3027e385c0d48497084a11cc26d85f308ce153c2e9850b07ee01fc79a40b7816e20bc2688830816f07641498bd9051a132c41b40938fa202ec5ec406b80d6010c465406b80d6024c00d84e50c3a128c4b34093816e01ae1c9806b09ca024c3e140b780d6006c021801901e203cc09e86651e6e0a8405b80bf022a318a052cd990db101ae03580a4822b002409840a5816a02943f340b580321eda035c45100860b443f7801b035200642f9806b0b4602d41c98371022a24741d985ff1f623f044ff81350266166c7f4825682670e4c00481331185045600c804308a20b443f7806b0b4602d41b88393003606345d981c1017e02f425b84b9022a002c04f8fb10bfe1dd20c6c0190086114416887ef00d6168c05a87b705320e4c272812907f60c047c34133826a04ec098c4b7022b128c53d40b581e2172c44b8307090a18aa035c45100860b443f7801b09b2006405a815100d602dc1c983710382182425b84a303f502de3658283029901ae05a85f305a213640d4812900d60e4c1b88609016e095c08a84b71f163f7c69f411589b222cc0c681fa816f13640048117078e2ef446140b5873202d40de80bf017a366445940b5873217cc16881a909ca04a409d813500d60dc405a867104ae08dc1af8ed3050102d61cc8117078e112c0c883fa80d704140784053934a1f12021c04300a601ac20e801b016e1f0422d8114808701ac0988151083a006c02181a10e5e02d4416413188b6014c035841d0f2220743de405380d6014c5f88150822b1e6414387a880a70454035841d003602dc00c8ac70252014c082881080a704140298832822b01ac44b86f50d3613344db406b883a006c05b8115034e04c40358841016a04ca035c45b108601ac41e4131883a006c05b81a7022a0e6c3e08f3708b602a43cc81310f51069e0d38115083a006c05b81b50f863cdc05a80a90f2604c43d141b588b61f1403587ba834f1074021c381034e054402184cb090a224477140438f2a010c3d241a787022b1c09484851dc6209c44840b59e6e317409e8327016a0a845e18be4822b006c05b81150fc102de79a80b7016a366409f84971545045608a84510032069c0a881b3860a1eaa0d3c2d1158e04a40d3806b020a1ee20d3c7b1020b0c1c14c82aa80d72b1c09a813b00d60dc40828df0822b107400c837b0b96225c37886f30ce618b40d3815105320c0c16b81150f1e0d844a5825d04b6105c3ca4115912e1bdc311839b05a2045426584851171069e2e58ac7025219243d687b283432af4377419b8b0e1caa059c5a90165065661d8414829b1c143c98f310f45029624280a482673cdc79d80a9108a14a44114131845e161c2948269050a1f1a08ac3670f4a1f1c3de828506061b8200dc01b0fb9042e33087108037006c43e833b0fc1006e19d87e10bb6006a078c70103b21ec205dc7d103b21c42059c3071f59029618385c881270c9c1fd4043850a0a0a00dc7cf02a20e0401586f70c46006c1b08d6280573ae43d5401b85121eaa00cc0190036132c015809300860b943c5409380c61d32021c0190056010c048c70f03aa1d52021c2a7005606dc00c809106da010c00d84e7099a12a427289b91a5a024c60187e30f361f12049c0bb158e26e41cc81a91eae16dc08580b3138625da048c0190056006c26680911806075c3e8409198ae010e015801900360a9c0db84e7099212a43a781d503ae1c3c6c389b91a5a1f6c3cd87be80570064153802b0e1e073c5328019003600ac38781cf0996132426680911e4a1e0c3c687850652010c2db852f023209f474582ca812302447888019003600ac38781d90125024600c8399003600ac38781d91aca361a015c0190036132c153802b0df237d4048815101e23f52048cdf50df2176473684e709963c443e38fd5158e04a4413402b854e00ac0a880190036) (ReplayFast.packedGroup 6 0x17a4645401b89c235da00cc7e5002b026c00c80910029006600a801903b2074200cc05300361f3c04d80770722133400a84e5097a06a401582650032334401282311ace3b743f088af090a380c03182588057005425e82a70056005425e84cd0bf202ec5f8804080ef133400a80770396024c05a8151013102d605a8077129a075c3d48f3b17e21e8205ac01500ee075c5044093802a01dc07f8265097a00ae00a81d50bf2024c79d802a80ef1d140eb810c808306cc3a4402b929a1f8200dc053099a006c01580250fc21f3c0208f1112f201dc3d387ae8127042c38040418f9e006c0298041005600943f081b502a1010600d836f005600943f084cd002a024c01586fb003600943f084cd0081024e0e78e630f4e1dfa03bc02b003600940da87e080a71f9c00a805303aa1f3c3aa80cd09ca006c03b809304623a32049c01b019a00940a880931ab61f842d187ab090a0452049c0cd003600943d587e104fe1f5a03bc0cd016a005203ac5871049014e04d870e802b01d400c801503b600ac118802500a60e6405b8373115204f4192860b1c7a2c02029c07700ea005402981dd05b61dfa03bc07700ea005426681ea80a701d400c801503b63c44272894f00a501de03a801503ba00640ed8f1109ca024c3c6878100ee2cb41c0881f0379024e03a8019002a076c78884e503ba24c40498b2d0c36248c3e2409380ea00540ee8931012604143de409380ea005400c81db072a0a6c1928077125e2e343ec40778be606340d340758f6e01d403b848f0ea901de03a848503b901d604d8077012603944a980750eae1f1424387e100c60cf42d18ed080eb0774550807503b903964a98077038a024c3ab8063030e06443cf871101ca372409841918eae018c0ed8957032206a40f88641136a02a42c281de83e30dbc2b88d66838b07dc0c341918e2207c43c64187830e024c0c881fb1806400c4d54191830e024c3e88d950e95061e04981dd127e2a843e84093812619fc3e140b78baa2abc0ee40938e1e01dc05b8093032207e40c382010f3a1f840e280a90d250806387878b03e30e34796418786e2136c3ce8367063613c435b86b90d7607c469886670caa168c7718609067215a40c382a9052209120fcc0930ea906460ed81f90e4502de049870f016e1f3c1c084f10d86188c4d589d90e8502de049900100c606440fd874a8127076c00d897903ba24fc3e7407781263f5c27686b91a7601dc79f80b680ef024c03b82010e9e36543ef4201812601dc7eb84ed0d7619543148757045a1c4203bcfd700ee006c0ed820112f21f22100c01b03b618a44bc87d08127024c0ee820109921c3c3a784f10d7619541174201812613b435d86550e1e0804117c7dd045b041c0c3420183ba1d520fdc36107de0c4c18840938126048422884e5094e1f743aa8107166d07e61188fa48127076c465809306e2006c1188f6a83ef076c4bc801a83e3123c2e285f11f721b5a0f5c8ef03b9077e27486f51b9d077600d802b12ad076e3d5876b133e07443aa41d7899a0da42d384eb0bf50746015870e837b19d43bf41a786e60c9413881a7053639846a58a7c836f08c452741b5899a2692058c0b10dfd06ce79d87e0836312bc25b80391796111a072c79f03be1ee204dc41d01c90266072802b09ca1d4c3be80ff0132026c071410d81fe1d1a082c38d0cf103960158722817726943ab40a58b0e1fd2029c3250ffd00ae00d802b200a1f0c02987e709ca18541da8bf1011b0ca43db4053803600ac80280530f86171c16d83871d4601943f086f10dea21f4339865d0f163d4c08680a905320c1c16b81f10c821eac230826080a7006c015900500a61f0c05287ab011a0c143db408d9aca0ca4072834b011a21b43ee40a5a00a1f0c75186f30c5a1bc433985c7070a08c46b38f1115d60c043db87d70532041416b81b10d31014e00d802b200a1e2c3e18053157206ca015c7cf036a06dc3c580bb036e1e2c0da802b00360ddc05284cb0fae026c2bc8d610f560dfc69b8dd2836f06dc00d8ab90f5600ac272861b0192294a0dbc02b01261f5c00d8ab90eb106d601581b506fe2eb4086c7b7003606dc3eb810d1a8a1eaa086c4cb003607dc3e1810d08fa3cfa086c7c312621f840868b8c836f0dcc04d8579073e35843d58b5501ca12143ad41b58036014c3c5402b8f9e2b743e7841d00362ae402987ab0fae0fc401585870a52132c37886f30152183c339862d1e6e3cd420987c30fc2115422986488087010c53d41a7864a08020d0ca15142d065626784228323018c629418d83561d9a0a6c1a90ec503fe15381b681cb0a9c40540bf81fe0b72031c16100c5029e0e388608127400400d40539572054200dc79d014e006c02980e50e1d014e00d85f909ca185402984a30032244c20e85810f6e1f5c74f8a2a80371f9c04980a700361c3c05a8b9d015a384c3f08ebf1a6a171c35b87c3028a02fa049c09306e21074038809300a6128c05380190f6e1f5c1b383350f5637c473183010f86077c14c8ea3020a1bbc094866f04d904ce39d8a8080a7014c3ce413185222eba029c01b02621e140298b550c6104c602984c9003618c43c5405380a61c3a078c2d30f7902d660d878a816702cc7e382410e7d02ce62383c11951025e7498ce70349014e3ee848b016a014c04987dd0b52))) (q (ReplayFast.packedGroup 6 0x17bc60f41d9833230840c98c25185a178c1f18c2683330f2c0b08193184a066461684531c361a5c2f386b1183e1f8400a8477086a062c59f419982c2064c1e5806107720fb42a18c251c621564615843308f21a3435880150bda114422a8c1f0bae0bbc5b84193985e064627d8018831f031c062805512fd02fe4ef80bf198e116466b40bf88aa0642055ca3117be05c45b1408d86d61e7203cc01900ea01a403783290326063c193819902c201e4228818704e60f9408f81d10b06099c32583cf03da098c1218a2303e6045465a40798332063c00c8075064e064c194808d12fe2f2405583dd0fc203b41d483ab09a601c4387828300d201bc20d83e50fae35cc2148d97017e295c1af8079046601f411b8087182607d2076c10907ca12dc6b940ab80e21c3c194818f12fe0c9c0cc83010156184c047888108363a1c76e8c1303b102ae3f081d10b0602ac1ee826c815703b44688d0c811b023403a4085869a3e1403b40839b023b5203ac07100de02ac00c818f06020a0426f80830036375c04280b700ea2f52042cb5f01520184143870e81070a0400c84df0332063c0c980ab04fa0fac038841b00d20f74239842d14ae12fc1f2845100de0c040b0806104fe08cc041808510061bec4e482950c5d020e04180a90f021bec143c2950cd509fe01f80a304fd0a060558281050b08b4032428185021752141c1ad0356295a12cc0a304b10a061928e5500de075c0f683eb0156378213fca9b154e2aa408a8aa484fb01c413e87e101561c3c18087cf13921aa433d427d8156063c0cc830104ea0f7423b85c30f9e21c41d389c884ef137c70583dd128109d6038870e815702ac03881cd8f161c3c0e687ce84e7134c1f28f4484cf0f7423b41278f921e140e6870881db11542298ba68157063c00c80ed09c207041cc827301560a5409340ab8032063c5af80a909c207041cc82670f56106c76180aa84cf063c00c8193033203b40b084e103820e646eb819b07ca0f741f58b47170632ac64d8ca31966115408a40ab84ce31ac0554273831e006407684e103820e6413940b784ae02dc392427388361c143e38c6b0f4503b60768b5e821b04345b44263965e286a0f9c1f3187e087c64e4243989231e41038cac83e731c464c82071879010e24b8042830b06141314195890206520e2c32303e5058e0e28162800b15a400241a1848606820d9c4df036502de14580b6847f136c11f413d869204f2135c07f04d5010e212805d1c2a04e402142718a9211542298b84830b06145cc84591a05026604c86dc84db33f467a8b9508ee115c3f0426996fe152422b8ca484cb08c41b7839106bd098e5c98cf308ae33ea130c565098d097e1f6841b088506d626f81b4832b1a940ca85a5099e0ccc3538ede84b7100c45f42598b0200fc0458aaa84af0a5412b41c99bf60724382425785162092123c5d500c509160d2815d0ea903e607c80fd03ef06740fb4243848606040b68a2484872e6c0b58a7484831eac4f2878a847f16b42b3423d8b8a1c2a117c07f04c504767cf811c845b17143f04229845a34641148d22845b08b42ee85e91a2108b668d85df1a0908a62f18d0e84032d6c5ae85dd16b107ee38080870f6500fe01f86fa83f3021c3e941f782ca1d520faca91150e115454941c983921bea039c3f70ac601ca0eec36f1efa1b3c28e81dc83e70a6c1c782fc83e30db445141d183a21eda0f5c49b03390206040835e83cb0e5c45481c1028e1cc20efc2371e86020c13b8d6d1ade24f20eece75136900c60fa803083b7090c3ce41d98f161f8477587c283af141480e41d58b3e387a0e8c5a70b52213205dc0bb119d073e48d88870422218a04dc09b1df9072e0e581cf185208a462641cf8446086c65841cb991e336410f8c36838b05cc0b58b3082c728740b18a28837b238401b8d3c836b394c27e41b3892623ec1798eda810f021c3ce4115886a04520d3c37304a20edc12641a197f228e40b88b6a83232e24666418588a611545d14165942a05920b4c18516cd05960d0816902ca05ec5b34169946605a450f418d8f6e041c3ee418789be126c62c415188d62004263410b92b63be2084c4d3188103ae09c81111e35033e4b28bb7040502764258a371556033c57a408b86422012036c79d1d3e1f5a002c71f1102042a001c005000615a4036835903560d1c1c880eb02123fdc127809d01d219a440c8057017207946f3808a81d706b40d480c300da000c2b48057009a3f0400f80eb1102005c0018569098a12d438f840d07c6032a075c1a91b82240410888fc817318940a880070cd101b61a38391075a01b4002c0b901d60012036c329035606b452b806d0026015c0a8c625111a022e065808a827b0d5c01082c482630d0c4df41159c9235f400a410d97ea11545f74015802a1242085c0150e19041624f844a81ff12940d140f189f60fb2072ca3f1bd62ffa05dc5f50bee143205bc2890e6d02d606680f0815707cc3de40778682399a020c04100ed026e11e823f04822ada04cc43713ba0192049c015083e1f92048c0910fee16943fc40918b4e02aa03bca691616035451a406380c6167415a8cdd0bce345a031c5a30d420ad468185ed19bd014e00a8c8b191a321c5a18e49086a3622020c0e101b22842015ccad01c229da012c025191a17b465340258bd6) (q (ReplayFast.packedGroup 6 0x5be42f887b030621ba026c189009905a624487e082cf144448240d981b206045ba40d980c202ac0b78168802f026405e80d9002d03fe21686948107020c0b381d90c2e12740a280ff04ce25b471541d9864e185a0b3c6150107006424e814501060f6c34a84b11da9020e00c849d028a09dc04181a305da059a01dc03b0e1d073e24d801881231bac0568090839307240c98a8d149208947ba8ac4839308ac108821d15662a2c7ba8aba822f07243aa40eb800a160454040c380ee098205ec27104d1027e59185e116410206059879c80fb338c62a822114fd01de04084c680b33d7c8154041808228d202bc1cf14aa24ea026c3e91ecd010e269852d1a79005e00b804308ae116458c4043866e2b8a00bcb1b16461154573400f809a010c06f80d901c207cc00789e9152601e41f58a95151d003e06680190086038406c80df009a003c00b81f300ae069442983290836028c57981fd01922804507825d0f55015e00c841b00f20a0c066804d01460fac02c404d8032005c0f989390086037c070800b019a031c6bd8ded1b363efc6f983911aca3c6459a81e7009a01e41da83ad033e0d240af84df07d60f9427c84c71e8a11ac2c18062809b07cc0d28077033a27b470e820713dd005e066800b009a015c00b80c701860e4403e8262802f033400581f30032013402b8df3002e010c06f80e100ee01e41da80670052031c6f68d9b07223c8409283ad0692134c1ee84f52026131c2ea87e1087e0ad40c24077801603344fa80c71f7e0e446b28b3503ce087c4f640578086037c06c80e1003207cc0668057013e214c4f48537141600bc20d80a31f3e0164194812500ee178c509409f80ae006402180df01b207cc066828300f2019c1da841b07ba13d402c80a3017a07d44e887e080b300641da8613008603640f980cd164e2b4c03b8e6480af0fac00c8043009a037c06c80e103e603344f48537005e0f6c20d8a0701463e7c119898b1cb63a9c5098a0f0bce177c2298a05142220ac19481871eed013602180df01b2038400c80cd009a003e007800d14ae27a420d80a0809b010c06f80e1003207cc00580cd009a015c02a805903460ca404f81d913de03ac65d820713d903ae4fa825f0bd227ea04fc057000e2c94050836f018e26d404f8d6d03da355a04bc0970bce177c58a4097965617b458b409584fa0192021c097003207cc0758065022e061c021809504e63d2c13e40958032061c00580cd065201e42c181d10129045e07582848087025c05e801909a60dbc07581f3019a00f426f8a3d084a04e412583ad069a0d3c1a884c70086045a125c01901d600f447d8425147a134c0f9818b07aa111a075c0971c9600640f980cd017a1754325898b030e0b5403b8d8b01d61acc19483a903a23032075c0bd06de002c0668d65075a074403c8095818e28d203bc5d5030e137c269842500ee25ac20d846c80ef17542128ea109a6061c26f84c7012a0d2c1a683a901d6045c12d840100ed045e1b7846d1cd2093c03d80a1049502562ea84df030e192c1b78d65075a2c7469e81bd0316044476d83d10129025e00c81f30722359478c8117075a0d141a38349012e134c01e84df084a131c135864b13162c74359426b884a137c47d804308ea1b8c1358e9084fb357c5f185e717f509ce0328b650bce17945fa42439a7a31843b4422f9bda049204bc01907223c646b28583022e359c0f9809703a22f8c10d8bba822f00641c88d6503e601e4117836f0462077401e84df0986045c121819d112a2832121c36f04620e44261818b0d0611d42a68e890b76000c1324117845e0dbc11880190722359401e84c300f207cc06682730316090c08b4273846206746b98e91007200cc126422f80320e4478c8d6503e609cc117827d0b3e38d401e842511f60f546b9427d9a7a00f2117c27300f200641c88f191aca160c11781f30016033451d8a3501ba24e46f98aac84e701e400c83911e323594066818b0486045c2c18a3b146a03747c48aac822f062c03c801907223c646b281f30222045c01e84df147a192c2dd8b1d122203c451a424380320e440f985a3045e00f426f88e107aa3b6a117c0191e3235940e841f3894a0062019c0331cf1027e11b8231013d07660ec8a3301ba2a9a0ecc0e101be27ca078c4d3084a3b6c11784c6817b0a2c148880e8017002c14587aa8017002c00c403b852a0a4440b400b83320e64799801b1d86138400581d91ace24d46b380791aca106c078400b87323c646b2801b00162c1c05e84e103823ccc0e18ec3019a129420d8a5701e2028c01d824307a6167c0f9403b9aca3a3c1f1803b03160eb41a2826391a6396c31c42439e323ad42c181f38baa2902078c23106de077476e803111a603c475a8cd483b3106c252801b019a028c0058b07017a138406f80e114ae066462c858100da27da0ccc2950f9d064e0f98a43032630941218263184e07640f981991485098e0f98193184a155c2f785e3183e30b413181f31486308c0ccc1990ea907ce0c98c2507d6309c0f98193184a01e400c841f0eaa09f459f806704e509f603c8755032630940bb8bae84e72dc40b68bae84db12243aa42639c863042121c181175d07661ed8c22833307640cc8c2100c2064c61280190486309c60885e9083636844858c2a848706641f18c2083e7) (ReplayFast.packedGroup 6 0x2e2042c341010908de6088bd3131e293210dc6c51f9104de5bd845518ed01ae1f2804d00f20a0c037806901620f2c0e7822104ee0064146819f02ce295c25f84c1046e04dc08f86e500d504de0e78079033e0f94026806f026e073c05883cb072221f40388d39188a0a32106cc130e1d082611d85810146026a09bc395026e158409240b180de0f9403c81cf08a205841ee83eb01620624104821b19da33cc5f78b51086a008c00a86af0d12193c1df851b041a310c7398299854e156a10dc16108a2073c03c83e5031208242f7821b042e31ca10dc1cf03120584228807907ca08242f78da1081108266618cc7199204545a540b1839e0fac1ee8079033e082473f80b1198e0a64664420d841a33b428c8cf8841b14542898cee816302c41508cf28413073c1f583dd00f21bb41f2820903760f7403c820d043506ee0e783dd0032295c14684c104ee11dc03c819f02e20fac141804d037625b411b8e27053a14c4301858112f2185a14ec2c10c01086e1ee807907d6332410d8ca08413073c1ee801914ae0a3421584c108ee0f941f58283009a01e414e829f19e633241048c75037625b417a82371c8e0a862f68cf8853f0f7403c829f041b088c1068c66853f073c1ee801914ae0a3421584c108ee0f94141804d00f206ec4b682f5046e391c0588299198d02c62f780b0853b073c1ee83eb00f21bb2026c221039e1094026828a853317a466540b18bd633d2040c2510101027e05886fa812f025c04f8b0e80bf017c0d68d5c852f10941454057884a088402b8295912a305a148c1f90b5207ea123c46f00c506e613e8af904d503fe0dc8246803303fc00c41eb83d6006213bc277003103b60768018851f404c00c428d8d2a0062145cd730031090e1218018831f063c00c40438086006212fc25f00310a263b48018836b06d400c41bd837a00620d9c1b300310a1e5bb8018830f061c00c410982120062140ced50031041608280188037006c00c427f98b2006213eca3d003109ee47d801884e3280c00c41c383860062135c8e1003109a669e801884cf25fc00c408f811e0062131d00f0031098678c801884bb222400c425b90ea006212ac8810031093e36d801884973a8400c42499d860062115ce0b0031088626f8018842b13cc00c41fd892600620ecc4a10031075624f8018832f126400c417b89a600620bbc4e1003105ce309801882e3106c00c416f89fa00620b3c4f90031048e27b8018823b13d400c408b89ae006202fc4d50031016671f8d8d04f5015e00c84d31d6d01263e680188023006425d84b300b213f4008804907d60f6c02b81a3011605143f08a4500bd022e25d84c1131611c43f0805f8a2e017c1108215124e24ac17b891a80bf26144c184531321015e25d84c107b60fac2f981d9131611c43f085c50a2e017c10e8936809300642f984bb096613f430b841f0836012402b806107da022c0ec870f001e240c06a80db116e00cc450408b94e640a427f40578032012420d805701160f9409189bd024626242fa84bb06a217cc1ab84c10bda179c4e989d70d820472091c3510be60d5c81489a70f12047608e82f9028a062409e81d4823b17cc732864b1b2e046458e408b94e621ec091887e80af01e417f4049803212ec25984fd07ba015c0d18db9134e26f4024898880af17cc0ec86e300ad00fe7b78dfc802301640088019097612cc81284fc8023006425d84c10966016427e808b07ca004420d8755083e00842f983571eda04741668d97037200fc4b7806c823b0afc2228e108117006400884c1097612cc02c84fd08361d5420f802106b617cc045825d023a059c43d816f02da0afc42d888b02e221fc1f1857b1cb6387430b84451e3e2ff4435824d10cd05c62f4887a82cf01643aa811d03fa06040b5817f11d626140b382251379059e0108e1d148d0476484885f1072059c0b888dd044a082c4868e1d11fd004600c835d098212ec259805908361d5420f802106b617cc0cb80110116097408e812108da09540b9885f1132037448141738be6092c03681811381022e045817302ee21ea045c90902f6217a008c019032e016420d8755083e00841ad83dd0022022c12680190836107c4b0408b8be61604036803f9382243c0bb88d4802300643aa84bb096600841ad835d06a217cc260811d02423dc4014846d002203d407f825504921f84115803f011622aa0cbc01909760d7426084b300b213f420f841b00420d6c2f9861704b60f741f2824f04c204740908f7108da111407a80ff04aa07543f08005032e2702130c5f30a56365c37588d684b71d5425984c104b614ac12e844906a9097646688c10302215a12dc75500420d6c1ae84bb096617cc260811d024211b412a871f1382220c0c0890e849f040c6cb8354849717cc03685811105045e11e80ea80b3016400c84fb094a0fa424f87550242224c46d8173122d016600c84fb094a12641f4849f07ce107c3aa8117075e175402c830b111d01663f085c500ca05cc0b588d900b223da08bc75509760d4448b8893022e05fc0b981c115ca264c46d902b057e255417789e6845704b40e388dc844f0f6c716420f97be2d8c22a8bdc83fb20e40c0892a81e3006426f849301e107d61c782fb1cc5060e0fa8193030628620fac981044e083a0f3cb411ca1060e104822114a1)))) (q (q (ReplayFast.packedGroup 6 0x223402b4045800e0d3c1a883a9072606940d180f502be059c08e8171200d010601d801702e604dc28085030a42148c049801102ce04740b8844500820ea47f28046808311146b280410172131c3b2825d00890106067810104061a0c1504017876a024c19483e3002e147c2918263008e0ecc020834511a607fa023c08f07220e4c0ff80c700ad005e1da817107c6024c19485591cea01041c88393002e031c0238e8f04aa04dc131804480830ed472d817107c6001c049832904c20ecc09b834506de098c13c80a31d1e02bc00781750522292201dc543000e075c2ac402b9d5a21da00cc02b00f9001e00c8187039e001c0bd801d084a0f6c1f1803f0092165c1354007812600641f5803b06520c9c0208007111a2afc0b8818710fa015c0ba80a9049a37e437582910392003c4f840418a8e3874101868303d5001e00c803b06520c9c1f58187039e21f400380411d1e3efc02b8e1d023d015e55f80448083001c004801900760ca455f83eb030e073c43e81dd02fa030472d80410dd6066c6418cbd04222a0a020c01906522afc1f5818703a20102022c31d012205d201dc01907d605c40c381cf034a04dc0f380570a8600ec01781331cd201b201dc01900ae151c1f5803b008a060a01dc019039e0fac0d281a30272359c01d812480af00642ac8523039e0fac0d18145019e060a015c09d0335006601581870032020c0a2806a803300ac03c81cf003208bc13a4019805601e40c380cd01620f2c0e78057033e006401480a50249015e0c3802b019a01e41da8e6507ca059c35a81cf00e2004443e822108a205840a18139031211ac263827514ae366c007807b00a6015c14640cd81620f2c0e7822102f600742128a99051e062441a405795a60344567402b80c6061c02b832900560c9c00780d9019a29a42c18b1107aa09ea066c1cf030e015c194802b064e003c06c80ed02e2052c066801101b60f5407b8583008200cc56440f7844205ec212824b03660eac1d480c281db2f5c2c18b11084a0f5402440d98b4605c40a58057064e0ca4015818701b20eac1d481d10022073c1108269022211040c58eb315d9036612581d08057018c0e780930056015c19380d903d6061c1f6832903723b1c43e812d0081036602b81cf07da0c9c194802b0372061c0e8402b80ae0c9c0e783ed0652061c228818b08de0a5c031800f0b06058406c81d117ae2d2401581151939036665a8cb70bbe329a031c0930e1d015e0b88063039e036400e81a504be0fb473e8fe500ae31ea031c1cf01b2068c2378469028a0694110806305860a5206cc0d9039e068c0d281870b0603d40928037048e0fb206cc17101b1015e0e781a50346050c55a836d028a0044076817100ad03b60d6822107da11a4237816700c603dc03b40d9839e068c0a18145034a015c1f6846f00c6061c08c859f04061c5a02bc1cf034605140d28443006e018c06c811900ad036601b864b07910296790803b9d5a0ca40498da7018e34b4064803b001e32ac6488bd5161203542f78a6707d632ca01dc093014a170c01d40a58652024c6d380c7076a05cc69680c9003a0294732809f16262ca42f68b1e814b35941a58329076a05cc064836d003a342c67485ef0bda345468f8f411e9100ee19480ed0336036401d887d018e029405681870652007404b851f0b7210ac1ed8048807700ec076c22d06520ed40b3822101da0db46b2834b1e820d446d380c702e61ad400e8227098e10ac2dc820d012d03b607680c90652336c2f38cfe81db0324194855701b217942f18cd281b3066c01d887d018e02940568daa80771714415401d854e10c40ec811902e20a8401d836d06522654362813d021e01a414183dd07ca297c1f58113052e1f8406c823b1ace40141198ed70baa38a412e83931bf20d7c15985c501da1afc10b8b4f15aa331400e81e081db2d5c56f8cf118a2007600e81c281b30ca41b689631b4e38a201dc0930232076401d86c501da185c2db8a5e80770a7c3f0828b0b8a03642ea817100f2069c051803b159629ac06d870e834f04640b881d905420a7c14582a301b217542d881a704b6185c7ab85b70ade112c1e283d507c6006c0648f0b0aa9069e0af82431f3e16dc15e81a6854704ec0e642a183ee01e40cf429f82f60a042ec8616851b2f3c2f78bd085171f843f780d98232076429783250c2e03b436240ab81b202ac1ee828f02d102ae51080aa822f05cc08b422f801e36d2057c23d015d086e38880870fb100461a4801083c330cc61c84531861070e28d8d0903c104b67df822e825704b409541c182b2070c0ad41b582ee265a0d8c1bf03820e6473741a18f72041c3ef411382f6044c21441379eee31b4194821a815f066c3758d1e802f3b741b783b3069a068460e858b0a3a0e3c1da832d03fe024c12683e7131639441f183db0a122d040da827f011e12dc2df828b0362062c00b819b047a1c2c6858c5b026e081c65f4017801e005c05741a186de0ecc1c783b51dba024c12683290eaa0f9c72d898b07d60f6c0da81590342066c00b882a849b0a34126836f01260e4400182311eb60a7c3678f7c853f08c41c88f210d9e22ba126c36f051a024c1188fbf049a038c446428d8126031a13bc0931bd104be0f9819e82571d443e0812f02561e1a096c12f025a1dfa05cc34f1aca) (q (ReplayFast.packedGroup 6 0x7e065801e809700441b6817b098e0ffc12283a90562030a024c11b078a0a5a023c011084a08841b6817b06460e3c14d80471db2046c1224047835a01da022c427087a17442a183ec8083024c38481d30f9100fe01f8029000a04aa01fc0930e1e00140ac85d500522e140b8803f144e0fa40b48b9e807f024c06b80dd15ce1fcc54e4037812605ec212804e804b024c012403182ee06c2014c0050ea9003e0078b31006228a401b8ba5007e2e841f28b910bde2e3c03c87551c921a1c6f183dd172e14d424485e3079a2eac0258e5516f9003e0188a29001e00a401b8ba5012601445be8213170d00c601f806103ee00dc5d28061006200fc1f68ba1088617a45d4403f83e61d545b783e9145205fc5c7816303aa00dc5d28121057608945bc403787d62e1c514821d04222de473b8b7c8063024c51483d9006e2e845d5854f008212bc0bd8b6f03ee00c401f800503462a7c06d804508a238fc0df8481024d011638583d1043238945be404187b20104110816e808300dc5d5854f07b22e842f48e1f175100fe049817107b200dc5d08bab0bd22ea42f780a11f3e2e3c6c882bf04963a0201bc3db174a0f642f18ba080630f743aa8181145100ae0c68754804f0014136402584ae1c3a011c08f03a205d2001c00304620dbc16f88c6803301b4540401581b62b12000c00103e60fac03c8c0f03e60fac00380791b4236d2000c1f3001e0f941f58001051a0f740378161004a00642f78c99168a10d400a80230d5d00962f78ca08033024c22881f307d60004146800508a6006465b85d504920732011c0230d12193c1df850f0a36309c14c81ec803317bc000c07903e60fac00783e502e20f74037809302c2322c6438c8d1686014c64484351c92145422885e91b6a1a2c3468c93192e1b243288d251922104458280271582000415384ad1ce6323c04d856c801f0624003c171001e006403c819f07d61acc221801900f2067c3598e7f04e6165c1418069000e25ec4b6855104060bc417a8025009a0a740dd80ba804b006403c819f0d6639fc3f083dd041e0434111872c801f0014007801b8126073200cc191000d003e049817703e6375c124855d11760fac03c82a1000a07cc38786cd04ae39fc0128ead1979001e0078007002f05dc2ae40078126001400383dd039a07cc3f08bff17e611545b7400f8126003c0f9800500ea005c1f588f0802f00140e6400f82ee08ac124800500ea001c3f0812307ba17540028099017e02f41ce80b6800f073c0588281079633da002c1f3000a01c43878171002e001c002807100f21f847cf80a301de0dbc12e8e630baa003c71480bd07be36d200bc00500de005c0028079003200741f5801b0056021c3eb402b86de02141d6401b803200740028079076a05cc5678e731d2e094403681ca803300140038079003200ac01885d5001e006a018c00500f20ed40b98d2d0b062b3c7178e7503e900ae003800500e201e41da87e102e600ac1b78e691cc6079c07f402b843607e404681950876040c094812e8033001400380790fc2075c00c800f003600ac07380b480570dbc33b8aee80372b2c56185e7158100660028079076a05cc7318d2d06de160c673858107d614c200bc3e5000b005c00c8007000a00c401f80390126006c0078c108037175411e82368033001400385d5007e006413f8031002e004401581a904ce09741c9813b026a35e44638ed3003609bc2cf803706be06941d58228805700ac01fc329014900ae00380171b1a1f8400281710baa00c401c802b02ce00fc02080bd030a087c5b9404180b603ca01fc01904fe00140188007034a067452c805b1b66057c280859f01fa25f2015c017003209fc0848583045100660028017000e175400c83290056047401f819d045201046d98f0b0b3e0e441304041802e00ac08e80190652053a015c3d50061006608e83b4800b0c9c1da811d00620c9c0d28d2d006e068c07a8125087a05ec0a080131cc60dbc0f783490d6a024c74e8249071e017c220846d0146366c0ef80c90056001400c4031802e0fb40038d8d00620c9c7158db903e900c600b83ed000e363402080930baa01141c880310462359411c81711bde045c02c800f0a0207a46084045800e175400b83ed1b1a024c064830b008a003c0cd8a8504223212022c5d501923ab465f4041800e024c1da832702e22f24020839101923ab41858d208083001c1da832717920ecc1b780a30e1e0c2c3eb800f010e2b2a01fc01704be08a201dc50b1f51005e0038017012612c425b816f04fe1f8401d8329064e2f2409b83db02e20f8c07c8041085e112c0c58cbb007e02f45b98117047a081c10e81dd03fe296a020c5051e8d00ee0b881a3000e005c0d2859901261f8401d836f1ace398c1d685d5072600fc23d809f012d00ee01d81a50306148c472403b802e12dc13f8093000e028c0d181a50b3239dc01d8041012a16040368872802f00ec00b838f04920c9c74e80930346050473183b50d6a07d41a4836f1cee05c40518167023a131c020802b1b36077c039402b818e032401580d280831604051879d01d602042f38208807f003c2e2802f80ca29ac06d80d515962c340178df8802f05c401d801702ce00ec00b80410ab2141c0228d650a1239d40b9811d0126004401f80b9098e1d941fb825d0012) (ReplayFast.packedGroup 6 0x5ec00b8393001e058425f842501010036008817b002e0e4c04281a9001e004c0b0800d1772020445e8eb111c5003e0048013002e0e3c007801906de07540ae816500220b8401081a904ba051c012402182e2004c004800f0032005c0ea815d02ca0b84008836f071e02dc1af8083012e122402087e08033003c0bd8017071e002400982610032075402c8165075600441778171016e01c4020802d0509006600480130032005a007c0170012004c007801980a60572007c019002e024c143800f0b063cec1c7808504ce004c17582ef0046160c004801302c200e40f48e8f0a020084015820080430f4c0284019801e005c04982871e760e3c0428267028e09740d4816106de0eb4175889b00320084012c35f1c0e029c05440198b06005c0098022801f34b400b4009800a1e2c00b800f02e6004c0b081a904ba099c02a80f5004a04842de81d502e20024008803f00d606f402781c10fc2381c01a85c5003100d66dc8044804b005c133816101ea097402a8025002e099c12e805504e2003c0098161001a05c46ec8009006a01ac071801702e616040ed802d8b02004c036809a8033160400c40259a5a056a007c00f02c20324090400f8192003c0128017064605847af8dad04ce009a012c161002e0db464a800f01923d7c0ab8f21038a009a007c0c9002e0db40b08f5f001e009464a83af1b3900960b08f5f002e0db419187751b39003e0b88197001e004e002878b02e2005c143801302c2097407480c1005a02f41c98085011e099c033831b054e06a400f87d703aa00946cb83eb0fc202342448e07010e1fc41758acc802705c401b87b7002e0e4c042826702c207540098067011e07c4046403b802e0a1c2c18581008d00de00b825d01de0a1c0b080c1006e160401d8583008f204c06781d115c100ee00b825d01de0584133806701820e4c042808f006e07c45dc81970075010e00b828700d900ee00b82870b021e743ee848d016500de004801704ba1edc07180d2804b012402183d704f5006e01d8764802f005c012801b0fc21f3c02d80d510d1006e00b81d502c2004c3e78171002e024c2f981a902f6109403481d502c2016c79d804700363b947ab840518de00da023c093063e3cec02d8161065e024c79d85f30352005c0bd842500d20754055807307c6089c11f89ae808310940bd804104fa0b9c17080c280830ba417180c2804b185c0644017800a1e2c012879d002e1f3c3ee87e700b60c7c03a8fcb1c3100960b8802500b61f3a012c0170f9e01043ef848d004a065c30b8bfe80831f7430386e90c4602ea012c7e1002e01dc1cb81b5049e00942c18fc90cc60dcc04480411cc20bac636825101de02e2020c161014a0942012c1b5072e021400b8161004a0dcc14d804705d6022471b80a5018e0194128805b00822d0472887d10b4a23e2044c3730042078c0664065802e058405280c7057609445a08e5110a1011e14d8f5d01110096012801700b601043d884830fa1009600b81d10c2e303200bc7cf0fba024c02d8171002e1f8403b85c5008e042a00bc1a90be6022c79d87c30b8e01942c680250292005c00480ca812700143c540778fc20c2c2ea806500b6010471987ba80e71acc139815d1b72097a00dc093147d001603981af0eaa00143e7801b016a34d433d80ba80e701dc03987ce80ef01dc04c8d350cf60c7c04f407380ee06bc120807313961f0c1ca8ebd0b0a0e3404e879d19a20312049c1911465018e2cd814c806f3b9c0314013802600da017c063012600ba018c093006100ce049803281ab0664031400b8016018a069c093031d030e00980c281a3024c12c4087810e018a067c09303f5033600981e48197004c0a840c980260422063c093089d031604981b68183024c6ed40bf812608d205ec093130d02ee4f08062817323d403140b78296018a05ac93300c502c60498154815f024c7cf40ad81263eaa054c0130e61029e0498e6e814b024c5fe40a3802609fa050c09302f1019e0498066813f2724031409d814e018a04dc87300c502667098062812f14cc031409581a6018a048c0931bfd023e0498fba811b024c7de408580262b92041c09312e1020600988f280ff024c009892080fb024c00988c280f7004c6aa4079812637e203bc1c700c501d6149806280e702b403140718126028a037c0db00c501ae04980c480d3004c263406181c2018a02fc0df00c5017606a806280b7074c0314059802605ba000c0630016000202bc06314c2036c561401580c60054531405383220ed2006c1fd001901460c883ec809f05ec31e404d800e2fa2025c1f3186901260fe8296808f04a40da403f802605ec01d843f1d35007e15380050242160c01f81a1008e074400f40478fbe00fe3ee85ab020e0a9c2c180050242007e2468b5303222d6a009c0930e1e007c0bb8013000a370a00fc221003e1f82013c30b007d007e10a811d17fe009c009c1770f16024c3878013044226743f04013812605dc0e6400f81ca003c0b6816b14f100360bd801d0442109400880470092012c00f84c702e2004c006815100b9004e07a8d9d002601fc12e401f8096011c024801d03523b146ce805b012609ec32581711bee007c71783ec803f0f8c00f404b8126011c02482210496109414b8269009606b40d586910026017402d8e350a86))) (q (q (ReplayFast.packedGroup 4 0x560008003027e024a004c00100063cd40494005801600242f48ac900de29a2000c0050026005c18580150c2e17543f0800f0016000c0b8801301260004657802f14d61204150805d00de04d43ee8b0d15960074019807900e2041403180a6802f004c01e4015802617543f085c500163302009c0030492024a005c0030016024a007c1f3000500360d480928007000c3aa4009802a018402f89f4800b00a4001c017000a099c007816107260214001819702b603ec07e88bd03aa0a1c0d480110322048c0b8801f015e01f40618edd06da00ea002c003001e005c0cb80268007005c004800f02c2000c009816502e202c405b8011000a003404a809102a60992006c16104ed001600280170012003c0b08003002605940b880b1014600b4068400382e2005c051800d003e000c1b6836f00e200ea001c011002e028c004801302ca0064001801b005a010c544401b802e09740d4800f02c2094c05f83530141000e00b801907260ecc0b3801104ba06a40518013001205940ae800f02c2160474a8b411cae31bc03d800301420d4c09882af0549000e00189b48033004400b839304ba06a4051800f00e201fc0578265017e3a545a08e5717620a92006c01704ba06a40518013001205940ae817b00b200441d5800d00320a2400d80688033) (ReplayFast.packedGroup 2 0x28ba001c00b0006064a006c0130002003c00b8204800700340018007002a012a008c00d0006003c00a804c801b007400c801b001a0492004c01b001205c403c400d8032002400880150002003400d80f0803b0054001800f0541006e00a80310125001e00a80070005006600480ad002f000400185db0125)) (q (ReplayFast.packedGroup 1 0x5c001800c800b004400380090009002e00780090016001c02b40138026262a000c00f002a11dc000400d801600345e040038416000a00bc00b000e) (ReplayFast.packedGroup 0 0x180050001000e1ed8002800b004c001c007000a000a003c00b0007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22303 : (runProg 6 (evenMask 217) (s22303,get4 s22303 0) p22303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h56 h60 h63 h64 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u39 := (R (R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103) u120 120)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s22303 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5261,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6735,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u104 Z1953 104),(R Z7476 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3197⟩,⟨⟨(R u65 Z239 65),Z6010,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,Z6876,Z1200,Z1200⟩,⟨(R u60 Z2245 60),Z7625,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3618⟩,⟨⟨Z455,(R (R Z6302 u80 80) u88 88),Z455,Z455⟩,⟨Z1413,(R Z7083 u88 88),Z1413,Z1413⟩,⟨(R u113 Z2506 113),Z7820,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z4755 u14 14) u78 78)⟩,⟨⟨Z583,Z6496,Z583,Z583⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7336 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R Z2784 u120 120),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5526,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1003 20),Z6768,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z7502 u88 88),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,Z3317⟩,⟨⟨(R Z295 u78 78),(R Z6056 u88 88),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1292 93),(R Z6932 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2281,(R Z7654 u88 88),Z2281,Z2281⟩,Z3686⟩,⟨⟨(R Z508 u78 78),Z6358,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z7155,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u113 Z2551 113),(R Z7851 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4811⟩,⟨⟨Z615,Z6552,Z615,Z615⟩,⟨(R Z1629 u64 64),(R Z7382 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2942,(R (R Z5103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5694 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z6793,Z1111,Z1111⟩,⟨Z2180,Z7532,Z2180,Z2180⟩,Z3378⟩,⟨⟨Z347,(R Z6176 u80 80),Z347,Z347⟩,⟨Z1352,(R Z6971 u88 88),Z1352,Z1352⟩,⟨(R u109 Z2323 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3763⟩,⟨⟨Z546,Z6410,Z546,Z546⟩,⟨(R u93 Z1484 93),Z7224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2602 113),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R Z773 u80 80),Z6636,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1737 u33 33),(R (R Z7411 u80 80) u88 88),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R Z2998 u124 124),(R (R Z5132 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z5974,Z141,Z141⟩,⟨Z1167,(R Z6822 u88 88),Z1167,Z1167⟩,⟨Z2222,(R Z7572 u88 88),Z2222,Z2222⟩,Z3472⟩,⟨⟨Z370,Z6240,Z370,Z370⟩,⟨Z1389,Z7028,Z1389,Z1389⟩,⟨(R u109 Z2412 109),(R Z7722 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3874⟩,⟨⟨Z565,(R Z6458 u88 88),Z565,Z565⟩,⟨(R u29 Z1501 29),(R (R Z7295 u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2714 113),(R (R Z4975 u56 56) u120 120)⟩,⟨⟨(R Z908 u17 17),Z6692,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7438 u80 80),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u60 Z3056 60),(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5308 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),Z6741,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u104 Z1963 104),(R (R Z7485 u64 64) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3209⟩,⟨⟨(R Z268 u14 14),Z6018,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u20 Z1206 20),(R Z6886 u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u60 Z2252 60),(R Z7634 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3633⟩,⟨⟨(R Z482 u14 14),(R Z6324 u80 80),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u20 Z1418 20),(R Z7114 u88 88),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2512 113),Z7825,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z593,Z6512,Z593,Z593⟩,⟨(R u29 Z1567 29),Z7344,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5568 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1007 20),(R Z6778 u64 64),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z2116 109),(R Z7507 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3331⟩,⟨⟨Z300,Z6082,Z300,Z300⟩,⟨Z1327,(R Z6940 u80 80),Z1327,Z1327⟩,⟨(R u45 Z2298 45),(R Z7668 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3716⟩,⟨⟨Z512,Z6374,Z512,Z512⟩,⟨Z1451,Z7167,Z1451,Z1451⟩,(R u113 Z2555 113),Z4819⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6576,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1639,(R Z7396 u64 64),Z1639,Z1639⟩,(R u60 Z2962 60),(R (R Z5109 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5736,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,Z6800,Z1139,Z1139⟩,⟨Z2185,Z7549,Z2185,Z2185⟩,Z3397⟩,⟨⟨(R Z351 u103 103),Z6192,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1356,(R Z6979 u88 88),Z1356,Z1356⟩,⟨(R u45 Z2330 45),Z7699,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3813⟩,⟨⟨Z551,Z6424,Z551,Z551⟩,⟨(R u93 Z1488 93),(R Z7235 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2612 113),(R (R Z4909 u14 14) u78 78)⟩,⟨⟨Z783,(R Z6652 u64 64),Z783,Z783⟩,⟨(R Z1763 u97 97),(R Z7419 u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u60 Z3009 60),(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5982 u88 88),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1172,(R Z6826 u88 88),Z1172,Z1172⟩,⟨Z2230,Z7581,Z2230,Z2230⟩,Z3531⟩,⟨⟨Z380,Z6258,Z380,Z380⟩,⟨Z1393,(R Z7069 u80 80),Z1393,Z1393⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z7728,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3879⟩,⟨⟨Z569,(R Z6470 u88 88),Z569,Z569⟩,⟨(R u29 Z1507 29),(R Z7301 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2734,Z5000⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6713,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z7451 u80 80),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u60 Z3066 60),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5437,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z995 20),Z6745,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u39 Z1996 39),(R Z7489 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z276,(R Z6026 u64 64),Z276,Z276⟩,⟨(R u20 Z1213 20),Z6892,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2264 u36 36),(R Z7639 u88 88),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3641⟩,⟨⟨Z489,(R Z6338 u80 80),Z489,Z489⟩,⟨(R u20 Z1424 20),Z7122,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u49 Z2523 49),(R Z7832 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z601,Z6528,Z601,Z601⟩,⟨(R u93 Z1581 93),(R Z7361 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5606,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z6782 u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,Z7513,Z2136,Z2136⟩,Z3339⟩,⟨⟨(R u39 Z320 39),(R Z6110 u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1337,(R (R Z6945 u64 64) u80 80),Z1337,Z1337⟩,⟨(R u109 Z2314 109),(R Z7673 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3729⟩,⟨⟨Z531,Z6386,Z531,Z531⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z7187 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,Z2574,Z4838⟩,⟨⟨Z729,Z6584,Z729,Z729⟩,⟨(R Z1655 u80 80),(R Z7400 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2982,(R (R Z5116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5956,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R Z6806 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2189,Z7555,Z2189,Z2189⟩,Z3417⟩,⟨⟨Z355,Z6212,Z355,Z355⟩,⟨Z1360,Z6987,Z1360,Z1360⟩,⟨(R u45 Z2337 45),Z7713,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3854⟩,⟨⟨Z557,Z6434,Z557,Z557⟩,⟨(R u93 Z1492 93),Z7259,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2616 113),(R (R Z4915 u14 14) u78 78)⟩,⟨⟨Z787,Z6660,Z787,Z787⟩,⟨(R u100 Z1800 100),(R (R Z7428 u80 80) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z3046 u124 124) u127 127),(R (R Z5146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5990,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1187,Z6833,Z1187,Z1187⟩,⟨Z2236,Z7591,Z2236,Z2236⟩,Z3572⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6274,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1401,(R Z7075 u80 80),Z1401,Z1401⟩,⟨(R (R (R Z2460 u40 40) u47 47) u64 64),Z7757,(R (R (R Z2460 u40 40) u47 47) u64 64),(R (R (R Z2460 u40 40) u47 47) u64 64)⟩,Z3883⟩,⟨⟨Z574,(R Z6478 u88 88),Z574,Z574⟩,⟨(R u93 Z1530 93),(R Z7308 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2770,Z5036⟩,⟨⟨Z936,(R Z6719 u88 88),Z936,Z936⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7459 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R u60 Z3075 60) u64 64),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5475,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z999 20),Z6753,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),Z7498,(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z286,(R Z6044 u80 80),Z286,Z286⟩,⟨(R u29 Z1255 29),Z6897,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2273 100),(R Z7646 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3671⟩,⟨⟨Z501,Z6350,Z501,Z501⟩,⟨(R u60 (R u20 Z1428 20) 60),Z7138,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u49 Z2530 49),(R Z7841 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4801⟩,⟨⟨Z611,Z6544,Z611,Z611⟩,⟨(R u93 Z1593 93),Z7377,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2927 113),(R (R Z5096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5648 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R Z6789 u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,Z7520,Z2156,Z2156⟩,Z3372⟩,⟨⟨Z332,Z6146,Z332,Z332⟩,⟨Z1346,Z6952,Z1346,Z1346⟩,⟨(R u109 Z2319 109),(R (R Z7677 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3759⟩,⟨⟨Z542,(R Z6402 u88 88),Z542,Z542⟩,⟨(R u29 Z1474 29),(R Z7197 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2587 49),Z4857⟩,⟨⟨Z767,(R Z6600 u64 64),Z767,Z767⟩,⟨Z1712,(R Z7406 u80 80),Z1712,Z1712⟩,(R Z2993 u124 124),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5966,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z6815,Z1148,Z1148⟩,⟨Z2209,(R Z7560 u64 64),Z2209,Z2209⟩,Z3463⟩,⟨⟨Z361,Z6228,Z361,Z361⟩,⟨Z1383,Z7017,Z1383,Z1383⟩,⟨(R u109 Z2360 109),Z7718,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3864⟩,⟨⟨Z561,(R Z6448 u64 64),Z561,Z561⟩,⟨(R u93 Z1496 93),(R Z7282 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4926⟩,⟨⟨Z797,(R Z6672 u64 64),Z797,Z797⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z7432 u80 80) u88 88),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R (R Z3050 u124 124) u127 127),(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6002,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R Z6868 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2240,Z7615,Z2240,Z2240⟩,Z3613⟩,⟨⟨(R u65 Z441 65),(R Z6294 u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z7079 u80 80),Z1407,Z1407⟩,⟨(R u104 Z2475 104),Z7784,(R u104 Z2475 104),(R u104 Z2475 104)⟩,(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z579,(R Z6488 u88 88),Z579,Z579⟩,⟨Z1553,(R Z7319 u64 64),Z1553,Z1553⟩,Z2780,(R (R Z5058 u14 14) u78 78)⟩,⟨⟨Z980,Z6727,Z980,Z980⟩,⟨Z1924,(R Z7470 u80 80),Z1924,Z1924⟩,Z3158,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5264 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z6736 u88 88),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u104 Z1954 104),(R Z7477 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3199⟩,⟨⟨Z244,Z6012,Z244,Z244⟩,⟨(R u20 Z1202 20),Z6878,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2246,Z7627,Z2246,Z2246⟩,Z3619⟩,⟨⟨Z459,(R (R Z6304 u80 80) u88 88),Z459,Z459⟩,⟨Z1414,(R Z7095 u88 88),Z1414,Z1414⟩,⟨(R u113 Z2507 113),Z7821,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z584,Z6500,Z584,Z584⟩,⟨(R u29 Z1564 29),(R Z7339 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2786 u120 120),(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5536,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1004 20),Z6772,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z2084 45),(R Z7503 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3318⟩,⟨⟨(R Z297 u78 78),Z6058,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z6934 u80 80) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u100 Z2283 100),(R Z7656 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3688⟩,⟨⟨Z509,Z6362,Z509,Z509⟩,⟨Z1440,Z7156,Z1440,Z1440⟩,⟨(R u113 Z2552 113),(R Z7852 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4813⟩,⟨⟨(R Z616 u80 80),Z6554,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1630 u64 64),Z7386,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2946,(R (R Z5104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z6794 u88 88),Z1114,Z1114⟩,⟨Z2182,Z7533,Z2182,Z2182⟩,Z3382⟩,⟨⟨(R Z348 u103 103),Z6178,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1353,(R Z6975 u88 88),Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z7688,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3764⟩,⟨⟨Z547,Z6414,Z547,Z547⟩,⟨(R u93 Z1485 93),(R Z7227 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2603 113),(R (R Z4906 u14 14) u78 78)⟩,⟨⟨(R Z774 u80 80),Z6640,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1749 100),(R Z7412 u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2999,(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5976,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1169,(R Z6823 u88 88),Z1169,Z1169⟩,⟨Z2224,(R Z7575 u88 88),Z2224,Z2224⟩,Z3495⟩,⟨⟨(R Z375 u40 40),Z6242,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1390,Z7059,Z1390,Z1390⟩,⟨(R u109 Z2421 109),Z7723,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3875⟩,⟨⟨Z566,(R Z6460 u88 88),Z566,Z566⟩,⟨(R u29 Z1502 29),(R Z7296 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2719 113),Z4979⟩,⟨⟨Z926,(R Z6700 u64 64),Z926,Z926⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z7441 u80 80),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u60 Z3060 60),(R (R Z5181 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),Z6742,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u104 Z1966 104),(R Z7486 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z269 u14 14),Z6020,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u20 Z1207 20),Z6887,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u60 Z2254 60),(R Z7636 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3635⟩,⟨⟨Z483,(R Z6326 u80 80),Z483,Z483⟩,⟨(R u60 Z1420 60),(R Z7115 u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2515 113),Z7828,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z594,Z6514,Z594,Z594⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7346,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R Z2835 u120 120) u127 127),(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5573 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1008 20),(R Z6779 u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z2121 109),(R Z7509 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3333⟩,⟨⟨Z308,Z6084,Z308,Z308⟩,⟨Z1328,(R Z6941 u80 80),Z1328,Z1328⟩,⟨(R u45 Z2299 45),(R Z7669 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3719⟩,⟨⟨Z518,Z6376,Z518,Z518⟩,⟨(R Z1462 u124 124),Z7170,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2556 113),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6578,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,(R Z7397 u64 64),Z1645,Z1645⟩,Z2965,(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5841,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,Z6803,Z1140,Z1140⟩,⟨Z2186,Z7550,Z2186,Z2186⟩,Z3399⟩,⟨⟨(R Z352 u103 103),Z6200,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,(R Z6980 u88 88),Z1357,Z1357⟩,⟨(R u45 Z2331 45),Z7702,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3816⟩,⟨⟨Z554,Z6426,Z554,Z554⟩,⟨(R u93 Z1489 93),Z7239,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2613 113),(R (R Z4910 u14 14) u78 78)⟩,⟨⟨Z784,Z6654,Z784,Z784⟩,⟨Z1765,(R Z7421 u80 80),Z1765,Z1765⟩,(R u63 Z3018 63),(R (R Z5142 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R Z5984 u88 88),Z178,Z178⟩,⟨Z1173,(R Z6827 u88 88),Z1173,Z1173⟩,⟨Z2231,Z7582,Z2231,Z2231⟩,Z3536⟩,⟨⟨(R u104 Z383 104),Z6268,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1394,(R (R Z7070 u80 80) u88 88),Z1394,Z1394⟩,⟨(R (R Z2457 u40 40) u47 47),Z7730,(R (R Z2457 u40 40) u47 47),(R (R Z2457 u40 40) u47 47)⟩,Z3880⟩,⟨⟨Z570,(R Z6472 u88 88),Z570,Z570⟩,⟨(R u29 Z1509 29),(R Z7303 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2754,Z5003⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z6716 u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z7452 u64 64) u80 80),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u60 Z3067 60),Z5213⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5439 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z996 20),Z6746,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z7490,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,Z3306⟩,⟨⟨Z277,(R Z6028 u64 64),Z277,Z277⟩,⟨Z1215,Z6894,Z1215,Z1215⟩,⟨Z2269,(R Z7640 u88 88),Z2269,Z2269⟩,Z3642⟩,⟨⟨Z495,(R Z6342 u80 80),Z495,Z495⟩,⟨Z1425,Z7124,Z1425,Z1425⟩,⟨(R u49 Z2524 49),Z7835,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4769⟩,⟨⟨Z605,(R Z6532 u64 64),Z605,Z605⟩,⟨(R u93 Z1582 93),Z7364,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2893,(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z6786 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,Z7515,Z2150,Z2150⟩,Z3351⟩,⟨⟨Z321,Z6118,Z321,Z321⟩,⟨Z1342,Z6946,Z1342,Z1342⟩,⟨(R u109 Z2316 109),(R Z7674 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3733⟩,⟨⟨Z533,Z6390,Z533,Z533⟩,⟨(R u29 Z1468 29),(R (R Z7190 u80 80) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2575,(R (R Z4845 u56 56) u120 120)⟩,⟨⟨(R Z747 u47 47),Z6588,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7402 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2989,(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5958,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),Z6807,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2197,(R Z7556 u64 64),Z2197,Z2197⟩,Z3422⟩,⟨⟨Z356,Z6214,Z356,Z356⟩,⟨Z1370,Z6989,Z1370,Z1370⟩,⟨(R u109 Z2356 109),Z7714,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3860⟩,⟨⟨Z558,Z6440,Z558,Z558⟩,⟨(R u93 Z1493 93),Z7275,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2617 113),(R (R Z4916 u14 14) u78 78)⟩,⟨⟨Z794,Z6664,Z794,Z794⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7429 u80 80) u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z3047 u124 124) u127 127),(R (R Z5158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5992,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1190,(R Z6838 u64 64),Z1190,Z1190⟩,⟨Z2237,Z7598,Z2237,Z2237⟩,Z3575⟩,⟨⟨(R u1 Z408 1),Z6278,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R Z7076 u80 80),Z1402,Z1402⟩,⟨(R u104 Z2466 104),Z7776,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3884⟩,⟨⟨Z576,(R Z6482 u88 88),Z576,Z576⟩,⟨(R u93 Z1531 93),Z7311,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2777,(R (R Z5038 u56 56) u120 120)⟩,⟨⟨(R u20 Z941 20),Z6724,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u109 Z1905 109),(R (R Z7460 u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u109 (R u93 Z3141 93) 109),Z5229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5509,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1000 20),Z6757,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z7499,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z289,Z6046,Z289,Z289⟩,⟨(R u93 Z1281 93),(R Z6902 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2275,(R Z7648 u88 88),Z2275,Z2275⟩,Z3677⟩,⟨⟨Z505,Z6352,Z505,Z505⟩,⟨(R u60 Z1429 60),Z7143,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2532 49),(R Z7842 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4802⟩,⟨⟨(R Z612 u80 80),Z6546,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1606,Z7379,Z1606,Z1606⟩,(R u113 Z2928 113),(R (R Z5097 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5656,Z87,Z87⟩,⟨Z1095,(R Z6790 u80 80),Z1095,Z1095⟩,⟨Z2159,(R Z7521 u64 64),Z2159,Z2159⟩,Z3373⟩,⟨⟨Z334,Z6150,Z334,Z334⟩,⟨Z1347,Z6953,Z1347,Z1347⟩,⟨(R u109 Z2320 109),(R Z7680 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3760⟩,⟨⟨Z543,(R Z6404 u88 88),Z543,Z543⟩,⟨(R u29 Z1475 29),(R Z7200 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2588 49),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z768,Z6630,Z768,Z768⟩,⟨(R (R Z1734 u33 33) u36 36),(R Z7408 u80 80),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R Z2994 u124 124),(R (R Z5127 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5968,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,Z6816,Z1154,Z1154⟩,⟨(R Z2210 u47 47),Z7562,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3464⟩,⟨⟨Z364,(R Z6232 u64 64),Z364,Z364⟩,⟨Z1384,Z7019,Z1384,Z1384⟩,⟨(R u109 Z2361 109),Z7719,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3866⟩,⟨⟨Z562,(R Z6450 u88 88),Z562,Z562⟩,⟨(R u93 Z1497 93),(R Z7291 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2682 49),Z4928⟩,⟨⟨(R Z798 u14 14),Z6678,(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R Z3051 u127 127),(R (R Z5172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6004,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z6871,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2241,Z7616,Z2241,Z2241⟩,Z3614⟩,⟨⟨(R u65 Z446 65),(R Z6296 u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z7080 u80 80),Z1408,Z1408⟩,⟨(R u104 Z2478 104),Z7785,(R u104 Z2478 104),(R u104 Z2478 104)⟩,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z580,(R (R Z6490 u64 64) u88 88),Z580,Z580⟩,⟨(R u29 Z1554 29),Z7330,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2781 u120 120),(R (R Z5059 u14 14) u78 78)⟩,⟨⟨Z981,Z6728,Z981,Z981⟩,⟨Z1943,(R Z7471 u80 80),Z1943,Z1943⟩,(R (R Z3181 u61 61) u64 64),Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5281 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z988 u81 81),Z6737,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1960,(R (R Z7478 u64 64) u80 80),Z1960,Z1960⟩,Z3207⟩,⟨⟨Z247,Z6014,Z247,Z247⟩,⟨Z1203,Z6879,Z1203,Z1203⟩,⟨(R u60 Z2248 60),Z7628,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3620⟩,⟨⟨Z462,(R Z6308 u80 80),Z462,Z462⟩,⟨(R u20 Z1415 20),(R Z7107 u88 88),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u113 Z2508 113),(R Z7822 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z585,Z6508,Z585,Z585⟩,⟨(R u29 Z1565 29),(R Z7341 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2787,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5538 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1005 20),Z6775,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z2110 109),(R Z7505 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3319⟩,⟨⟨(R Z298 u78 78),Z6078,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1304 u81 81),(R Z6936 u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u100 Z2286 100),(R Z7658 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3707⟩,⟨⟨(R Z510 u78 78),Z6366,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1442,Z7160,Z1442,Z1442⟩,(R u113 Z2553 113),Z4815⟩,⟨⟨(R Z617 u80 80),Z6560,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1631 u64 64),(R Z7387 u64 64),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u60 Z2958 60),(R (R Z5106 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1117,Z6795,Z1117,Z1117⟩,⟨Z2183,Z7537,Z2183,Z2183⟩,Z3384⟩,⟨⟨(R Z349 u103 103),Z6182,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1354,(R Z6976 u88 88),Z1354,Z1354⟩,⟨(R u109 Z2326 109),Z7695,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3765⟩,⟨⟨Z548,Z6416,Z548,Z548⟩,⟨(R u93 Z1486 93),(R Z7232 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2604 113),(R (R Z4907 u14 14) u78 78)⟩,⟨⟨Z776,Z6644,Z776,Z776⟩,⟨(R u100 Z1753 100),(R Z7416 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 (R u60 Z3005 60) 63),(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5978,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1170,(R Z6824 u88 88),Z1170,Z1170⟩,⟨Z2225,(R (R Z7577 u64 64) u88 88),Z2225,Z2225⟩,Z3498⟩,⟨⟨(R Z378 u40 40),(R Z6246 u88 88),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1391,Z7061,Z1391,Z1391⟩,⟨Z2435,Z7724,Z2435,Z2435⟩,Z3876⟩,⟨⟨Z567,(R Z6466 u88 88),Z567,Z567⟩,⟨(R u29 Z1504 29),(R Z7298 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2726 113),Z4980⟩,⟨⟨Z927,(R Z6708 u64 64),Z927,Z927⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7442 u80 80),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u60 Z3061 60),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z993 20),Z6743,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1975,(R (R Z7487 u64 64) u80 80),Z1975,Z1975⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z270,Z6022,Z270,Z270⟩,⟨Z1209,(R Z6889 u88 88),Z1209,Z1209⟩,⟨(R u60 Z2258 60),(R Z7637 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3637⟩,⟨⟨(R Z485 u14 14),(R Z6328 u80 80),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z7116 u88 88),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7830,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z595,Z6518,Z595,Z595⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7351,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5587,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1009 20),(R Z6780 u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z2122 109),(R Z7510 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3335⟩,⟨⟨(R u39 Z309 39),Z6086,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1333,(R Z6943 u80 80),Z1333,Z1333⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7670 u88 88),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3722⟩,⟨⟨Z519,Z6378,Z519,Z519⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z7173 u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2557 113),Z4831⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6580,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7398 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2978,(R (R Z5113 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5848 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),Z6804,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2187,Z7552,Z2187,Z2187⟩,Z3412⟩,⟨⟨Z353,Z6208,Z353,Z353⟩,⟨Z1358,Z6985,Z1358,Z1358⟩,⟨(R u45 Z2332 45),Z7703,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3823⟩,⟨⟨Z555,Z6428,Z555,Z555⟩,⟨(R u93 Z1490 93),Z7241,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2614 113),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨Z785,Z6656,Z785,Z785⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7422 u64 64) u80 80),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z3041,(R (R Z5143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5986,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1174,(R (R Z6828 u64 64) u88 88),Z1174,Z1174⟩,⟨Z2232,Z7586,Z2232,Z2232⟩,Z3540⟩,⟨⟨(R u104 Z386 104),Z6270,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1395,(R Z7072 u80 80),Z1395,Z1395⟩,⟨(R (R Z2458 u47 47) u64 64),Z7735,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,Z3881⟩,⟨⟨Z572,(R Z6474 u88 88),Z572,Z572⟩,⟨(R u93 Z1527 93),(R Z7305 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2757 u56 56),Z5006⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6717,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u100 Z1868 100),(R Z7454 u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u60 Z3068 60),(R (R Z5218 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5443,Z35,Z35⟩,⟨(R u20 Z997 20),Z6748,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z7494,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z283,Z6030,Z283,Z283⟩,⟨(R u20 Z1218 20),Z6895,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u100 Z2270 100),(R Z7641 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3644⟩,⟨⟨Z499,(R (R Z6346 u64 64) u80 80),Z499,Z499⟩,⟨(R u60 Z1426 60),Z7125,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2525 49),Z7838,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4772⟩,⟨⟨Z606,Z6534,Z606,Z606⟩,⟨(R u93 Z1590 93),Z7367,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2895 49),(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5621 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z6787 u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,Z7516,Z2151,Z2151⟩,Z3352⟩,⟨⟨Z328,(R Z6122 u88 88),Z328,Z328⟩,⟨Z1343,(R Z6947 u88 88),Z1343,Z1343⟩,⟨(R u109 Z2317 109),(R Z7675 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3756⟩,⟨⟨Z539,Z6394,Z539,Z539⟩,⟨(R u29 Z1469 29),(R Z7191 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2578 49),Z4852⟩,⟨⟨(R Z748 u47 47),Z6592,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7404 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2990,(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5962,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,Z6811,Z1146,Z1146⟩,⟨Z2198,Z7557,Z2198,Z2198⟩,Z3434⟩,⟨⟨Z358,Z6216,Z358,Z358⟩,⟨Z1380,Z6990,Z1380,Z1380⟩,⟨(R u109 Z2357 109),Z7715,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3861⟩,⟨⟨Z559,Z6444,Z559,Z559⟩,⟨(R u93 Z1494 93),Z7280,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2626,(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z795,Z6666,Z795,Z795⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z7430 u80 80) u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R (R Z3048 u124 124) u127 127),(R (R Z5159 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5994,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z6865,Z1193,Z1193⟩,⟨Z2238,Z7599,Z2238,Z2238⟩,Z3579⟩,⟨⟨(R u65 Z434 65),Z6284,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z7077 u80 80),Z1404,Z1404⟩,⟨(R u104 Z2469 104),Z7779,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3885⟩,⟨⟨Z577,(R Z6484 u88 88),Z577,Z577⟩,⟨(R u93 Z1533 93),Z7313,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2778,(R (R Z5043 u56 56) u120 120)⟩,⟨⟨(R Z962 u17 17),Z6725,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u109 Z1906 109),(R Z7468 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5231 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5514,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1001 20),(R Z6763 u64 64),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z7500 u64 64),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z292,Z6050,Z292,Z292⟩,⟨(R u93 Z1286 93),Z6930,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2277 100),(R Z7649 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3680⟩,⟨⟨(R Z506 u78 78),(R Z6354 u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z7152,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u113 Z2549 113),Z7846,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4806⟩,⟨⟨(R Z613 u80 80),Z6548,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1623,Z7380,Z1623,Z1623⟩,(R u113 Z2934 113),(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z88,Z5657,Z88,Z88⟩,⟨Z1107,(R Z6791 u80 80),Z1107,Z1107⟩,⟨Z2171,Z7525,Z2171,Z2171⟩,Z3375⟩,⟨⟨Z340,Z6154,Z340,Z340⟩,⟨Z1348,(R Z6959 u88 88),Z1348,Z1348⟩,⟨(R u109 Z2321 109),(R Z7682 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3761⟩,⟨⟨Z544,Z6406,Z544,Z544⟩,⟨(R u29 Z1477 29),(R (R Z7201 u64 64) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2589 49),Z4887⟩,⟨⟨(R Z771 u80 80),Z6632,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z7409 u80 80),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R Z2995 u124 124),(R (R Z5129 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5970 u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R Z6817 u64 64),Z1155,Z1155⟩,⟨(R Z2212 u47 47),(R Z7567 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3465⟩,⟨⟨Z365,(R Z6236 u80 80),Z365,Z365⟩,⟨Z1385,Z7024,Z1385,Z1385⟩,⟨(R u109 Z2363 109),Z7720,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3868⟩,⟨⟨Z563,(R Z6452 u88 88),Z563,Z563⟩,⟨(R u93 Z1498 93),(R Z7292 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2708 113),Z4930⟩,⟨⟨Z883,Z6680,Z883,Z883⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7435 u80 80),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u60 Z3054 60),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z6873 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2242,Z7620,Z2242,Z2242⟩,Z3615⟩,⟨⟨(R u65 Z447 65),(R Z6298 u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R (R Z7081 u64 64) u80 80),Z1409,Z1409⟩,⟨(R Z2484 u80 80),Z7794,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨Z581,(R (R Z6492 u64 64) u88 88),Z581,Z581⟩,⟨(R u29 Z1555 29),(R Z7331 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2782 u120 120),(R (R Z5060 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6733 u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1948 u40 40),(R Z7472 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z3182 u61 61) u64 64),Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5296,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z990 20),Z6739,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1962 104),(R (R Z7482 u64 64) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3208⟩,⟨⟨Z263,Z6016,Z263,Z263⟩,⟨Z1204,Z6885,Z1204,Z1204⟩,⟨Z2249,(R Z7633 u88 88),Z2249,Z2249⟩,Z3632⟩,⟨⟨Z475,(R Z6322 u80 80),Z475,Z475⟩,⟨(R u60 Z1417 60),(R Z7111 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2511 113),Z7824,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z591,Z6510,Z591,Z591⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7342 u64 64) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1006 20),Z6777,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z2115 109),(R Z7506 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3320⟩,⟨⟨(R Z299 u78 78),Z6080,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1307,(R Z6939 u80 80),Z1307,Z1307⟩,⟨(R Z2291 u124 124),(R Z7667 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3710⟩,⟨⟨(R Z511 u78 78),Z6368,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1445,Z7161,Z1445,Z1445⟩,(R u113 Z2554 113),Z4817⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6568 u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1632 u64 64),Z7395,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u60 Z2959 60),(R (R Z5108 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5721 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1128,Z6799,Z1128,Z1128⟩,⟨Z2184,Z7547,Z2184,Z2184⟩,Z3395⟩,⟨⟨(R Z350 u103 103),(R Z6186 u88 88),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1355,(R Z6977 u88 88),Z1355,Z1355⟩,⟨(R u109 Z2328 109),Z7698,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3810⟩,⟨⟨Z550,Z6422,Z550,Z550⟩,⟨(R u93 Z1487 93),(R Z7234 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2605 113),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨Z782,Z6648,Z782,Z782⟩,⟨Z1756,(R Z7417 u80 80),Z1756,Z1756⟩,(R u63 (R u60 Z3006 60) 63),(R (R Z5139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5980,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1171,(R Z6825 u88 88),Z1171,Z1171⟩,⟨Z2229,Z7579,Z2229,Z2229⟩,Z3528⟩,⟨⟨(R Z379 u40 40),Z6252,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1392,Z7066,Z1392,Z1392⟩,⟨Z2448,Z7725,Z2448,Z2448⟩,Z3878⟩,⟨⟨Z568,(R Z6468 u88 88),Z568,Z568⟩,⟨(R u29 Z1505 29),(R Z7300 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2731,Z4991⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z6712 u64 64),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z7443 u64 64) u80 80),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R u60 Z3062 60),(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5427 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z994 20),Z6744,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u39 Z1989 39),(R (R Z7488 u64 64) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z273 u14 14),Z6024,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u20 Z1212 20),Z6890,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u60 Z2261 60),(R Z7638 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3639⟩,⟨⟨Z488,(R Z6332 u80 80),Z488,Z488⟩,⟨(R u60 Z1423 60),Z7121,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2522,(R Z7831 u64 64),Z2522,Z2522⟩,(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z599,Z6524,Z599,Z599⟩,⟨(R u93 Z1580 93),(R Z7352 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5599,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z6781 u80 80) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2133 u97 97),(R (R Z7511 u64 64) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3337⟩,⟨⟨(R u39 Z310 39),Z6106,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1335,(R Z6944 u80 80),Z1335,Z1335⟩,⟨(R u109 Z2313 109),(R Z7671 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3726⟩,⟨⟨Z522,Z6382,Z522,Z522⟩,⟨(R (R Z1464 u84 84) u124 124),Z7181,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2558 113),Z4836⟩,⟨⟨Z724,Z6582,Z724,Z724⟩,⟨(R Z1654 u88 88),(R (R Z7399 u80 80) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2979,(R (R Z5115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5954,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R Z6805 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2188,Z7554,Z2188,Z2188⟩,Z3413⟩,⟨⟨Z354,Z6210,Z354,Z354⟩,⟨Z1359,Z6986,Z1359,Z1359⟩,⟨(R u45 Z2335 45),Z7712,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3830⟩,⟨⟨Z556,Z6430,Z556,Z556⟩,⟨(R u93 Z1491 93),Z7246,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2615 113),(R (R Z4914 u14 14) u78 78)⟩,⟨⟨Z786,Z6658,Z786,Z786⟩,⟨(R u100 Z1799 100),(R (R Z7427 u80 80) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3045,(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5988,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1186,Z6832,Z1186,Z1186⟩,⟨Z2235,(R Z7587 u64 64),Z2235,Z2235⟩,Z3564⟩,⟨⟨(R u104 Z392 104),Z6272,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1396,(R Z7073 u80 80),Z1396,Z1396⟩,⟨(R (R (R Z2459 u40 40) u47 47) u64 64),Z7738,(R (R (R Z2459 u40 40) u47 47) u64 64),(R (R (R Z2459 u40 40) u47 47) u64 64)⟩,Z3882⟩,⟨⟨Z573,(R Z6476 u88 88),Z573,Z573⟩,⟨(R u93 Z1528 93),(R (R Z7306 u64 64) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2769,(R (R Z5008 u56 56) u120 120)⟩,⟨⟨(R Z934 u81 81),Z6718,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1871,(R Z7455 u80 80),Z1871,Z1871⟩,(R u60 Z3072 60),Z5223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5460 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z998 20),(R Z6749 u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z7495,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z285,(R Z6042 u80 80),Z285,Z285⟩,⟨Z1254,Z6896,Z1254,Z1254⟩,⟨Z2272,(R (R Z7642 u64 64) u88 88),Z2272,Z2272⟩,Z3647⟩,⟨⟨Z500,(R (R Z6348 u64 64) u80 80),Z500,Z500⟩,⟨(R u20 Z1427 20),Z7126,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u49 Z2528 49),Z7840,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4773⟩,⟨⟨Z607,Z6536,Z607,Z607⟩,⟨(R u93 Z1591 93),(R Z7369 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2921 113),(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5623,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R Z6788 u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2152,Z7517,Z2152,Z2152⟩,Z3359⟩,⟨⟨Z331,(R Z6124 u88 88),Z331,Z331⟩,⟨Z1344,Z6948,Z1344,Z1344⟩,⟨(R u109 Z2318 109),(R Z7676 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3758⟩,⟨⟨Z541,Z6396,Z541,Z541⟩,⟨(R u29 Z1473 29),(R Z7195 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2579 49),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R Z750 u47 47),Z6596,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7405 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2991,(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5964,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z6812,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2199,Z7559,Z2199,Z2199⟩,Z3460⟩,⟨⟨Z359,Z6224,Z359,Z359⟩,⟨Z1382,Z7016,Z1382,Z1382⟩,⟨(R u109 Z2358 109),Z7716,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3863⟩,⟨⟨Z560,(R Z6446 u64 64),Z560,Z560⟩,⟨(R u93 Z1495 93),Z7281,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2628,(R (R Z4919 u14 14) u78 78)⟩,⟨⟨Z796,Z6668,Z796,Z796⟩,⟨(R u100 Z1848 100),(R (R Z7431 u80 80) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z3049 u124 124),(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5996,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z6866,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2239,Z7603,Z2239,Z2239⟩,Z3589⟩,⟨⟨(R u65 Z440 65),Z6288,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R Z7078 u80 80),Z1406,Z1406⟩,⟨(R u104 Z2472 104),Z7780,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3886⟩,⟨⟨Z578,(R Z6486 u88 88),Z578,Z578⟩,⟨(R u93 Z1535 93),Z7318,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2779,Z5045⟩,⟨⟨Z979,Z6726,Z979,Z979⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7469 u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u109 (R u93 Z3151 93) 109),Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1002 20),(R Z6764 u80 80),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z7501 u88 88),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z294 u78 78),(R Z6054 u88 88),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),(R Z6931 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u100 Z2279 100),(R Z7653 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3684⟩,⟨⟨(R Z507 u78 78),(R Z6356 u88 88),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1432 60),Z7154,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2550 113),Z7849,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R Z614 u80 80),Z6550,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1628 u64 64),Z7381,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2939 113),(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5661,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R (R Z6792 u64 64) u80 80),Z1108,Z1108⟩,⟨Z2172,Z7528,Z2172,Z2172⟩,Z3376⟩,⟨⟨Z343,Z6156,Z343,Z343⟩,⟨Z1349,Z6964,Z1349,Z1349⟩,⟨(R u109 Z2322 109),(R Z7683 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3762⟩,⟨⟨Z545,Z6408,Z545,Z545⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7203 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2591 49),(R (R Z4899 u56 56) u120 120)⟩,⟨⟨(R Z772 u80 80),Z6634,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z7410 u64 64) u80 80),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R Z2996 u124 124),(R (R Z5131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5972 u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R Z6818 u88 88),Z1158,Z1158⟩,⟨Z2219,(R Z7571 u88 88),Z2219,Z2219⟩,Z3467⟩,⟨⟨Z367,Z6238,Z367,Z367⟩,⟨Z1388,Z7025,Z1388,Z1388⟩,⟨(R u109 Z2409 109),Z7721,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3873⟩,⟨⟨Z564,(R Z6454 u88 88),Z564,Z564⟩,⟨(R u93 Z1499 93),(R Z7293 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2713 113),Z4968⟩,⟨⟨(R u20 Z894 20),Z6682,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1854 100),(R Z7437 u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u60 Z3055 60),(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6008,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z6874,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2243,(R Z7622 u64 64),Z2243,Z2243⟩,Z3617⟩,⟨⟨(R u65 Z452 65),(R Z6300 u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z7082,Z1412,Z1412⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7819,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z582,Z6494,Z582,Z582⟩,⟨(R u29 Z1556 29),(R Z7334 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2783 u120 120),(R (R Z5061 u14 14) u78 78)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6734,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u104 Z1951 104),(R (R Z7473 u64 64) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3195,Z5259⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22303 ok22303)
