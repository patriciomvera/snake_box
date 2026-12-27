import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112161125400648) (lf 57349) (lf 57349)) (node (lf 999886538786652302) (lf 14227767368) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259986953) (lf 7305577260705321746440) (lf 57729259986953) (lf 57729259986953)) (lf 131407344877742)) (node (node (lf 9740205143287027277830) (lf 123154966773776) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772016811) (lf 1130533258238197772) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 8707908120375079010326) (lf 64327135043605) (lf 64327135043605)) (lf 208914994790460)) (node (node (lf 96217938911367) (lf 963856087936204828) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577405079) (lf 16845668388) (lf 16577405079) (lf 16577405079)) (lf 1810643) (lf 3391803)) (node (node (lf 87421443301523) (lf 15033761888) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 1107976778201088038) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 5829855753602429288464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 698139315229851656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980235) (lf 7231952413996934955016) (lf 13758980235) (lf 13758980235)) (lf 2007157)) (node (node (lf 9597722763) (lf 8264925054926368129048) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 891797947900542990) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834406036) (lf 118760544075846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529)) (node (node (lf 79724190736521) (lf 7084360459103108497438) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526425) (lf 15570526312) (lf 12953526425) (lf 12953526425)) (lf 15101304989) (lf 3457353)) (node (node (lf 7895918115861830975622) (lf 7822338316140471222316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806492703664705601592) (lf 891813891691561016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7047274567) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 86871082516496) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368627269666) (lf 1044920334828765192) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1062962225558880396) (lf 9076842994153359736840) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023639)) (node (node (lf 112709673787531) (lf 117657945423896) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369121227842879504) (lf 747682760227078164) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441649815) (lf 7969885260326791331908) (lf 119311441649815) (lf 119311441649815)) (lf 3490077)) (node (node (lf 29139004497941) (lf 116558836432926) (lf 29139004497941) (lf 29139004497941)) (node (lf 417835) (lf 882795697320525860) (lf 417835) (lf 417835)) (lf 1585337444088922200) (lf 3539291)) (node (node (lf 119307280507029) (lf 123156980039726) (lf 119307280507029) (lf 119307280507029)) (node (lf 1728707) (lf 1107993270875504708) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 810742501865848876))) (node (node (node (lf 9597689991) (lf 783705504831881232) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 1130493675819008012) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167980561) (lf 118757188632596) (lf 5167980561) (lf 5167980561)) (lf 16443449529)) (node (node (lf 7527046280383705464964) (lf 774704902646890524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 16845553686) (lf 101716973740181) (lf 101716973740181)) (lf 48933972287513) (lf 3260711)) (node (node (lf 117108257235077) (lf 954862088324022324) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056347) (lf 1153011674963247140) (lf 2056347) (lf 2056347)) (lf 1876131) (lf 3244397)) (node (node (lf 1302683) (lf 123157382692916) (lf 1302683) (lf 1302683)) (node (lf 5839069255) (lf 1071975468972752984) (lf 5839069255) (lf 5839069255)) (lf 16040960235) (lf 864790088998453300)))) (node (node (node (node (lf 1138821) (lf 1597512) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 117661435084876) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 8559964864919107715080) (lf 57730333745221) (lf 57730333745221)) (lf 17248919785)) (node (node (lf 92919001325703) (lf 8264843990133075312664) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416805) (lf 1107970729880502284) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308434414017740820) (lf 13153894448) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2105537)) (node (node (lf 783713206245908618) (lf 7896161312436369653788) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287270054) (lf 1269808) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1827027) (lf 3473729)) (node (node (lf 10671562903) (lf 7084360466799689891884) (lf 10671562903) (lf 10671562903)) (node (lf 4362592287) (lf 108862053597232) (lf 4362592287) (lf 4362592287)) (lf 15638241477) (lf 864770297789153296))) (node (node (node (lf 2483101701) (lf 7822104113566684741648) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 1130493675550572552) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551710789) (lf 7969876220142187741192) (lf 59928551710789) (lf 59928551710789)) (lf 16443662549)) (node (node (lf 1155085) (lf 8264952076524132401176) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1044920335231418382) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 140750776959046) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 9731948684) (lf 98966650126366) (lf 9731948684) (lf 9731948684)) (node (lf 1515673) (lf 15973179502) (lf 1515673) (lf 1515673)) (lf 1826911) (lf 3375445)) (node (node (lf 48929945346069) (lf 116559775957036) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624304824) (lf 1130538758749208632) (lf 106115624304824) (lf 106115624304824)) (lf 7449927719) (lf 864777994370547742))) (node (node (node (lf 13221666949) (lf 864783497096069136) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 1071941932593037320) (lf 96218610196615) (lf 96218610196615)) (node (lf 614415) (lf 90169483231246) (lf 614415) (lf 614415)) (lf 16577896633)) (node (node (lf 86321394720901) (lf 6641539521041959993372) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148170899) (lf 882790749048438804) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 9076689904751377694788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440927)) (node (node (lf 46732801187861) (lf 810742502201393196) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 972867689868099620) (lf 1548459) (lf 1548459)) (lf 123709958095064) (lf 3440993)) (node (node (lf 119307280490633) (lf 7896071253637961613364) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926090784102505085681668) (lf 1044943975603830854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1621353597059760200) (lf 94568939323436))) (node (node (node (lf 10134610055) (lf 810727102596153360) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 137998104920076) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 7305739396888977145876) (lf 14430150867) (lf 14430150867)) (lf 15638143161)) (node (node (lf 1171471) (lf 7084360458003596869660) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 85222217875478) (lf 134702591025317) (lf 134702591025317)) (lf 119311441764505) (lf 3506477)) (node (node (lf 117110136348821) (lf 954868685393788992) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 1130511269750145062) (lf 4362575917) (lf 4362575917)) (lf 1892515) (lf 3195253)) (node (node (lf 1279055281468424212) (lf 7822338327135587500096) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 126457193447558) (lf 1130533264412213352) (lf 126457193447558) (lf 126457193447558)) (lf 13429720636300764741676) (lf 105557948653632)))) (node (node (node (node (lf 1138823) (lf 1008918473160097859) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 123159530176596) (lf 1351843) (lf 1351843)) (node (lf 5973286921) (lf 107761266884616) (lf 5973286921) (lf 5973286921)) (lf 17181819112)) (node (node (lf 92919001391241) (lf 92369177870360) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651620) (lf 16845488142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704738771141) (lf 108863999754296) (lf 134704738771141) (lf 134704738771141)) (lf 3195139)) (node (node (lf 9346855575561) (lf 123155772080156) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989973884518550) (lf 13153894427) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1728715) (lf 3195205)) (node (node (lf 14429659287) (lf 7896017206044386557996) (lf 14429659287) (lf 14429659287)) (node (lf 12953575583) (lf 127553751547952) (lf 12953575583) (lf 12953575583)) (lf 15906676901) (lf 878307490654584856))) (node (node (node (lf 4630618117) (lf 6346382602065745772560) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 137997836484616) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551661581) (lf 7969885227341442498568) (lf 59928551661581) (lf 59928551661581)) (lf 16443416757)) (node (node (lf 42334217707533) (lf 105563317338136) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 1071941932995690510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 972867685371478052) (lf 65426915254295) (lf 65426915254295)) (lf 3211543)) (node (node (lf 3422740499) (lf 918821190503039006) (lf 3422740499) (lf 3422740499)) (node (lf 12416622761) (lf 17181139072) (lf 12416622761) (lf 12416622761)) (lf 778327) (lf 3539285)) (node (node (lf 31337759285257) (lf 98967723868206) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441906360) (lf 1130522266879852612) (lf 140750441906360) (lf 140750441906360)) (lf 16040927463) (lf 1008893184392585246))) (node (node (node (lf 1543577607) (lf 1008898685172187152) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 1107970729612066824) (lf 11745419399) (lf 11745419399)) (node (lf 7449665551) (lf 127552879132686) (lf 7449665551) (lf 7449665551)) (lf 16577798361)) (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308920467) (lf 972862741596012564) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 8560262136579375169606) (lf 53332287348821) (lf 53332287348821)) (lf 3178789)) (node (node (lf 117108257235091) (lf 963864889532268588) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564843) (lf 1062939682415673380) (lf 1564843) (lf 1564843)) (lf 140752589652184) (lf 3162467)) (node (node (lf 972861642219094152) (lf 954862082686779444) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377247941) (lf 1071965573368102982) (lf 125908377247941) (lf 125908377247941)) (lf 1908967) (lf 954857684640227372))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 1130511268005314572) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430134419) (lf 8707908119275567382548) (lf 14430134419) (lf 14430134419)) (lf 1153056760108089528)) (node (node (lf 25840603750411) (lf 8264952078723155656732) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 891797948437413910) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101272277) (lf 3211569)) (node (node (lf 7822230220957885309074) (lf 116559507521608) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 1044926383417786406) (lf 4094074909) (lf 4094074909)) (lf 1876069) (lf 3219847)) (node (node (lf 990895282651873428) (lf 8265096213702441074752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166964805) (lf 1108013062084804712) (lf 48933166964805) (lf 48933166964805)) (lf 15906676941) (lf 954868679756505152)))) (node (node (node (node (lf 1204363) (lf 14227767363) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 698134917183275016) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 140746616209416) (lf 1663051) (lf 1663051)) (lf 7852679219)) (node (node (lf 756688309476966532) (lf 94568200896536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 846771849111306380) (lf 85221681004558) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330671253) (lf 118760409858116) (lf 121510330671253) (lf 121510330671253)) (lf 3449251)) (node (node (lf 3288473615) (lf 6641602572536254922782) (lf 3288473615) (lf 3288473615)) (node (lf 12953526453) (lf 16845946950) (lf 12953526453) (lf 12953526453)) (lf 1663131) (lf 3162439)) (node (node (lf 10671546503) (lf 918828887084433452) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 130852286480432) (lf 1581121) (lf 1581121)) (lf 9003074085041038983332) (lf 10201096216))) (node (node (node (lf 9463472261) (lf 756691608480759824) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 1130511267736879112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 9076689871766028861448) (lf 121509793800333) (lf 121509793800333)) (lf 16577880279)) (node (node (lf 81000834017446539126980612) (lf 112160387203096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 9932333076) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 7305793459875714990136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 7822338308443889827870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 90170355744804) (lf 12416524441) (lf 12416524441)) (lf 15101321375) (lf 3359067)) (node (node (lf 10330428896601853558792) (lf 11677532206) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 680003) (lf 1130533261996294212) (lf 680003) (lf 680003)) (lf 16577847527) (lf 117660831776854))) (node (node (node (lf 2617368583) (lf 774698305577123856) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 698140415009931276) (lf 92919941079177) (lf 92919941079177)) (node (lf 794697) (lf 9932505108) (lf 794697) (lf 794697)) (lf 17248985305)) (node (node (lf 112711552835717) (lf 918826693429919772) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 1071941933398343700) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348761) (lf 8707908156658962727000) (lf 53332287348761) (lf 53332287348761)) (lf 3326245)) (node (node (lf 86321931657349) (lf 95668786495534) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 1098968479434702884) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 3309929)) (node (node (lf 972878684850651272) (lf 7896161325630509187124) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1026932878448541828) (lf 1130538759688732742) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15638241449) (lf 878307492130979886))) (node (node (node (lf 9739988966106397196292) (lf 9664266256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 1130522263121756172) (lf 11745468587) (lf 11745468587)) (node (lf 64327135158293) (lf 7305739397988488773654) (lf 64327135158293) (lf 64327135158293)) (lf 8658002029)) (node (node (lf 87420906365063) (lf 7896071240443822080028) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 1130533258909286422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1008925627905638552) (lf 3277107)) (node (node (lf 1237015) (lf 1008922876038611028) (lf 1237015) (lf 1237015)) (node (lf 499741) (lf 1071947981182058534) (lf 499741) (lf 499741)) (lf 7047258149) (lf 3441021)) (node (node (lf 10551960965571011592206) (lf 123158187999296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7047028807) (lf 1108016360619688046) (lf 7047028807) (lf 7047028807)) (lf 1067481769849749676) (lf 1008913531800387648))))) (node (node (node (node (node (lf 90119) (lf 112163272884296) (lf 90119) (lf 90119)) (node (lf 999903581552459926) (lf 14362001480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973286981) (lf 8559955857719852957704) (lf 5973286981) (lf 5973286981)) (lf 16040960233)) (node (node (lf 9740205143287027277828) (lf 6346382606463792283672) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1417261) (lf 1071941932861472780) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 108862657576996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2105473)) (node (node (lf 6420178585566483398790) (lf 10469572636) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12013854871) (lf 11141341222) (lf 12013854871) (lf 12013854871)) (lf 1810635) (lf 3350935)) (node (node (lf 10268893331) (lf 783720897994670124) (lf 10268893331) (lf 10268893331)) (node (lf 12685058205) (lf 138001057775664) (lf 12685058205) (lf 12685058205)) (lf 7852564517) (lf 711647910458277904))) (node (node (node (lf 1089541) (lf 6346364587667236257808) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 10402988040) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772246155) (lf 7305739390291907379208) (lf 15772246155) (lf 15772246155)) (lf 7852679253)) (node (node (lf 13624254603) (lf 95667712540696) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1130512367651176462) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 127556637229126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 79724123619464) (lf 810734799177547806) (lf 79724123619464) (lf 79724123619464)) (node (lf 1581241) (lf 16846225512) (lf 1581241) (lf 1581241)) (lf 14832804045) (lf 3375437)) (node (node (lf 1253401) (lf 7896125292435443646508) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601584) (lf 1130512370469748792) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7047274535) (lf 774708756708950046))) (node (node (node (lf 11074117765) (lf 774711504548495376) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1130531058946473992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464460) (lf 9445795890026731372552) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17249001717)) (node (node (lf 95118293049483) (lf 123155503644696) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 137998641790996) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 8560181070686570725444) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 46731190542357) (lf 117658348077086) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455200006170) (lf 1130511269615927332) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 141302345490649) (lf 3318163)) (node (node (lf 101715094462601) (lf 864790089333997620) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 1130538759554515012) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 810742495423397932))) (node (node (node (lf 10134560903) (lf 7527055287578597376016) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 747682759690207244) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510190609) (lf 127553281785876) (lf 6510190609) (lf 6510190609)) (lf 17248887001)) (node (node (lf 7527046286980976582794) (lf 7527046286976412385308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 738675561106538518) (lf 99517816152213) (lf 99517816152213)) (lf 53332287234073) (lf 3309863)) (node (node (lf 117110136316053) (lf 963869287578779700) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150015983770) (lf 91269867372582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925351) (lf 3309933)) (node (node (lf 1269907) (lf 918839882200711232) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 1130534362850115672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224444023324234301610) (lf 918833285130903604)))) (node (node (node (node (lf 1204357) (lf 954875276826345539) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 123158993305676) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 90169080578056) (lf 48933166948361) (lf 48933166948361)) (lf 140753462198504)) (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 698139315632504846) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308436063486509076) (lf 13288128560) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17248821441)) (node (node (lf 783713206245908614) (lf 8265096193911231774748) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107989974287270038) (lf 2056240) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1827019) (lf 3506497)) (node (node (lf 118208171548823) (lf 810742495758942252) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243487) (lf 138001997414448) (lf 4228243487) (lf 4228243487)) (lf 15638241445) (lf 918841536031588368))) (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 747682759421771784) (lf 125906229469349) (lf 125906229469349)) (node (lf 7315497029) (lf 8707745983091911983112) (lf 7315497029) (lf 7315497029)) (lf 16443662517)) (node (node (lf 24740957888523) (lf 98966247473176) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 1130531059349127182) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587159) (lf 127557845188696) (lf 48934106587159) (lf 48934106587159)) (lf 3244301)) (node (node (lf 9731948680) (lf 7527136360068471586846) (lf 9731948680) (lf 9731948680)) (node (lf 106115288703129) (lf 16846274670) (lf 106115288703129) (lf 106115288703129)) (lf 6510338135) (lf 3391829)) (node (node (lf 31337759301641) (lf 117659287601196) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 891820488761327684) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798663) (lf 878307491057238046))) (node (node (node (lf 13221798021) (lf 92368640999440) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 1130534357481406472) (lf 127005338443943) (lf 127005338443943)) (node (lf 909383) (lf 9529851918) (lf 909383) (lf 909383)) (lf 17249001705)) (node (node (lf 95117487743109) (lf 7084261378811794538524) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308936883) (lf 1130511268542185492) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 8560262135479863541828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473695)) (node (node (lf 83418980840614172431630340) (lf 864785697729937452) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 1130522264732368932) (lf 1548443) (lf 1548443)) (lf 1153045214564942040) (lf 3490145)) (node (node (lf 119309428007061) (lf 8265006135112823734324) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681079912863791333380) (lf 1130531063107223622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1621353597059760200) (lf 107213927022636))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (node (lf 828755251310133384) (lf 828747552983023628) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309199059) (lf 7305793440084505690132) (lf 16309199059) (lf 16309199059)) (lf 1153056760913526968)) (node (node (lf 25840603766799) (lf 810733699665920028) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 1130504671606538262) (lf 134702591025301) (lf 134702591025301)) (lf 15101272279) (lf 3457327)) (node (node (lf 117110136283269) (lf 1008911880922333248) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 891803996086911014) (lf 4362575901) (lf 4362575901)) (lf 1990891) (lf 3252619)) (node (node (lf 1279055281468424204) (lf 7896125303430559924288) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1035945575395639430) (lf 1071984265065775208) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726093) (lf 107215269199936)))) (node (node (node (node (lf 1204359) (lf 13690830915) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 123159664394326) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 108860778528776) (lf 7047028745) (lf 7047028745)) (lf 17181802728)) (node (node (lf 6198790635083801870468) (lf 1008898685709058072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307651596) (lf 738675560569667598) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307415701) (lf 118759604551736) (lf 119311307415701) (lf 119311307415701)) (lf 3219847)) (node (node (lf 26939175854093) (lf 92369580523550) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 13154607172) (lf 1515577) (lf 1515577)) (lf 2056403) (lf 3227973)) (node (node (lf 10671546515) (lf 98967589650476) (lf 10671546515) (lf 10671546515)) (node (lf 1564847) (lf 138004279394352) (lf 1564847) (lf 1564847)) (lf 16443547845) (lf 107212584845336))) (node (node (node (lf 2483200005) (lf 6420169578360718196752) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 828747552714588168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124496039062568972) (lf 8560181037701221892104) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 134705544077493)) (node (node (lf 24740957888517) (lf 954846689523990552) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071952929991475342) (lf 1130534357884059662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 8707908128071660404772) (lf 65426780905495) (lf 65426780905495)) (lf 3277079)) (node (node (lf 10134659219) (lf 954849988058873886) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 17181925504) (lf 12416622745) (lf 12416622745)) (lf 6376054815) (lf 3359063)) (node (node (lf 48929945329673) (lf 105564793733166) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 1044942876092203076) (lf 565315) (lf 565315)) (lf 16577798375) (lf 10603749406))) (node (node (node (lf 2617319431) (lf 11275468816) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 1130538755527983112) (lf 15503581351) (lf 15503581351)) (node (lf 630857) (lf 130851414065166) (lf 630857) (lf 630857)) (lf 16577798329)) (node (node (lf 112711552868493) (lf 783718704608559132) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1130522263658627092) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 8707836089169320017990) (lf 48934106603593) (lf 48934106603593)) (lf 3195173)) (node (node (lf 99516339626131) (lf 1008900885806055468) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 1130533259848810532) (lf 1564827) (lf 1564827)) (lf 843877) (lf 3178857)) (node (node (lf 972878684850667668) (lf 12080185396) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 117111747289221) (lf 1130534361642156102) (lf 117111747289221) (lf 117111747289221)) (lf 15638257833) (lf 1008900880973979692))) (node (node (node (lf 13356032135) (lf 918813493921644560) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468488) (lf 891797947766325260) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16309182611) (lf 107762206408726) (lf 16309182611) (lf 16309182611)) (lf 1153055660596461752)) (node (node (lf 3154370575) (lf 98966515908636) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759972) (lf 972862741730230294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622493337) (lf 3244337)) (node (node (lf 7822230218758660702340) (lf 117659019165768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499765) (lf 1130531060959739942) (lf 499765) (lf 499765)) (lf 7315726437) (lf 3375485)) (node (node (lf 990895282651873420) (lf 116561118134336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259987013) (lf 1130534364192292972) (lf 57729259987013) (lf 57729259987013)) (lf 15906676909) (lf 954870336271843392)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 1130480481410842632) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 630859) (lf 9002758780282980319240) (lf 630859) (lf 630859)) (lf 16577896691)) (node (node (lf 756688309946753158) (lf 783709902878392344) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1062952877763674276) (lf 1130504671069667342) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704470204565) (lf 127556503011396) (lf 134704470204565) (lf 134704470204565)) (lf 3514795)) (node (node (lf 26939175837705) (lf 7084324430306089467934) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 14496235547) (lf 12416622761) (lf 12416622761)) (lf 9224371956932425629850) (lf 3211591)) (node (node (lf 118208171532423) (lf 954857684640268332) (lf 118208171532423) (lf 118208171532423)) (node (lf 70922862534705) (lf 138005084799024) (lf 70922862534705) (lf 70922862534705)) (lf 1892455) (lf 878307490923020316))) (node (node (node (lf 10000343173) (lf 6420178585559972954128) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 891797947497889800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 8560262102494514708488) (lf 130305886822541) (lf 130305886822541)) (lf 2023667)) (node (node (lf 81000834017453136398098436) (lf 7896161310237346398232) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189365777) (lf 10403086356) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441748167) (lf 8560172056890246201400) (lf 119311441748167) (lf 119311441748167)) (lf 3391773)) (node (node (lf 1220629) (lf 7896125284738862252062) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 137999715532836) (lf 516157) (lf 516157)) (lf 14967038111) (lf 3391835)) (node (node (lf 10330573028832560988180) (lf 7896161322331974303790) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 1071964473856475204) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 1376419))) (node (node (node (lf 2617434119) (lf 7527046280379342618640) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402149) (lf 10403020812) (lf 128104447402149) (lf 128104447402149)) (node (lf 598033) (lf 101165002326036) (lf 598033) (lf 598033)) (lf 17248985273)) (node (node (lf 112711552966797) (lf 954855490448949276) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 1098963531162615828) (lf 64325255864341) (lf 64325255864341)) (lf 48934106505241) (lf 3162407)) (node (node (lf 99516339658901) (lf 918829992770109486) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056371) (lf 1130537657895387172) (lf 2056371) (lf 2056371)) (lf 1925349) (lf 3342697)) (node (node (lf 237595) (lf 8265096207105371308084) (lf 237595) (lf 237595)) (node (lf 1026937276495052932) (lf 1153030366660919366) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15638241449) (lf 95668450951214))) (node (node (node (lf 79791760533807327459983364) (lf 112159850332176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 1044920335097200652) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610181) (lf 7305793441184017317910) (lf 64327403610181) (lf 64327403610181)) (lf 1711438234930479164)) (node (node (lf 96216999387271) (lf 105563585773596) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 1098963531296833558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 778323) (lf 3424565)) (node (node (lf 47830836387863) (lf 14228455508) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559221) (lf 1130534359494672422) (lf 12953559221) (lf 12953559221)) (lf 7852630117) (lf 3473789)) (node (node (lf 10551960982613777399830) (lf 954875276826345544) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4899528713) (lf 1130538762373087342) (lf 4899528713) (lf 4899528713)) (lf 1957999) (lf 12885450816))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 15033172040) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7047028805) (lf 7231799291609604079624) (lf 7047028805) (lf 7047028805)) (lf 17248936173)) (node (node (lf 84122371432583) (lf 7084252369413516525592) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416811) (lf 1098963530625744908) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544182333624451366932) (lf 11140464678) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8657838145)) (node (node (lf 711647915559436422) (lf 7822338307344378200092) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16577257623) (lf 16845684774) (lf 16577257623) (lf 16577257623)) (lf 2056413) (lf 3375425)) (node (node (lf 118207768879251) (lf 7527055302971760164908) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992669) (lf 107762541953072) (lf 12684992669) (lf 12684992669)) (lf 6778560549) (lf 774708755769425936))) (node (node (node (lf 872488965) (lf 6420151563962208682000) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 16845438984) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053954476615417994) (lf 8560117987306438590472) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852433461)) (node (node (lf 13624270987) (lf 7084360455804573614104) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 972862741193359374) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002017000365523092) (lf 130855172161606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293449)) (node (node (lf 79724123619464) (lf 7527082316872943042590) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416524441) (lf 15838961772) (lf 12416524441) (lf 12416524441)) (lf 14832803997) (lf 3457357)) (node (node (lf 13745439023113) (lf 112161729380396) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705568816) (lf 1130522266074546232) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7986864231) (lf 774706001822973982))) (node (node (node (lf 13221601413) (lf 783718703803252752) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368157466630) (lf 1062934733338279944) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854107422429315212) (lf 9445561705045130936332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896681)) (node (node (lf 112710479093899) (lf 756691609286066204) (lf 112710479093899) (lf 112710479093899)) (node (lf 11289920812058490978322) (lf 828747553519894548) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798002144061571270) (lf 8707755023276515573828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359007)) (node (node (lf 46732801155093) (lf 123155906297886) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 891802896575283236) (lf 1564861) (lf 1564861)) (lf 141302345474265) (lf 3375457)) (node (node (lf 119307280507017) (lf 7527136372163099492404) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734412161093) (lf 972886381565771846) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 864785690951942188))) (node (node (node (lf 11208302727) (lf 7895990169053459496976) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 1130494775330652172) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510157841) (lf 140747421515796) (lf 6510157841) (lf 6510157841)) (lf 17248886969)) (node (node (lf 7527046286980775231620) (lf 94568469331996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 1130493676490096662) (lf 134702322573477) (lf 134702322573477)) (lf 123709622509781) (lf 3391789)) (node (node (lf 99516339626117) (lf 1008905283852566580) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 1130504672680280102) (lf 1548349) (lf 1548349)) (lf 1990887) (lf 3285391)) (node (node (lf 1269899) (lf 954868679756546112) (lf 1269899) (lf 1269899)) (node (lf 126458200121538) (lf 1130537661385048152) (lf 126458200121538) (lf 126458200121538)) (lf 1941613) (lf 1008905279020490804)))) (node (node (node (node (lf 1335429) (lf 954875284275494988) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 8265105231896812109908) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 9127198728) (lf 57729259970569) (lf 57729259970569)) (lf 15973843176)) (node (node (lf 92918464454789) (lf 86871619387416) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 698140415144149006) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 17180917808) (lf 134704470319301) (lf 134704470319301)) (lf 3162371)) (node (node (lf 783713206178758790) (lf 116558702215196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107986675349635222) (lf 12349300792) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 2056415) (lf 3522881)) (node (node (lf 10268893319) (lf 7527082324569524437036) (lf 10268893319) (lf 10268893319)) (node (lf 1581247) (lf 118757658394672) (lf 1581247) (lf 1581247)) (lf 16443613413) (lf 954842291477438480))) (node (node (node (lf 1409392645) (lf 5829873768000938803216) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 1130494775062216712) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167947789) (lf 9002893888271801679880) (lf 5167947789) (lf 5167947789)) (lf 16443547861)) (node (node (lf 24740957921293) (lf 7822284261949826400280) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 1062934733740933134) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 140751984918616) (lf 65426915254343) (lf 65426915254343)) (lf 3277077)) (node (node (lf 9731932296) (lf 7822284265248361283614) (lf 9731932296) (lf 9731932296)) (node (lf 12953526453) (lf 16846323828) (lf 12953526453) (lf 12953526453)) (lf 794719) (lf 3424597)) (node (node (lf 48929945346057) (lf 123156845821996) (lf 48929945346057) (lf 48929945346057)) (node (lf 140750441922748) (lf 1130512371275055172) (lf 140750441922748) (lf 140750441922748)) (lf 7986798631) (lf 918821190502998046))) (node (node (node (lf 1105927) (lf 918826692624613392) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 1098963530357309448) (lf 11342766215) (lf 11342766215)) (node (lf 581647) (lf 108861181181966) (lf 581647) (lf 581647)) (lf 17249001689)) (node (node (lf 112709673787525) (lf 711654507863588892) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466515) (lf 891797948303196180) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061472918) (lf 8707836088069808390212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490079)) (node (node (lf 86321931657363) (lf 94569274867756) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056381) (lf 1044925283906158628) (lf 2056381) (lf 2056381)) (lf 140752589668572) (lf 3514795)) (node (node (lf 119309428007049) (lf 105565196386356) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681115941660810297348) (lf 1062958374113345606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 197919140266056) (lf 918828892922937388))) (node (node (node (lf 13355835527) (lf 864770298124697616) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468516) (lf 1130504670935449612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295916691) (lf 8560172037099036901396) (lf 14295916691) (lf 14295916691)) (lf 1153056760913395896)) (node (node (lf 2080514063) (lf 7527082315773431414812) (lf 2080514063) (lf 2080514063)) (node (lf 103915996881045) (lf 882790749182656534) (lf 103915996881045) (lf 103915996881045)) (lf 123709622509721) (lf 3506479)) (node (node (lf 6641530511650192507012) (lf 12886278208) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532541) (lf 1130512369261789222) (lf 532541) (lf 532541)) (lf 1925315) (lf 3449251)) (node (node (lf 846763051944411276) (lf 112163071557696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 1130534363923857512) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726061) (lf 918839882200670272)))) (node (node (node (node (lf 1335431) (lf 13691805772) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 137998641618964) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 118756383326216) (lf 57730333745161) (lf 57730333745161)) (lf 1990771)) (node (node (lf 684626317392527492) (lf 11275534360) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460010125) (lf 1130493675953225742) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704738771093) (lf 140749837434936) (lf 134704738771093) (lf 134704738771093)) (lf 3260675)) (node (node (lf 26939175854089) (lf 11275583518) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953542169) (lf 16845930564) (lf 35737953542169) (lf 35737953542169)) (lf 1728667) (lf 3293509)) (node (node (lf 118208171532435) (lf 864785691287486508) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564831) (lf 129752774836272) (lf 1564831) (lf 1564831)) (lf 16443547813) (lf 918841536568459288))) (node (node (node (lf 4630683653) (lf 702640711539064848) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 1130504670667014152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713566560397) (lf 8707754990291166740488) (lf 112713566560397) (lf 112713566560397)) (lf 1103514964915290292)) (node (node (lf 42334217805837) (lf 963853888912949272) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 1107970730014720014) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 8707908129171172032550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424537)) (node (node (lf 12013707411) (lf 963857187447832606) (lf 12013707411) (lf 12013707411)) (node (lf 12953526441) (lf 747687708499165220) (lf 12953526441) (lf 12953526441)) (lf 778271) (lf 3408215)) (node (node (lf 48932092846101) (lf 954858784151896110) (lf 48932092846101) (lf 48932092846101)) (node (lf 581699) (lf 1130531062973005892) (lf 581699) (lf 581699)) (lf 15638257863) (lf 95668787241006))) (node (node (node (lf 4764803079) (lf 6420241635954756255760) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 698136016963354636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 794701) (lf 8707908115977032499214) (lf 794701) (lf 794701)) (lf 16577667257)) (node (node (lf 95118293049477) (lf 810740302372831260) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 1044920335634071572) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 8707908146763358076998) (lf 48934106603545) (lf 48934106603545)) (lf 3227941)) (node (node (lf 117108525670547) (lf 11544100908) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 1071946881670430756) (lf 2056383) (lf 2056383)) (lf 827427) (lf 3211625)) (node (node (lf 7969822186296669536392) (lf 7822338320538517733428) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1026937276964839618) (lf 1098987171132375110) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15638257833) (lf 11543273516))) (node (node (node (lf 1122313) (lf 954842291477479440) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 1130512367516958732) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8929188018558074372242) (lf 108861718052886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2056435)) (node (node (lf 87420906365067) (lf 864776895194464284) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 1044920335768289302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564368537) (lf 3309873)) (node (node (lf 7822230220957683957892) (lf 1376328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 1062940781927301158) (lf 4094009373) (lf 4094009373)) (lf 7852597349) (lf 3391869)) (node (node (lf 8117414155484147122316) (lf 8265105220901695832128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 1130537662727225452) (lf 40136939708425) (lf 40136939708425)) (lf 15906480301) (lf 963877535526600768)))) (node (node (node (node (lf 1597579) (lf 15033172035) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370608674) (lf 698136016694919176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 876619) (lf 882780298319101960) (lf 876619) (lf 876619)) (lf 16577880275)) (node (node (lf 756688309946753156) (lf 7822203197156533583896) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1062944631225090188) (lf 882790748645785614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 129755526299716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3547567)) (node (node (lf 3288473613) (lf 94568603549726) (lf 3288473613) (lf 3288473613)) (node (lf 12416622745) (lf 14496784472) (lf 12416622745) (lf 12416622745)) (lf 15101305045) (lf 3293511)) (node (node (lf 14429708439) (lf 963864884029227052) (lf 14429708439) (lf 14429708439)) (node (lf 11806208975238779568176) (lf 882806692436803640) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449944167) (lf 107212853280796))) (node (node (node (lf 11074084997) (lf 7084261372214724771856) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 1130512367248523272) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 8707836055084459556872) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577781975)) (node (node (lf 86321394720907) (lf 8265096191712208519192) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622097) (lf 738675560972320788) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441748119) (lf 9445615772429915291704) (lf 119311441748119) (lf 119311441748119)) (lf 3440925)) (node (node (lf 15944596496403) (lf 8265060166213724373022) (lf 15944596496403) (lf 15944596496403)) (node (lf 499763) (lf 828752501791981604) (lf 499763) (lf 499763)) (lf 123160269340830) (lf 3440987)) (node (node (lf 84122774184073) (lf 116559910174766) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 1098986071620747332) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 1597608))) (node (node (node (lf 4764917767) (lf 7822194185559232315408) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335497) (lf 16845471756) (lf 101716168335497) (lf 101716168335497)) (node (lf 794641) (lf 107762072190996) (lf 794641) (lf 794641)) (lf 16443580633)) (node (node (lf 6346382602072256233604) (lf 1008898685977493532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 1130537656821645332) (lf 64324987297813) (lf 64324987297813)) (lf 53332287332425) (lf 3211559)) (node (node (lf 117108525703317) (lf 1008901985317683246) (lf 117108525703317) (lf 117108525703317)) (node (lf 1400987) (lf 1107975678689460260) (lf 1400987) (lf 1400987)) (lf 1990885) (lf 3178861)) (node (node (lf 253979) (lf 116560312827956) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 1044953871208480856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908905) (lf 1008901980485607470))) (node (node (node (lf 9740205138888510980100) (lf 116557896908816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 1130531059214909452) (lf 15772000427) (lf 15772000427)) (node (lf 48933972254741) (lf 8560172038198548529174) (lf 48933972254741) (lf 48933972254741)) (lf 208915800162364)) (node (node (lf 96217938927759) (lf 918820090991411228) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416508055) (lf 1130537656955863062) (lf 12416508055) (lf 12416508055)) (lf 1558297153620230170) (lf 3211577)) (node (node (lf 47830836371475) (lf 1008923975550238806) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 1098969578946330662) (lf 12953559213) (lf 12953559213)) (lf 7315693637) (lf 3506557)) (node (node (lf 10551960982613777399822) (lf 13690830920) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745223) (lf 81372987424776) (lf 57730333745223) (lf 57730333745223)) (lf 16040943791) (lf 13087801408))))) (node (node (node (node (node (lf 1106053) (lf 589891) (lf 1106053) (lf 1106053)) (node (lf 8191210140077751713934) (lf 116561923440716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899512329) (lf 7305586267904576503816) (lf 4899512329) (lf 4899512329)) (lf 17248936169)) (node (node (lf 92918464454791) (lf 702645109585575960) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055082509) (lf 1130537656284774412) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 12348489776) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2105569)) (node (node (lf 783705509597364358) (lf 112160655638556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 855785096216887446) (lf 393243) (lf 855785096216887446) (lf 855785096216887446)) (lf 1810587) (lf 3408193)) (node (node (lf 87421443301511) (lf 95669054717996) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592303) (lf 138001863180336) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 810727102260609040))) (node (node (node (lf 1409359877) (lf 684626313029550096) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 738675560167014408) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 7305793433487435923464) (lf 1679437) (lf 1679437)) (lf 13724904574675183108148)) (node (node (lf 7453250302387237781643) (lf 810731500642664472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 1130522263255973902) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834291348) (lf 135253218738246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326217)) (node (node (lf 79724123619464) (lf 7822230222052832739358) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515689) (lf 16846258284) (lf 1515689) (lf 1515689)) (lf 14832738461) (lf 3490125)) (node (node (lf 31337759301653) (lf 7896161321232462676012) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664571351088) (lf 1130537659237564472) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 7449927751) (lf 810734798842003486))) (node (node (node (lf 11074183301) (lf 810740301567524880) (lf 11074183301) (lf 11074183301)) (node (lf 11745435815) (lf 1130533257969762312) (lf 11745435815) (lf 11745435815)) (node (lf 1062970472097415308) (lf 8707908114877520871436) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577896665)) (node (node (lf 112711552835723) (lf 6346391615862070296604) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482931) (lf 1130504671472320532) (lf 1482931) (lf 1482931)) (node (lf 8191327264458147414166) (lf 9002902928456405270596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408159)) (node (node (lf 46731190509573) (lf 783720904437121068) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548467) (lf 1130512369127571492) (lf 1548467) (lf 1548467)) (lf 1153045214564942040) (lf 3408225)) (node (node (lf 101715094446217) (lf 7822284277342989189172) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943860034904130) (lf 1130522267014070342) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 197919140266084) (lf 878307491996762156))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 85221546786828) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 7231952420594004721684) (lf 5839167571) (lf 5839167571)) (lf 17248755897)) (node (node (lf 7527046286980976582788) (lf 95667980976156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973625493) (lf 747682760361295894) (lf 101716973625493) (lf 101716973625493)) (lf 14564384981) (lf 3457325)) (node (node (lf 117108525670533) (lf 12080971828) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 882796796832153638) (lf 4362575925) (lf 4362575925)) (lf 1892547) (lf 3482023)) (node (node (lf 10478020865789331144716) (lf 12885491776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117661100425350) (lf 1062977065811017832) (lf 117661100425350) (lf 117661100425350)) (lf 7315497005) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 963882483530252364) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 117661971955796) (lf 417827) (lf 417827)) (node (lf 7047159881) (lf 101164197019656) (lf 7047159881) (lf 7047159881)) (lf 17181819116)) (node (node (lf 92919001325701) (lf 810740302104395800) (lf 92919001325701) (lf 92919001325701)) (node (lf 90671650296583557193433100) (lf 10403037198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117112149942421) (lf 107764488110136) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (node (lf 1107989974287171734) (lf 16845832248) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1826971) (lf 3547567)) (node (node (lf 118207768879239) (lf 7822230229749414133804) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953575599) (lf 138003205521456) (lf 12953575599) (lf 12953575599)) (lf 15906676933) (lf 9664225296))) (node (node (node (lf 2483134469) (lf 756690508969115664) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 85221278351368) (lf 125906229502117) (lf 125906229502117)) (node (lf 7315496973) (lf 9076680864566774104072) (lf 7315496973) (lf 7315496973)) (lf 16443547829)) (node (node (lf 42333143965709) (lf 8265006119719660945432) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780147877691534) (lf 1130533258372415502) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 135255768875116) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 1543675923) (lf 105563719991326) (lf 1543675923) (lf 1543675923)) (node (lf 101716973658265) (lf 16846340214) (lf 101716973658265) (lf 101716973658265)) (lf 6510338079) (lf 3473749)) (node (node (lf 48932092846103) (lf 8264952088618760306734) (lf 48932092846103) (lf 48932092846103)) (node (lf 140750441922744) (lf 972885282054144068) (lf 140750441922744) (lf 140750441922744)) (lf 6912794663) (lf 954849988058832926))) (node (node (node (lf 1006706695) (lf 954855489643642896) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 1130537656016338952) (lf 15503532199) (lf 15503532199)) (node (lf 909327) (lf 118756785979406) (lf 909327) (lf 909327)) (lf 17249001657)) (node (node (lf 95118293082253) (lf 7822131141761518780444) (lf 95118293082253) (lf 95118293082253)) (node (lf 1990835) (lf 1130512368053829652) (lf 1990835) (lf 1990835)) (node (lf 1777753) (lf 8707908145663846449220) (lf 1777753) (lf 1777753)) (lf 3522847)) (node (node (lf 99516071190675) (lf 918828893258481708) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 1130531060825522212) (lf 1564851) (lf 1564851)) (lf 140752589668568) (lf 3539297)) (node (node (lf 828746454143238280) (lf 918833285130944564) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115943859833552900) (lf 1130533262130511942) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 197919140249672) (lf 918841537910636588))) (node (node (node (lf 11208417415) (lf 7527136352371890192400) (lf 11208417415) (lf 11208417415)) (node (lf 1044928033423917192) (lf 882790748511567884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309215443) (lf 8560181044298291658772) (lf 16309215443) (lf 16309215443)) (lf 1108019664322756792)) (node (node (lf 3154255887) (lf 7896017197248293535772) (lf 3154255887) (lf 3154255887)) (node (lf 134702322458773) (lf 1130511268676403222) (lf 134702322458773) (lf 134702322458773)) (lf 14564384921) (lf 3178801)) (node (node (lf 7822122132367603810436) (lf 112161460944968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 972868789379727398) (lf 4094074925) (lf 4094074925)) (lf 8929278100447367282850) (lf 3187075)) (node (node (lf 990878240020267148) (lf 7896161332227578953792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899528773) (lf 1099005862830047336) (lf 4899528773) (lf 4899528773)) (lf 130307900154029) (lf 918841539252813888)))) (node (node (node (node (lf 1597575) (lf 1008922871206674499) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 138005084799003) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 127552476479496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7986913395)) (node (node (lf 756683911430455428) (lf 7527046284777389129752) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739076749) (lf 747682759824424974) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206597) (lf 108864805060676) (lf 134705007206597) (lf 134705007206597)) (lf 3350935)) (node (node (lf 1140973577) (lf 6420241643651337650206) (lf 1140973577) (lf 1140973577)) (node (lf 171527639564312) (lf 13288824902) (lf 171527639564312) (lf 171527639564312)) (lf 2056395) (lf 3342661)) (node (node (lf 14429642899) (lf 105564659515436) (lf 14429642899) (lf 14429642899)) (node (lf 12819226783) (lf 138004547862576) (lf 12819226783) (lf 12819226783)) (lf 15369543845) (lf 10200834072))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 882790748243132424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629957) (lf 9002902895471056437256) (lf 130306960629957) (lf 130306960629957)) (lf 2023543)) (node (node (lf 80999653353768227677749252) (lf 10201137176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664227982) (lf 698140415546802196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 891820483057057840) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522841)) (node (node (lf 14161207443) (lf 10603790366) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 1130494776941264932) (lf 12953526425) (lf 12953526425)) (lf 15101321431) (lf 3424599)) (node (node (lf 48932092846089) (lf 963865983540854830) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 1062957274601717828) (lf 614467) (lf 614467)) (lf 15638257831) (lf 107214062026798))) (node (node (node (lf 1543626759) (lf 6641602564839673528336) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335525) (lf 698139315498287116) (lf 101716168335525) (lf 101716168335525)) (node (lf 630801) (lf 82473304375316) (lf 630801) (lf 630801)) (lf 17248985321)) (node (node (lf 112710479093893) (lf 92369446305820) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 1130533258775068692) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 9076843028238220197958) (lf 53332287348809) (lf 53332287348809)) (lf 3309861)) (node (node (lf 117110136283283) (lf 864786797241565230) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 1130534359360454692) (lf 1466539) (lf 1466539)) (lf 106994141370981130044981282) (lf 3228009)) (node (node (lf 972878684850667656) (lf 112162266251316) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 954875284410613892) (lf 1130537660177088582) (lf 954875284410613892) (lf 954875284410613892)) (lf 1908965) (lf 864786796906020910))) (node (node (node (lf 40133852274697) (lf 963849490866438160) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485291) (lf 972862741059141644) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 135249997512726) (lf 1744981) (lf 1744981)) (lf 2056427)) (node (node (lf 96216999387275) (lf 7822284264148849655836) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 1130531059885998102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101272217) (lf 3195187)) (node (node (lf 7822230220957885309060) (lf 1008918477992099916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499757) (lf 1130533259983028262) (lf 499757) (lf 499757)) (lf 7047258181) (lf 3416479)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (node (lf 5973286983) (lf 1099009161364930670) (lf 5973286983) (lf 5973286983)) (lf 130307497500845) (lf 1008911876090257472)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1130481580922486792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772262603) (lf 891787497708060680) (lf 15772262603) (lf 15772262603)) (lf 9224480056519836713138)) (node (node (lf 1006739467) (lf 7895990173451506008088) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674252) (lf 1130511268139532302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117540287063797563540) (lf 140750642741316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178761)) (node (node (lf 3288473609) (lf 95668115193886) (lf 3288473609) (lf 3288473609)) (node (lf 1515701) (lf 16846094424) (lf 1515701) (lf 1515701)) (lf 15101305037) (lf 3342663)) (node (node (lf 14429642887) (lf 11543314476) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241712) (lf 1130511270958104632) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7986815079) (lf 918841536836894748))) (node (node (node (lf 13221568645) (lf 711647910793822224) (lf 13221568645) (lf 13221568645)) (node (lf 1324083581831888902) (lf 1130522262853320712) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 990904631520952460) (lf 8707908112678497615880) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023655)) (node (node (lf 95117487743115) (lf 116558433779736) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605713) (lf 1130493676355878932) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415303) (lf 8560181064089500958776) (lf 135804250415303) (lf 135804250415303)) (lf 3473693)) (node (node (lf 46731190509587) (lf 112160789856286) (lf 46731190509587) (lf 46731190509587)) (node (lf 516123) (lf 1130504672546062372) (lf 516123) (lf 516123)) (lf 1843297) (lf 3490139)) (node (node (lf 101715094462613) (lf 117659421818926) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 1130537660042870852) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 783720904101576748))) (node (node (node (lf 4765048839) (lf 94567664025616) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 738675560435449868) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510190665) (lf 108861583835156) (lf 6510190665) (lf 6510190665)) (lf 16443580601)) (node (node (lf 7526974222789667537028) (lf 11275567132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 1130538756333289492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287332377) (lf 3227943)) (node (node (lf 99516071190661) (lf 98967321378868) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056363) (lf 1130538757407031332) (lf 2056363) (lf 2056363)) (lf 1876163) (lf 3195245)) (node (node (lf 1286299) (lf 117659824472116) (lf 1286299) (lf 1286299)) (node (lf 1630279) (lf 1130533263338471512) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 11677491246))) (node (node (node (lf 9740205143286557491204) (lf 117657408552976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 1062934733606715404) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610133) (lf 8707745990788493377558) (lf 64327403610133) (lf 64327403610133)) (lf 208915800096828)) (node (node (lf 96217938911371) (lf 954848888547246108) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577405095) (lf 11007123492) (lf 16577405095) (lf 16577405095)) (lf 1827037) (lf 3359035)) (node (node (lf 10256777027746147745798) (lf 14362673238) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559197) (lf 1130537658029604902) (lf 12953559197) (lf 12953559197)) (lf 7315693605) (lf 3539325)) (node (node (lf 855771350710796430) (lf 963886874261880904) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933166964745) (lf 7231790284410349322248) (lf 48933166964745) (lf 48933166964745)) (lf 16040911023) (lf 112155286896675))))))
set_option maxRecDepth 524288 in
private def p23165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36d601a8db49bef16ec69444358b1e10d267dc39319f537d616981729be710842214d6584160a9c6b24df1807e0c3a6f7c0351a9a34446da4d639ac6172a6cbc5271b2d36862df8da08e571ddc3954db5876615dc6da4ded9a0a0e726f4c3b51bd112660398d1e891f126424743cd87660f326f5c20b04890446088807c9bd312bc1f14dbb841636ea6f3c5a31b89028e051851a9bcb15dc2ce85c89bc715d46c9475b8d4e1d6c2e44dd98eb61a9a0e3c1c71bb11a9635282c10e861bd26f0c52309411d7e3b8875e9bbf0a2c2be84311b9d377636d82c09bb7043415182c0839307246ecc03b0131375e2c48dc98926372237fc7810dfe0d0a6eac5db0add37161058dc49ba7190418644a7837a0262251c4a30a02129a6e8c64109950f6e1dd83da8ddf14940f746db8dde1b6a357c76f0d5d10d61dd84349b9f177c2f44dbf85d605c22d9c12f02fd159e2b38569004116ae1da8db11b8e36fc38e4439877a161c21ac04508760f621f5c439086a146a041c3bd0b660faa040c0550b5500060408001010537361d9802b079937261dd8dc89b971aec363476b85020d8a388c76b0e2116b610585ad0489372602483da9b8f082c2d782449ad7082c0d58d6b0101371615282429b870a8c0864dc18082039a2d5c3b50b5612b41f14dbf8e861b8a6dec5730b9536ee1538242899b0ecc2c0847b0799132e2658509099936e60398d269b6f11a42644db588fa0f326d9c5930922356234ec3bb0d3936c62d584b307c536be6c980550eb201fc6d6c7430d490c3e0e2806301310c36186834f061d36ae01c812101c1353e1048d4e9b4f082c6d34da9800e06826d3c5a300b609121f2c3bd07c91ace3b286b287d301b41f442fb845205ac17bc2fb068e0bda6d2c18b0a7613226d1c15d0a4a12826d0c4bf07c926261b683771311367e342898098c3318462d81b3192531860d881b718c1367610880430465366e1c4852f0d693666099816c9b2f00640628cee9b2b1dec373c7670dcd364e2d085ca9b2309dc1554d8f8b2e08ea247c48f0a35363605080dc9b170e4c1834d89826606826c3c6870a9d1d6e381875a843f0824017828d043d36160998172866b0cd46c1c6890139360605081069aff028408140e1814203822a8c3350139153e2a884ff0a9d07ce0ef81f29afb14e42a44d7b83ca077c06f4d7988d6187a3b4c7710ed135de050810485c30b840b64d75842a09ec0104d73871e0ea26b8c2c706c535be024816e9adb084c2de856e9ad7091425ec10b0d3d11d609b84bd08e935a603081289acf01f4369c6d30ed71dc435047578eae1bce3b586f29acb17241218d6382161d4a377c76f0ddd358600980190209357e20983f9147935765d382d715b9356e241876d8ef21cb63b6872c9ab30eec01f83da8c3b15bc33a861d0a35355e1b583a087970ecc1e547198ede1c626aac209043d354e03180949aa30ecc2bb84050795353e16b8579006608826a6c5770812172a073c13302dd038e071800901cd1c361ca870c8d6b1ad42a04d4b83ba0e2c07981fc9a730e1c69c4d4986ee179c33f46b5874612e63a5874d0e15080e0f08202876312e40f4c6990d9105de0ed854108fe07a20b8c171001605da1d7c211007a16541748263047102761d88345075d026e04e800701351a4e02483d68d230014349869087db01c41f644c38eda1ad21f6c3bd098616fc1f64d478b120f5224bc0550236125c6454d2d8af2087a642c3bd1a59125e08d8053009a349c64243eb897e0faa246c48d092e146a6a2c59d0b99350e16783629a83148c2214d3f8c6219ba69ec2c7061134ee02481729a730db41d143e7877a0f9a69bc3bb0422012c01044378b1e10dc1ea4ab39a6a172a558cab31562146a69acd310ea934ce2cb804b07b11c563a187149a631dc436943e789820f9a697c5b51a5134b626083ea8db304cc02382ef02e51a5e34b86d8814f07940534d2b877a0f9a694c3bd07d1349e1de8d268d8b343c54c416782ce1b12693c5c307d134961c281f082cf1e043a2415582ce0554010416182a205840104d2384f20ad20f8c52503e134861de83ec9a3f0ef42e183ec9a2f077c68b47138e261aae3b586aa8d5b1d9435647618ed61d8268ec51f087d346e3b887108e671e043994d198d761d1a372c7770dc91cde39987810ee51a6634c87369a2f149c1bf81f29a2b1c543a186d68d83149c36046fb8df61db435e4d138b96344638887710ea9343e0f081e50209343613c82b09a170e9c3be4d0982d60f4c253432b8656338a10bc215042e0d8a683c279053d341638386bb8eee1aea1cfccf5073d340e1118381053134061df83c10a3533fe23384b899fb04ec31084a099f70b1c67cc27907020d8a67bc1db03d133d63ba870699e70e0c0ad83a499e303cc41f4cef83e607bc1c181728ea30c940eb470d83c20624101469d8b260f6a085c76f0db50426084801102151a3e34e870c8aaf1a3c3a885568dd71d9c3754ced82660082102c1e1040933ae23484a08eeb1ddc3ba4ce98e0a339e3c086c48d9b1d343664ce581520a7a671c37b07511b060ef80db070a07ca34dc38706d6076c15c83a3015a1c2c0f583a78d361b020f8c1df02ba07c21d2c1df03e10cee1d3833b074933860ed836b03d1337e0ee852f071207ea66ec41f0879336e2f1835d0a35) (q (ReplayFast.packedGroup 6 0x9d278dc72d090d3c661288d8a9e2f17cc2f6856e9c870e347214f1589e2361a789c3730c4a19f2779c385019e07b40a68159010a02446ba8ef29e1f032c7874f1189ee361a787c0bf00413c3616382f49e17142c2214cf599ea19f2784c421088610fc783c58f07b51be637c877c9e0b09341834f0399ea19fa780c4a10a22110a77fc16309413bf62c983d89df714841d24ef5870a3bd277cc46d02713bde36187309deb14847664ef3819e07b414f829902b2164411c4ef186f2179433f4eef82b60bd2776c22305e53bae31082f49dcf1a247734cdb866e336a774c16305e93b9e19b809c9dcb01840864ee38bea034c14f4ee1871a0c8c1d443ab871a0c8c1d54ed3872e3b4a76fc5bf07c93b760a08cf69db70d5c14d4ed982d20e9276bc72d09053b561c783ac9d9f14dc7674ed189e23b42769c0fd19dd3b4628e854a9d9f13942a54ecd819e07ca671c38d0632338a765c247055d3b2629081f29d8f01c46954ec5871a0c841d54ec38b0a39fa6c4c1bd1b11208641280f310413b06027811500f100d60d880350da60002729c133038201047294ebf806e3a2c68a84cc99db01a46764ebd9cfe046c6b34ebb8052046c6b38ea2892f01fc24b80009d73168c6fa4eb780fa36b43ac8d929d6b01b46fb4eb3825a2132712c4811c493ac601587649c9701ac7254eaf8b46172a756c69f1d57042c6f54e65804e102c7324e978b2e3a5a223c585088d3aa629d82049cc3165c0258e609d4f1cd425a4ea5808a0f5a751c5791cfd3a862cb804b07b93a7e715807c9d3b168420080291d3715e474a4e2b9b5a38aa559c5790b3a2acc73f475b8eb60446012804f02213a662608d1e9d2f012c1ed4e958eb601f2705c0491c1536ee2d48dba9d170b647454e9380e234ba748c4271d1f16141e54e8d8b6a0fa2745c583044138062c28e008bc7107c2f14e89858e0c2a743c07d097a090a742c5c304a93a0e03280989aa70fe42e441c5838a354a740c42d12dd344e68983ca9cff00bc1438d54806b00d416b82209cfb00f4133830e9cf7016c6f54e798982382273bc72d0e7139d62ca82389a6b34d42e64e69806e0fcc73482209ce70b1c1c9830a8eaf0b043ab85cc9ce30e046834e6f81a61102736c185027139ae6fb860c9cd334c43aa8d929ccf00dc2c28e6505ae1c5c34b82209ccb11f41e64e6395661cea730c255047233ec11b4e5f8b2e08e272ec877104e05ec41f4e5b8b2e08da119c03d046539662bc8ab29caf34c472ac7550b8d394e24a81729ca3056c727c3830a4e0e926fac5790b95111e01b83cd044211dc6fa44418882140c2234e4d8bea1832725c2ad0eed37fe6ff8d649c930e541854e478eaa346c22b8d509bd301746f44e4588ce3902721c321075139062a086f70e8d34ee0998d3a9c7f0b1c1784e3d8b820952140c2810add38ee1c883ac9c7318c424e47138afa027c018828b01721c4c1e54e378d76338271ac34903e538ce38086b89c630e3c1d545cf8b9e379a717cd1b1c5b1d542e64e2b8eb217322e7c10b0b9d353668d87551a9938a60ab81389c4f15d42e54d6580623592712c58107992246448897302f6244a711c261013138861a283109c3f00fc70ec58907b1386e285854c9c33042c1054e1786fe0e9270ac39103fd384e16681389907320c6244e1186520c32707c3d907ae164c25045cf8ea617362e785530b99383629c8200990738246414e0b89361a72704c0671a55381e22c88509c0b10840534e03968a2d1c28d4e01885a0f2a6ffcd111b6137f66d88577006a1d5468d83cc9bcf01646f34db58b46090a6d8c5770b9136be2dd8d209acb10b46a84c83889a320a696c58f07b1342605e802099df14e41024cdb8d1602723c0c52103dd1dde2de82548ee315dc6c946ad8d5a00123b7c5b51a411d9e0308d288ecb10046d7474d83be33ba3a5c5a31ac91d0e2d185cc8e8319dc66d473f809e379a2d5c05f0b551cf61da8db085c304d4170473b841234b21e7c5231a1107f60ee81fc843b082410e421b8412086a110c209044107ae0ed81ea83cf076c0f343c787660f1a1e4c3b3079108fe1d983ce83f707740fd41f983ba07e2105c20b047d0f8e1da83e28487082c121424184160902387c4091b691b3e38786ce8d871c3c36146b78e1e1ada37cc74d0df11c9e3a6874a8e071d3439346a78e061a9a38ec7430e391c963b387248e431d9c39046f78eee1bda1a1c77706851c063c087008d2b1d9434a42c58ee20b12354c7710d511a363b7868c89fb1d0427e47398e7a13f2380c73909f91be639f84fc8def1cec27e43438e020d0a162c6f705891a5637c82c4800b1a54002468d8d1a0012377c1df0ddd371e02f8dc681030ffc04043e9877a0fa26c7c2111b1d35e633a8d78843f15fc10f4475878211d26a5c5351a951a4e1dd869287cf01c41f34437877610da6a3c3bb1a8d32160388c848273078c09c461f8cea187a12ac21304a910961df842483db077c0f641ef83be07ba0fac1df03e908ee108823a8473084411c4235842208d211bc211046d0f5e1dd83d687bb0eec1ee45e38cee178a119c211046508060f08200840f078410341ff83c207fa6fdc3790cf90f661dd83d887ab0eec1ea4d33877634ca6fcc35706a20c226f7c18100410a862048dee848b168c1058d6304890a7614e83490541) (ReplayFast.packedGroup 6 0x2fac20687568aaf07940f18d3700aa177c2d3855717a1177e2ab8a728b4f0a2c16086f10ebe377c5d585578b860fa212fc0230a32143c283851514fe297c5aa811b04be0b0437886f50ebe36b46ef8b4100922af411a807900aa155a11ac1b1034a2cf417e8ae2810708d40418afe8b4b14bc7a1455787d2380a12fc59b0b8616dc5a28b4d00aa15cc2008e948107020c11a8b2914fe087c36a86f3055207940f0810d151d020e3b1834b06ba0a7c3d18235165229fc283850f0a3214543a0802314be28642bf8d550da2042c4c2808314c6014c6dd40838bbe297c2bf80231aaa34c43aa86d71b5a1b443578209001a003c5a88a7b0b6e097c5358b9514de0ecc04185570c2a3752041c5a50b4e2a2453980831d1a29dc52a81b71d812e565358a5f06960d640248a5705e20b5c4c94b518b3a17242068401082a29bc5398a7700923a6468f8a5714b212a42d9c051034a16ca4c2c34b06ba0a7c0f281e116a2251a3b1ca5b0a0e14643d1803f088a0d2c1ae829f046a2ca42ef8a7f0ec615fc10f86d50ec23db42f442a98552044c1604763807e07940f08b41086226144a782a9011a040c5494451821a2ac211ac235165108fe2db8254846b141c28c81e503c634dc22287a3008e00f4011834b06ba0a7c11f876314de286452b857d08a2298c12a859b0b6e08d453d476385161d8c21889a48ec70a2c51b876316ce09542e185b717562ecc200894c8ec70a9c4a3423f808e00f40f281e31a6e008c1148b95051608fc51b8ac902361d8c5b386db854e16a402982c10db6090a3b1c1e503c634dc12b825b173a2ecc0d8859d0ec636f46ec84968ec70d4c1ac8401082a2eac5d78d1f0b86321425f830a847f0a2c0ef84310afa377c4c288e3131a1d8c1538715079608fc0a48ac11442096c2068ad4972b011c01e81e503c634dc0118a6f1432295c2be845114c6096c53d859d046911460f281e1054e16a402982430dba1b8c68d8dad1cca29dc0868a5508a23b0453981a507ce29625a8c2a9021a295253fcb511ed229fa5a8c28705162d42522ca4505520a945bc4a458a32143c2838515152e0a9c55847cf83ca078408647a386960d7414f851903c6141c0f281e1148a2e545338dc516720a343e784450776008410985690f462d8c694821f17121b442d7805f0216090c151810d01e62a623e7cb39051a078c0f287cf08622e141dd80210ac20f626e2ca67172a0d2c1ae829f0a32078c28381e5042234dc5568021088a2e141de84311712200c1f983f51722099c5174bb796ce0a9454e4aad83c607945db4a45948a14640f1850703ca2ab4144828b14be084469b8021088a29bc1de8a731eda2f9e1f78802979b07940f0810d1a1e0a8c0878e86976f08dc108855f00412ab61a5835d053e291455685070a3211147b687ce96eb0e241d047cf83c607943e687cf00411f2e0f181e516ea00843e784530f952dd63e684530f912ab60f281e3077600842b085190a0e2dd2522c34b06ba0a7c7b5851903c6141c0f28a45004215845568bb716eb110c1ec4aad96ea08445a88a7f0ad23b0c368810b155a34a45e64aad83ca07842d7805f155929161a5835d053e3dac5ba8a7f03ca07841dd83bd176e2f3401885af00be29145a882870b0a35546e286d0948b2dd41de8bcd00be16bc1dd8bb70062157c0f281e1046e3dbc5f38267148a046c1fa807d0d3e37160858aad9b8a090c6e18aac9edf2dd41de8bcd07762edc2bb8f6f0e2a35927b7c5af0eb2354a7b5c51903c6141c0f2821300420eec1de855f088a3dac53f8bb7179a00c47b78b51046e096412d8a4517ce046c2068f7380aa16847b8c5771d293dbe1dd8bb7050e10b43e74f6b8a0e14641dd84451ed6141c28c83bb088a0a243e78f6d885e10ac5374f6b8abe0ef41dd8f6b05161f3c2188b41175608dc12c825b146e2ecc20087ca9ed7078c0ef8a6f14e6297c2be823704ae096412d8a6b143229ec015840d00aa16842e487550eb2346c6d683cd00fe11dc0d181b102de295a7b4c28914bd3d9e0f281e31a6e29bc2ce8213046a00841de855f14e608dc1f9845104b2172452a8a190eb200ac02a8dad00fa37f60878d0e846b07940f18d3714de008c01e80471432295c2068dfd0b9212043ac8a851b5a16547b281b114d6095c11a4f6583ca07840008ec1021e041452a4f6382f607e2730c5c300e6398211ac2e904693d8605a81ea9ebf091c1928272865f058c19781d49ebb17fc6944f5b8bd617c42b74f598a7619040ce84c89eaf085410982ae9eab06540cd80209ea70bbc15b4f51872a14ec0ce82029e9f0e540c481fe9e9b14ec0c582009e9714ec0c582029e930e540cc81fe9e8f035c0fa4f458a22142c2644f4383fa059e0b385409e5313a47944f4186ea02b40f54f3f8a5e24ba79ec3ef080e308a79dc24d06193ce605480e902513cde2858443087e01247834f358c4a1a043b68f3388ce13542434f2d86d20ae47964f31812204b215bc59504750ace15b835105653cbe0ae86ee8d9b0e0c3664f2d84ee0a4a795c24706193ca60ae849e9e4f14846794f1b81a207ba16fc62505bd3bae78d87788d9b056c0f6438f82763baa195c38f06550aae36682aa8ddb164411a46cd8d9a1bb2792c68301393b3e28e8ece9e47034468b4f218bce1a0278fc5950cdd3c7604883390bba))) (q (ReplayFast.packedGroup 6 0x35945764b3d804a125c088807d0346014c02884c115ce18545464afb804a0a1c7518ebb0daa1b5c02780510de636b416084970546068c26087cf15192b6e08f8a7715b62bec52f80291c563d9403e81a300a22cf257dcadb077a078c0f282110b2234dc0108a6f0046011c52b8afb1eca04f40d18b3d8982296257dc6a11b5a346c3ac8e251bca36c45428a830b3e168c2f08a8914c6186c6b64adb83c607945398a7f0b42015469b8a6f00563dc253fca5f14e6294602a8e9c949b01f402a8b16946728ec510c44b1491253e02f874a837f12fc69041ad9612078c0f281bf035a286451b8d37129e289a0d6cb09144229bc2e6811b004a1d646d6849700fa06dc0d68053173a2bb417e8b6694432c240f181df03ca34dc5108a5f0af200a42e687550eb234c46d682211eca0b4c0d181ad0366296452b8a2b80923662510c94f023607940f18d371c56009424b807d036e06b40298b3d15c60bf459a494f9a6a3a8a2e5c11f000106fe0df8b0885d701541f141bf9c56172c4a78e2f005615dc38783cd099a11dc58681bf0236125c03e81a305d6014c0ef8b7d1b7e2b02175ca21037f077c52b8a8505d605c40d181bf00fe014452c4a2183be125c0d181ad14420bf40b882eb15f5288617e8ab68b97253c50c8a330b96167c2d18a5105fe28aa2e5c0310aee078c0ef85cb05421d545108d1b1a620f342668ec308ee293451382eb008e05d24a7c57703c6077c53f85cb05421d543ac8d1b1a6236b44a78a19144200c476183cd099a289c23b8a4d008e0bbc0ba4a7f9c5a168c2d081e303ca346c698870f0b9a1d646d6894f143228ec5158a211d86084c5138047077a00824a7c02b036e125c7b248978bc235b2260c1e303c213040d047a38aee15e45c2804b16711d6e2cf85ca8e2701542b3c1b700fd12060f181e50acd10c62188b8888fb112c5c44431889a2a62041c0831611097e08e842d10b5020e0418b24827b01440d2807881071e8c1a5835d053e020c09e84810e261454283803f0076127c28c844504be0a2c44b8431134211f4568875b1bee2b3223ec47d1639225e28a8507007e00ec24f828b175e3db408e89991342216c270808b112d238e04f811301711d6e28c850707860fc422289988e2704f4511448186960d7414f87a3010604f4511825f007e2c4c2838519007e111401d803d051610c424087128e8316f47ae82548e2710c42838519088a0d2c1ac8df713322b341f98ad50cba0be438944819bee2664240865f962e0fcc59045a7929e023408e885a890300fc01e803b0cba077c471834b0a0e0d6428a82f9094a26340a489a084bf008c28c8507143200fc01e803b088a29bc53f8a5f090229ec12f8f6d0cba295c53785070a2a29dc24f847d1341097e52b8a5f14de0d2c28383590a2a2a1417c84a504bd12062be873b1a621d546fb8a7307e6364a09ec13d14b5082602a81e503c204341568a630b5e2f3209ec0830f46008c1a5835d053e046c240865f00aa04f41048aa90f9e0a8c1568b710b5e090c5e686dd07ea34c45d9821f00962d32104c0550ae6100475b413d80aa0ed408d828b0046027c3a085a71766012c0248b4d15aa082410f86d10daa1b5c34686ab1b5a02dc09e80788b4f046c1fa85a68e8315cc20085a10eb5197e0118df702360a2c5e4865f0d421b7437882c105461d040248acd0f9e2a846f38ec116d606940d88af10ec70bf45d047418a32141c2228bab086210344cc465f8ae614640f1850f0a0e14540f28d1b1a62087c7018d37175610c420683ca8aaf2ecc5b380530b462f32240c0830f46008c2ab857f090201541fd8ebc8903146428384430cbe046c145807506960d7414f8481024e3ad45ea86070cf22f6a32fc57f1cfe1b54355811b0516008c21780b900063af408d828b00ea0d2c1ae829f0a32141c221885b024e3ad432e864587f610445e245578106046c14587a300460d2c1ae829f0a32078c28381e50aae1d0432f8d37008e08a413284450e261d8c2188b9d16ce2b240d8805300f21a7c08585ad0c8a2f023b1c1df11c6263428385150ec605244d089858cba127a3b1cac90cba26642058ad08e27141c28c844503be14542528f6d131a238c4d0862502922b6a32fc07504d6197c3898b588ebf1c4403e474185160d2c1ae829f0a32141c221842f129d1c4e33c860716c1155e04185570c2b07940f085df855a04322abc11b051601d42ab45a788621c4a2abc34b06ba0a7c28c85070886049c240c42f10b5097e24082dd131d020e1ae835301060ad415187a306960a7c0f281e104be169c01185570bbe286401f803d14de29fc52f857d0582355469886f08bbf0a2c16086f10ebe34c46ef821f0bbe012c01f8a268bbf28dc01e8b408aaf14642838a8314920a2c01f8445177610c44a7808d10b5097e1ae835301060ac415a82a30f46008c2ab8a7f04be15fc6aa86d50de60b041ae83531bfa0ad22abc35d06a6020c15882b50f460d2c14f851903c6141c0f281e11a6e11142ab85a7821e04122abc04703ca078c69b82a30046155c2d386150bbe0a2c16086f10dea1d7c6d68ddf00f22b240d281b10d5f2bb417e8b9c8bbf29bc1fa85de8c2b07940f18d3700fa1a843518d1b0de60b041458a6f14ae15f47328e2514ee2a147b3865d14f5169e1518a8317760a2c218894f04b6) (q (ReplayFast.packedGroup 6 0x2d442c455583c607942aa802085f3078c0f2803f00420be42aac7c9050e2bfa17cc34b06b20fe41fb8f07169a2f742488493050e2fbc56a82f905ba1f02154c35d06a6289a10dc3df14c6297c10d8a7b0c06114210dc5af00be07940f083f91d721d4c0858dc3048502de1a580bb1612020c28783530a0e0eec05b8a6f14c6297c1f7805f0b5e00dc2258a830c06181453d8db10eaa1d4c68d8d310216354439d8243057211541d6854d0ff102de1a5835d01760a6428c8507077610fc0078b090f9602dc104c287168106b62268a54817707940f18d370a32141c21f821100f200f401080ab14b607940f18211007a008469b8b13016f10b45f340ab877a2c5a03dc2d9129101e605582a900f22c240d68ad100f6020c22980b70aaa10b4539820908a102de03c80ab0552114c584811f035a2b4403d80830a320d740f1850f06a6141c28a81e503c20eec69b860308a216047018bd1050e02ec22786f10dea2a843548d311b5a043410d807d0b960ac40018213016e00840a080491599160628c850f0a0e14540f281e100aa112c2268b5515620a1c086807d05461a92228c58114e50aa60f181e513f634dc50e40b98d5202e203cc07901572b4451d8a211612020c0d68ad10c0601ea03cc083161206b4568807b0a32078c28785070a2a079408f80ab07f6101c3228a731756375c69b8acd1c060a1c03c80bb0c062f4205dc1e503c20aa41608dc3154101e601286f10dea1aa46988dad017202ec10d8003028201e2055cb09035a2b4403d80ab08a229ca2c0c44b15050826226820914a91146041844b15f502ae58481ad15a201ec041802508a228dc05585559756180c09f40ab815611441a5835d04320a644a6899907760d2c1ae821905322c2408f81e303ca1554010812d0f0915561a5835d04320a645848025023e2b440ef804907a62164470899b024e1554566814302920004369821a8aab00940f281e100aa3af403e85530d4234c410d810d179a05241238ac088a32c240d68ad100f6020c28c850f0a0e14542288e0308961552228c0ab004a2c2408f8083035a2b4403d851903c6141c0f28d37087e16044b7825b16d6014c03e86a10d3e1aa408588e31b7611422abcbbb0aae2a722c0c05503ca078c69b80ab004a2c2408f81ad15a201ec041807d08961a8435186a90de6238c2c0845184b611422c0c5190a0e10fc58481e503c221346ed81268aaf392c5b344518c0614641ae850f06a6141c28a81e503c20ac4228413f88962eea055c6910d3e042c3508b09050e009404181ad15a201ec388813f089602ac2aac60316a902ae22583b51a360a0c012851903c6077c28785070a2a079469b843f0c062eec1e585530aaa16045fb844d0aae2ac456c8bcd16f2096c055413f9a360a1c141851903c6077c28381e5168a34dc21f8bab0c060ecc1e58bd10aaa16046dd8bd516d6155c12d8acd01572364055813e8e232c2408f81ad15a201ec28c81e30a0e079402a805316d62d1469b825b087e3aca348cb09050e0a0c08f81ad15a201ec348805500a601445b58b4515e2096c55682fd008e2e8456681b100011a4658483c9804a047c03e407b8a32078c0ef850703ca29ec5208bc9004a047c1fd83b500aa2cf403d8287169a084469b843f176623f43ff8803015600840238ad5027e1a8403e413f9a361a4409f83c880f729ec5208bc9023e2cf402a83fb004a14640f181df0a0e07945a48b4d042234dc21f8bb311fa26644018021008e08b456a89cf0282052403d871107912d2659e805507f600940f281e1089601f475e8beb0d42154c35488e315522f3408682ad16e12cf602a83fb004a078c0f281e1085a2ecc69b8b4d050e01f435186f3089a376c5544ad1835a34bc5904a37880e28dc7614ac595a206dc5624afb8c062a0a571c07d097a36ea56dc603010529262038bba946f345470041cb83c6077c02382e7039605b2513c2b10f9d2876012802b14dd286658983f5162d27ee014802514bd155e0238f52835b020c2ab85e1035a2c241ae81e3069607944fd858f1a6e0a6451b8a19144e0a1c0178ea307f21b5451d86ab1d6a287447184270bf128de20981ac8aaf06b40f181e50aae34dc4fdc413080a28da2abc1ad161207940f084131432292451382871d46047436a86f305520b0450e82a3025a040a0dfceb5024d06b65848a23035a020c0f281e1023e2b6c01281bf0aae27ec2d0805514a2112c2268b5515262f3408682ad166927ee2e285190a1e141c28a8e031d762acc029804f00a22f445b58aa115e2392c17e82748bbf2eac5288b408aaf00942e2851903c6141c0f281e11a6e10fc4fd8bab089611345dd8a9d0bbe155a4fdc211004a078c0ef81e51aca10b46ff8717100625bc47e85a10d4e00841148497008e273c0a08acc837f288c0418b09035a2b6c012851903c6077c283851503ca0ef40df8ae31692084469b8021175e10fc0238d65085a127c568871711fa27ec0a186a7092d2b8e75d8ab300a6013c5f08b6f0c2a2a920dfc083161206b45118adb023e2bec57f80831612288c0d68adb167a047c57d83bd03c607941088d370042011c0df8bbb1592351401287550eb2346c6d68497027a068c2608ae2837f06fc3aa8d1b1ac906fe6f28db10b36167c0df8bf8967b047c7158b3c95c7078c0f28ae31a6e) (ReplayFast.packedGroup 6 0x2eec2bb8d5288fb2c94011802b00520f7c225813f8a32077c28785070a2a0794701813f17550f7e0ef81e5177604fc5aa420983be079454e813f152506b601181ac822304440e5c47d173106b60158029170a2ce409fc43b052e0392088c20900e62ca40298b2503be07946dd874b02961b8c2bb82831b5a01f401180e5087604fa039c03100e6044403581ad039608265b5844b16f1072e018811100d606b403981cb041201a402680ab0b460f7c0128a6714e629643548a83129e35ac2ba8a6b0c922a121efc031009a168c0558ead00f90826018804d01562e4453d8b7117d6009457141ad964a1784018811100d201ac039804d015616ac10481ad07be0a8c1fd80ab00620134039811100d601a40d688d714f6298c35485a11b6a186c0858a850ea6389a46bc031009a02ac012807d0d3e042c018811100d601345908db516050826018811100d601cc00a8017015601d459281df1eb615bc2c885f3039609bc10488d7129a02d44b745ab8b7216ac5e48a7316d62bc4012841311c116ae354802511c60fec5b88af50b562fc2471c4011d3d1aa653d8a5914c62a2420085aa87bf044403a81e10d5106b65e48a73004a104c74f411180e606b45e48aa114e6104c7158110835b0f7c47180250359238e0188401009a02ac74f48d98aee0f2a1efc44d1551097e12882ae83970fec2098bc880e702ac0188075164a01cc03681cb04de049c1ef825e897b2dc45bc8de516cd072e03a803100e62364139806d00e2013405588e3097a104c53d8af516e215a401284111c322f7434f81cb027a2b5225ec06d00e6013447e8a7b15522dc42b484bc91fb01b40388073009a23f454b8a8d14aa0094470c8e100f923f603988fd0d3e042c6f38b0291fb044452d48e3806201b4039807116c62a645c88a6715d2104c08888e18d3e042c6d348d9806201b40558075024e097c018806d164a049c1ef4831808620c2431c19103a521460de80929063164414b82369047343c3ffc12100611fe600380390061020e0f181e501051f3e03085818b022a623e5c03100c2019c21847bf8cd20bd225ec111097a082a3c5c1e303ca084c03980208f0b161401b87719ace35523b3c2e709411d0627683e48e2b104c2d18e9a8e23113458b470980da1f3a37ac06b02191b4e1bc867e8d5b352c355cce907411aa609681088cbf256407989128aaf16042ab45cb80e63a122d3c6e70e111606227844d17a1155e28c850f0a0e1454558844b1541114626d817b15e50f7e30280ab06960d4c1ef885116620eb4342884887bf181428785070a99097e0f088390a320d7428783530a0e145415a884501e62a645588a45089601cc550420994fe29ea0bac2a5128d052e1538ddd1b75044e356814a815700c45848a5b0226046c54780611445020e2af8561004101e61f987708063146428380790156084c2e5843f16120d740f1834b03be0d640f28a5b023a020c130825d04b20a6401883bd004200ec046808f05e216040ba840504122b2441888230282215a0bacbb3169a0a1c12f403182ea2ecc5a68bc9085a00c414385851aaa0fbc68a83ca82eb146428785070a2a08f40ba8d651bfe1c5c2d086971d46380a0bacbab1682168472c8ea2810701e405582130b96020c2288175047b0fe42028baa82eb114405581750bf601e410985cb047a0f7c5d5844d0aad0f7e0f281e30156084c1ef8021161205d47258a5b023a146428380790b9610fc21681290f150f7e2288b09010602ac03c82130b9605d47258a5b06ba0d2c01e829907be359438b86971d462a4c2268b4488a302ac3a0817487bf00f4104894c8107020c05585190a0e01e410985cb087e05d43018e4b1612296c1ae81e3069607945d9842d07be0ef4010803d05322d3414385a687bf2aa42268bc882eb01e405582130b96078c0ef86a907be097412c845114be29ec5418a6f14d600dc2bc84051bca1d5468d8d31079a08846a7847705a6295c01d817488a32c2403c80ab07be096469384510d5602ea228c51900f202ac28382130b9610fc35483df06960d7412c82991a4e11421efc0790156084c0f181e507be00f401083bd0d490f7e584807901561aa41ef82130b960d741a582991a4e1464283843f08a3114409f842d0cbe266209fc13f17550f7e14183df007a2ab21efc3df1a4e02ea1efc3df08a21aae143844b16a908261048a6e8d530d741a980ab0b6e01e41308255056a1d9c352cb170d23112c59445af828a3cd210dc143157502de598839b161902ae05582a9015602dc75a8b168177146428785070a2a29cc1438e02815702dc05d80791612020c2d780ab148a180c10d802f050e15a475186d50dae1aac38a86911aca2eda348c58f007e0f6421388e3154200fc2aa456995520a945b8421b966a0a9454940ab961216bc1a9835d055e02dc1a580bb053202ac2b487bf050e34a45a240ab961216bc08e835306ba0abc05b807903c60794055821b0041172e0f181e5077600fc01045af86a60d7415780b700f22c245398a6314aa0464152821b0aab1204694421b8a32141c01f843f04360be6431845310c1086e046895908a6256a05bc0b7089a2a3a05bc0b706960d7405d829900f22c2404185190a0e086c1548adb05f210fc2aa83f907de2eca2aac11d03be15542c0808d1d022c4a2c0c873106a)))) (q (q (ReplayFast.packedGroup 6 0xd4c0908261056a095200acb250c0618240008007002a00d4071804d0f9e28ba026c35d06a60ac45198061148a0d2c1a98087075a19a405b8956806b077c0f280dd0bea037a00acb250c060d4c28c800106ba141c0558a2300c2019415780150f9610fc5228d6905f1005600a8007002e0d6428a8db31a5a01cc7ad4001964a0d6428a8001006a013c0288645009a084c2db8a19077634b47838f5b092201ce328861e809b2c940008603009e01443228b25009e0144039835d06a60ac4584800100ea286421a8dd7006202ac0268103024e01a409f86e31b5a0444012802714ad04fe6dd83fb16d504461fd8acd027a2bc2081c1e10212155a039c3fb17a1014601a80010a1e14541de85b50f160144018807107ca01cc264835306b2194c183407386a60d6425f831080a300047468b250002180c0278b25086a2924203844f1539013e0288b1702062c2401a8001164a0ef43c584390366013c687810f02222c4c1de878b03ca078c010821100e6077c015807d0d421a8c68d86f3179a1c242a982a30796109c0728283058101ce0398b66809f0ef401a878b027e014c0278a96827f0ef401a878b161207940f181b3004208440818001164a10e4301813e80e7077c0f28b35035a01cc3c241b3820600045928439077a00d43c58b0903be0794026807100da047c3018a45027e20c414b826501ca109c0d9802b00fa1a8434f8d1b02160f2c2a98243152e113c5bc41b395da2d9c5dd8b9d0b5235aa09fc11f027e077c0f28b55177600a43c2807d05061a840728d1b1d2104fe0ef81e5027e0a0c0728427035a36ec3718dad00fa113c0158a9c835b2cd45b380290ebe3a3a09fc14b166a1e145b341038062005c0558b09006a2c94000807506ba0d4c081878b00da0abc09388610c062912081c031009a02ac0288b0900022c94539802500fa1a7c0858603009a2f446dd8b6b01c701ac2ab405180a21a42039c4270c9100d601a86a500a300043018b24806b001c69780018002104c59040238422010c0104001964200d403980230206001c0228041008604fc0d680e30c2a06cc2bb85cd000e1d543ac8d1b1a6236b41e6807d000201440d181cb156e0bf42608ac48397082411a41b396822b242bc8bbb0b3a17243aa87591a6236b46a7813d0d5d038e0038045035a010c02083bd164a038c5a08ac9153a15e4027807d0d4236b469887590442172416e859f0b3a2ef45e081b31775038e00381ad008601041de8075164a077c1738d51084e04ac071828307be1a846d68d310eb21cec6f28db1157a167c71281ca87bf01f40278a8e85cf1c5c68d86a70eaa01f46d8804f00a2167c5468305156908260a2822083972d545ae8b590367178430d858d1ad906b60f0810f023e045c6bb8a98827f040c003813f021e047c08b86c4827f01cc0818041000e008c01a813f00fa0004029805103462b0457384c103662dba09fc0730206010c0208045001a008c01a8dad0eb204fc0d680530e2906b66d687590d42346c1de8b2516ce12f456085e10b7638946d88b7d0b3e16345c0861b0add04fe5a08b350aee3aba081c023006a0ef40398b2503c607943c58103084e10ec0e5813f035a01f4350869f1a36042c1ef8d5116822d9c108873f004201b410441ad83c6079402680530042084459a413f80e6008c08181cb006a0ef43c581ad027d072e59281df03ca043c08f80dd039634541ef41ad964a10ec21386a11b5a346c3ac8d511d722d9a081c035077a1e2c011807303be07940728d7b0506043c081873b0dae36b409fc07d0223014c58141039af6043c59281e503be039414b83bd0f162ce459a80530b4601f434f8dad02161d6439f8db51b620442011c035077a01cc03a8b2503be0794011802b0052009c0d6878b023e040c21d80e505060a5c59a85cf0eae044610482a30e11040e5a08ac90b2220c414b823b05ce09ca01ac073164a044409f8035004600ac014810308762c4a081c1df03ca039414b8435168100d601a811f02061a845264103823e2c9428c81df0a1e141c28a81e51a3634c40818b131aa2109c0728283052e1cec7b98e02820710d45924035800e0114020804307c600d421380cd0206346c46c8bab168211f608f8a5087c7010c02080070506032c0818d310e762bfa081c10303c60784350871b00fa01fc08a81a3162e16841f184a91a1e068454581a51519040e0f281e100aa014c0278b6b15420ab408140358086010402281df01c6043c23e86a100fa0154029805117562b345a28b6b15e215dc01a876288fb177c68d85771ee62b345a280351c4a1c3c5d08bd50cc22f1209fcb2503be07945c48055027e06b403e86a11b5a346c698875903960f7c07287a31b250f7e213843b1aa22e120e5cb2505060a5c39d8b38835b077c0f281ac827f2c940ef81e5021e04fc011802b01be10ec5c2413f821e2c940ef81e5027e037c06e842708760a0c14b8b851aa22ce438b86970e7504fe0228b850b42391c6d841118222047c0e5411180e6077c088821308fa0f7c5e8859d027e37942bb87550eb2346c6d683cd00fa000423b805103462bc417e8ba103623704566413f964a078c0f28bab07760114010813f009a3a6a1efcb2503be079402a807d0d4236b46988759089616ac03c8bbb07be10ec39d8649850603922d5c5a1008a) (q (ReplayFast.packedGroup 6 0x1b1633a86c494cf010402182f694c7001c083474b8a4e0e0c3a54823870605944114a5f86d20e8a52dc6c9098606ea52cc62102763cca52bc45b140923861ca88e082d318c4292816894ab0bc42ca82f491fb0e5447e416982d22922526c277051d29262738cea948b14ec1034a418bba184a12ac255061528ee68283a0847b119c299823c946f0dac519c14319ed28be0308065055d289e0c68f1885cb0d5c172829a9227050c799422d870208b44894a21801e007c0b746398ba219c2165c46f0c7218ac1654a1d89de132a4fdc1d505de19ba4e7c2c7060d25be10180690409024e049895b007607b24adc0390125174e2e9856e92b300e404a42558b8201ac12a42e385c60d8a4a7c13b03a9244e01c829887530e441d448fd83323c122e7c5f30b9d238e26a8cfe91c319040ce830a91af05e410146a38a4a1a8a430c2c7045e33ec33a88609123148c780487787020b1c1c7486586da19f2430c2c719f60e4c33b85fe907718c40b182f6906318bc11582f6904b17d414e40af9b9602ba411c22905e11ffe030806903a11fe612383088fb7177430847d98e0a339c35247d787121a923e7c6bb057e1c1c1d147cb9a1613023dbc4ff1e151ed667a83a28f4719dc13e8362845f0e04117862f05e50a060c38dee81b7036c14047158e2a33da3c5c1811df11e1627484691b451d8e1c581fc8ebf1dd433f475783c60b2467c473d86f21cf467b46e982021ba23a5c1651e8d1a7e075838b0d3d1cfe0848c4a8e7b342c6fd471b815a3d0435fcf2d0dce1afa38bc15302ca008238acd0507451c4e67483a28e233d54101470f9a721c14384cce71a951c0e05484c0842f0d5c1a4835d042d1ba607f80208dbf053c01042cb8596187a155cd4b07160aaa140c52703e9085e10b828106c51b5e0f983a500820382362c2cb06c51abe1b1821704fa15ba354c22f05390e76674839c8d4b03b429a81fc837305e40dc46a382d207d21e5c525079502c62f380b08d431a3c1d0469f8a6607f234bc38903f91a561c280db053d111e1c184468d23144421e465f82c6128a2ffc56f0526094c18442938c7617fa058c0b10525192638186e88c8b04ec786461b858e392230ac6210d0117fe31f856e8bbf0e0c1d245cf870208bc2dbc279053516be2fe85ff0add16ae1548ef281570fcc055456780a6159a2c2c3ff0e25160e2c28e688b0316846a945698012365a104c52b0411013e2c1804e8aaf0dcc2d7455588d23ca22a9c5331ec504f6013813c8a330e0c777451586e23b7224bc025092d143e1c08eec8a0f083c34a42c5841e0b12264c3751ec113061bc81ea897f00dc74744bd80c63622240c3771e4111461c28ecc888f149476c443f877a368202ec05d0e7910ee1bf81f08177164405d4439877a1e2a218c04b1cb50f8e0258d8e87bf0e447a543cb874a07cc0508154871f0de435d877519ee0e3c6fd43b182860eb61bc8cf686b3091c6c541e7887a110428880a9094a04ec0f343538c7618fc7ad42f98a3e151a173c63109410aa606786cc8497092c2ff8d0c852f034479740dd8bba0372134c52b0a81090e53c8a770a3508f61d881fa82270e0c0f8402d813e00b408942358a6605ec0fd420989a233fa0e5c3931d9506ce20d84fc835b18c477f413f83120e54183411187020cc41118edb1dd9040e1a883450bea0a7a071c52703e502be05781ea81bb033c1c282230662340c13a8357010e023417881531ae902ee0218297047502ae01585770eca16842bb8d9300561d543a98d1b0e320f3426a82ea80e70e5410140519a3634c4223402383c60794011404f85ba088201acd6304850056034810c800300045118035002a01843ff4015964a0054027805100ce01cc5e2844d154901ce5928015009e01440338b2507ee103c5508bc90c06113c5e840518ff200c424084351a522c4c58e83f1162d013e01a87f9002a078c0f2804f151e014401083bd0e2101465848a8f06a6084c7ab87db054a2c0a027c35d0a1e0d4c28a81e100ce01940318087010a0abc2638959112202ec5744035802a143c28a8035006202ac0338063098e013c0288b9117122ba45c68073095e21da028c015006a00c4055835300ca0d7403082af00a2013c033850f0a2a018c26381e10ad201cc05d884b0112397205dcae7054a2a32039c3f9081e2f12028c0670a1e145403184c703c221844228865107602242288824809f00d401880670a1e145400a8063098e0d4c032835d00c20abc0558b250c060144522804f04ce2112028c0670f9d013e018806700c20d4c032835d055e02ac522804f10c221941f080ba806b2c943fc8034802b014400a80670ff2155200ac0011446005458b844d10462a3a00ac7f9002a2c941ae834b06a60d640f0806500c20abc03980e316d62a846f382a502321b7c06e86f3047a0b042c78db31ab210d414180bb092608dc11d826305e9038e0308a8f002a01cc1a9806506ba018415781e107f2046406ec65f010e02de678886080e701842184015802a2c82028c0011445013e055835d0696215442282670531013601b85851aa900562e88b250c06182400080150062013c0268035007228ca027c2a90b020aa41ae8353056200c40f1834b03ca28cc5228039075a013c13480b70fae1f64010404f83c607943da87b700410136519803106ba) (ReplayFast.packedGroup 6 0x2c5420080550056378c3ac8dad1c8e01f2132cb0500be099451242e9881e28fa132c2651a72042c3a982e9080234da174cd3902161d4c36e8d1b04ca1bec1e482e9078610545f184131a890ba65f8867505d2165431a84770e8633c62bb840d1b991d0e5d88415882a1d0a1e4cd3902161d4c3718dad04ca168c37d866119e2171c02985730aea2e6c5fa8413079210d45434cf18df6198469c810b0ea609945f8c5a319e2171a2e4c5c91bb22fc269cc2650b46014c6f54d378b9a099269ac5bb1795099637d826516452e4e1418cff00a62e4c2dd8bed023e052a55dc6770cea0ef455d46fb80be1bea5f1cbc717622f8c2dd8cfe9a4f10042068bac9a2b15dc75845a9881e10145d84263974a0ff45d1405f80be098c12c820b86b60d54183405f9a6a0964131805f0b52082a57bcaf7163116a61aa835b0b520c221f6c3f907d933e667c83f307fa2ec267ccbc708122eb257bc3fd163d16a61fc863f19fe0fb62028bac8417099c591405f84ce017c1f6820b17950fb602f82671a2a042c12c8dc716e5082e133825900be2e4c68a810b16e6082c57b83ed17da16a467ac2a704810fb61f68d26841719dc02d8e7b1b76166c1058cf917d9017e131825906aa0d6c183825900be34d467a405f9a2a042c02f8deb04b22c1269ac35b06aa09641318d2187da0c2202fcd2107da096458c805f1609349e1318e79077a099c33b8675042216ec78f856e9a430d6c1aa825904c60c2268fc5bb0c01345613387530b9a2c8a687c5b90c0133fe33b867504220eec2cb856e878f15ec23d842b078d33e6151860099eb16842d18b6c99e315dc2ba8bbe812f019412e8096806b017c01a405980b20a9401a4ceb8b262f82672c689065a38c2658c37f03d932362d885bd04dd00d62d1803495630d5c5584c858bea183a62dc7070e161aec3ba8727189705dc6fd44a780c600ec2534bf981a211025fbc84319192fc6029807c97df19045014beb89a209a22a3c5090a8d2f9e291849c9513004c544471187221c425f0c51d09ca33aa573c3ad1b9607ea3c5c5151b9608d22dac5b507c9161678986251dd515a6035823e88e700a42c2435d83be15a216ac32505a9013e0a8878a806700cc02742d185a211ca1a5c35d000217941a5829e94770dac51d41e383c62b9a5ccc3bd04262e625eec2f31c160bc25edc3770cf92f561ba81ea97a306446e84bcd868a0c2a3afc36d0ebd20ee199883a947728ec0f54bc99b963382238c14f08e12f1629788409783342c6a44bbd871208d25ddc38f09820d5c6724bb78712355a3b1c0eb0ec501c60388d208b87170c2b74b5d9132138c4cf482990522d725d9c37519ed2ebe15e82bf130d1a8e1c186a29757104c55942c988da0b225aecb5d104d2e8638b83a4973b0dac0f54b859d2e1102414c4e309ba20a243dc87b08be21e2238c47117092e662e18f5a972b34cc1ea86930b260bda5c8c58907b52e3642f8867057221c2172c38105c92e26293843c96fb08445be40cd819a0082164c2c91c512e161648e6c97032a2c06f46af87021aba36fc0410dbd2df6109826a801b00340724b678b1e0f525b0c3130741255e033803d012d059e297816703f5252e034806b139d210e421895716ce252a421cb6110852de6034806103a91ed61b687b481c703440714b71851a32c25b7c6ab03f92dae1c585a496cf0aec4244b638a0204e2422c52f07123d0a421c84310892d8615f82bd128d2d7626f887490870ae44214a8f865202442ea8b488c5318a45474b598992341452f4b55812204aa5a8c38912891bb621886ed1b3a11025a6c15d03e92d2612782728aab14942aa4b45864e091c6fc81ca968301a40d0423b8b2208ea418c3311061298e0048a62967b070c1014b218a4e056459042d583060b5259cc6311dd12cd60c7806103ad1c4629d8710966300e40e740db870a036a1bec37d0755242e0a0890a965314ec6db4b2181ae07ba58ec2cd06b12c360c481d28c3b0db433f45bf8b7e1872584c1451e650dbe13b836f06852c0e1bf8e3a95ff17d434a4359864e0d6257dc14118b502be05786a495eb089c14e4af3844e09b22e9c5d90ba52bc619c86fb8bba09ca083c0190026041a16fc37115321bec16f4aed859e0c22574c24707263432239c4730c3d2b9e33a82d106c52ad667b8dfb02762ad2485c14512152b8e54c8d0b1e252b6e18a8a3b0a292b66112808f04e91a861a086a095ab0844109826c95a309f43004acd844a036414e4ac98072037a562c2cd06152b060bd81ba957b0c9c18442b784da0adc1394abb8b6a15ba55bc3951d512a7654e81ca956b18845244a9d86ae0d621a0c37915390b561668358856f00f415b428f86820b5414742559e9e062412a813e95630c0c1574aad8536010c554c58b04712a9616786291af12a8632081911ba6172c50e4a9d8d761dd467b82db1bf50b7e0a482de95330dc40a48cf6952f1aec67b4a938096397a547c62d0add2a3614f829b008639d2545c04300820bc2544c00702dd2a1617a804705e52a0e15a82b100d635da53fc523088a14442524a7794ee00f41784a7b84fe03147024a7988621102118c16504620bda10ac21504260ac2159c2511e3201a4159467b9b2a19ea53bc2f114aa08da539c2c70c5e18ac2ff476b8cee1daa537c19903260082535c5231491))) (q (ReplayFast.packedGroup 6 0x1eac0bd801f002e0684278856d0abe003c1dd85211dea1d343e380d10fde189c2fc85e718fd02ee40483ff01761c7433483bd002e003c1dd85dd01321d9420383ef1825288651080ba871b1414286854c86330e3418c45518e861a0c2a84a9b86ea28ca18cc3191d1129b61bf8ee08c07005c0078094889f180c227844b089a314a50ac6891605223e1af8a14889f180c1de8c4d089e329212bc3bd0776095c4478d0094a71c7c00f800f09ee13c40b74a218d06153240ac6870a99203e23381450b09200e278871e8e071c0c094479f902a114c404477194420ef43cf880f10061dc41f08c5e947319a43094a2589ee1c7a24ac68909291fae07e8ab68f7b024457846278c4e1faa1d5c37f075515462a887bc944715dc01b8d128c07180c3a143c181fa0f02301c6830c06184c2ee87bc8ffb1a143fe4a19815204a2301c6030e3a202250bc38707452856013829a911f0ef41dd888e92e30dd414581ea92c3009c1af834d0535255e5de8ce916e9236e1938f2a91b3050c62b48d58d0a219225cc4b90741223e50c8a228ca7194c309465f8c6213d432f485195323bdc24342ab81e60aaa1d4c3231b050cb61bd832d0751203618f82f68f97149c06881f48f7f149c78d47b987ea305a1cfc373073e3c4a3cecd0519ed1e5635d85c88ee320340a1879483f303a40fc47698e8e1dd4789476784ce08e238fc80907ff0ffc1fb83bb0e3e0ef464b4765991e0e6c64445458a7214842a543ff87fe17742a246fb872e3d2a313c7ef078a1fca2a2c3bb193215141f98caa8a8b0ef465043ff877a3284007801707fe02641de83e117a21ee21ffc3bb0a8a189c1ff83f11821189e2a28627077a0eec2058c968c4f0ef46094545877a0eec64c8ca107ea30521e0c39704090efe0ef879c81770ef431380bb077e0fbc58b40bb877a02ea1dfc6fb0c4e0efc1e0871f0a86151428d471f877a1c7a313c3bd07762c5464f8c9716260fdc3138c988e8720241de83bb0df61c74331871f192e0fdc64c471f88060fbc650471d877a0eec38e8c9707f2326a38ec3ef080a328a37dc3bd0776327c1f78ca88b7f16fc1d646d9978213221a1c20d041e0d0a353c37b19c9189e2a285431a01185e35e872d090917263a385c38a5a15022a4c42d085615222dfcd0b0da51656310813b0e7915263e586d2899b05140a088da8963258446a8143111d071e03281c6892f01540148770892b0dfc76a44918a72152a20ac49119560fe465041c38242070c0e68db905fe132c20a8973092a31d42588ca6892b12bc2568c768923103c1fb8ca2887314742a444159942113462743cd806e0f321e4c04b004e10e473043c78b8219ba1d7cde915d50bbe5e5844b17d90bae2d1811f0b9109966dc8b76842308441e3426380c62142108cd1b0eaa36f208dc11b00a63a1a070cd4d099902062de860080ff367c4b6405f92e218944af402780be009c4ba405f810203840138a931d2e01fc02f82111bae2c6451283ff163d095e58c8a2507ea2c52108c34d0a0a0d6c28986310f7e1282040c081164506de6938a3d07e628e2040c05f1abe01fe02f8027007a01fc5548a9301020fb45e54081804e01fc549803d1552017c1f6808080ff01fc030805f002e19dc33a8211036e0fb41318aa31796162c12b856e84c701fc02f81b707da005c33b8675042202042c5825b8ba215ba0dbc07f00ca009c2188d3304b606dc030806304c6026c1aa835b07ee2a9c0e6830684c711340dbc02700be01fc2188cff1a66096c04d8061154606dc5e582578b62095a12dc35f069a3b8a12bc44f17a506de03f806300be01941aa835b04ae2e8c0e681b684af0c4c18341b780be14142898cf904c63a5c1d78766822b2f2c040c3ef176901fe013803d01320d341ad80e1010201fc54940e180be2c5405dc3ef16310206013803d0132017c282851300f22a4c0d68e9680fb103c1fb8bca80f301e420183ef178d01e65d683f71761017e03e8b1500be0204013895706be0d3403c407f9b6601fa03cc4311dc634ca02fc07d00f2104c5da80790422165c02f8b73004e2e4c218408180fa01e40138a4314722a4c74b80810aea18c45274081842201f451c85970a1a0ef428286770a2e0d842df8a5300f2290c74b847719fe166c0138a9305a6103c51f8491149e185c31387691ca901f6202807c80ff07240e682f480fb2c8c03cc2110b162aea013c2651b72009c58c405f8cee19d41de85c280bb0c1457c402780be009c512402b8896292c2de8677089a18041568a1e804f009c132825b1645009e1328027049e33fa013c40100aa099412b83c9004e2e0c5cf8ba700ba08a4111807900561d543ac8d1b1b5a236403e8427021e046c08a8a6d01c22a6a013c3c908021684013802b0156020450b8d15036201fa040c577005601741778765015600ac20085a10362285403fc0790eaa1d4c68d871919e223641758467090e106c2988e7680bb165433a863508ee01e46888cf0804f0f245df8027034606dc0d881ab17622b2c57784950db1009e1e48bbf0802168402a802700ba0baa013c71f0e3a1a9c3ac807f092e36f40138a7117722b2c17780ba80bb0f245df82650802015402e8aef060a2f0c0408bb1082a29c42e687591b5a01fc0138acb05de394a20ac4011c56125a02ec4af00ba2ec43238bc28793) (q (ReplayFast.packedGroup 6 0x2ccc001864b01c1046633182d30cae02e401d834d0a0a144c32580e100c606f40998d99012a05cc0718e1f093904560138b8316760b645cd40e186b60d5418540b9804e02e459f8b5b05b62afa03cc98b0f822aec03c40b99aba0b6416e8ac6816f009c1458b3b14d20a345cb409780ca09840e4407d804e2d7c16b8ade80b3009c2bc857516b500d620982e88007000c585402b87da0452001c6651666141428980e1005600fc01a84351e0e34b4213860500b2000c12e8065038e02640e6865b0941000e28b850d0a0a144c0018a7d081e1dc2001c02700fa000c5a7840f0f21000e0178287012e2dcc08e82a702960b0400180b90de1025e5828ea30da2042c2ce8cf480fb009c5f68b5716f615e475185a31cad016633280e1006a10d459986050aee2cac5918ab314b900d6070802b007e145c282807d016e00d412e8097038e02640e681c30886046a01ac07d0cca03842bb828306be0d5402c82a305620abc75a899f05122fa45e78b770af200d202cc66501c200ac2bb80b700fa00fc1418059023239ac08f82a5089a260c1448bce823f11345b640598a2e141402c844305162664593842f14b904665578289133d02de03e802b06be14341aa806500c6018410382af12ea021c5488119016d01f6599866501c200ac2bb828306be14341aa811f00ca019c031806102ea081c157807d04220a941328289089a2f3a132c85501da245a108c211155501f62bb806700ca05d41af835500c20abc28680630506144c043866700fa131c4a3871f054a2a8a08fcb330cca199c08f421187f22a8a0bacb7307f22db208fce6b082901f6144807d17bd046e28285131c1d0166286835502420842015c0e105061994599802700b201540ba802b169e28a45a38413129a1834137844d02362a52015c027023e357c4a6826f0b9a1d54698873b005200ac51e411f97d2290c5e5811f0afe0fec24b417580aa0a0c30282ef1abe267a02ac02700aa10d43028175168e112c5ab4175850e29f450d847d14e9015601381bf023e01545a98be914a22f3a02ac1bf004e0a245a78b470ae616042d080550ea6112c3a1844d152a046c7558b36823719dc2de82ad0c01016607086651666009c08d8175037e01645a7828917d106fe0138a290512291a02ccb330cca038408d8175004e104c02c8b530af200a4175826480b3104c0138573051236e459b80590c1a3ad454a4175823605d475a860c82eb06fc141811b053236e450f802706be0d5413782af02ea28b214cc413023e21643068eb5025506fe0df811b004e19dc5a78be9148615fc08f80291aaa1b543b086f305820a8c14c84271b9e347c5f64299801e0114141834d07b20f5c2b08299155601b405083cb01c90a6615182a505322dca0dfc11b0506145c28284430516166c5f48a4314fa10bc08f885b037e18322cdc11b05160a0c2cd85a91435166e209811f0b3516a6145811d0b36104c20785a88517009c2e5828b16a5172e14482871501166e30681bf10b10a6619385ca82370a0c01386770cea163c21a85f90c0a2e64137829906be0d54158811b004e28b459b8b7b1756299208dc0270b461b6c2cd8a2916ae298420982a7004a046a2cdc579050e166c50d46db929a251c20982a714950a660138b4f148629f45f68b73023e0a1c36d4283804e0d7c1a68299086a223a070c665164603845998b150c0a2cac1418577804e2c02141c59d080a15dc33b8a231bea109c3aa8d31009a0a0c2fc858d0e3a2cb23b8c667048516a63338a3e8b37104c215c02905d5084604a8b3d1afd03863328b33004e0384108865b0b3108465da8211001e2ed40138b4317720a242bf85050a2e10f41af834d053619dc33a89990f922534217860d0ade32345388d6d1b562da402c8a9e8423199c2d440e18a0a145c21e86651666009c07087710b32166c2158027080a15f45ad82110f23199c5a5442b801e009c1af834d053619dc33a8b4f051210ac4cc87cd07de183469a856e8b37003c2828517087a009c1af834d053619dc33a859b0ade1e445a7828908561f323c8c405085620023b8c65b166515f62be80370512398a070cbe9080a196c0078be9004e19dc33a859917ea03842cd85a30ade084c5bb40e1804e2d4c01b80e10cce2f7a332c66516650a2e1458a608e87009c5ab828917e51c7e4a683e112a11c7601b8d1b1a620f3431282208c4f0d541ad86370611180e18a89568aa311a4272849c84bf003c1c98279058e33ec3ab81e506962a2c010894b04bd13361ab834905e1033600780c1019912c600780c91a11113e05e816c877f13342584023801e008c0184257801636a210dc9a909be2262082c31d1ce502ee15f8a5e803f0b1437f401d872a062418e8e88801f003c05d401781fa3d3a007ca250aa21d0c00787fd103d003e00f8017001e0074282850d012a095c404401d8e3e007410d851d0a3e1484275880908a61dc200ec01f002e007429c8105089d086e00f8d0103be180c401825714a620141df821b0f2515b671b87468abf03f41cb8d2287ff0d9c18a83a0877b190446d43bb86da366a00fc01f0177207c2a887fd0e85007e00f851f0f3d007e404801f0a72288200fc80907fe13c42758551003e005c0d080bb0f221fd43f987ab02f60eec52988d90f350eee2a880bb0f2220241ff84eb0fea) (ReplayFast.packedGroup 6 0x5ec12e42ef85de0fec2038c6a85df30041f78bfe85d706446e942b58bba2b52135c37115b50896047822504d5085615a821502350ba63208b4485bb1aac0fd42db8cbe34cc41d42d9858e3c62149c011000e0a4a160c2c7063a0bd2158c53903850ab61c382b916b10a9e1c482bd0e261d8a152c7090d710a860bd84d902cd0a661cb80fd03fd0a4e29c811f01f20802145c20512de0382144c4d904d108d61b68f03074502b61b580ad0f9e2f5210fcf33043e08d2143c6bb0eea2ad2141c4a114561272140cce719bd099629c8cef001e080a12ec38914b607ea12dc6bb0eea0eb467e867c848b02440ec42438292214210fc72d0d91087632081911439085e0508041001d084e1028211868a07ca105c563063e0b1c2b28559010107360368d2a82ff04c416286b102fd00b61d6802d0981072634387da838f119c29584b68387147c2a6400f801e33b20dfc00f0e2106f60078ba0836f003c3574175801e1b7a0b0c00f0e2d055600786288297003c537411f801e0a0208ec00f14e5046e00786e88233003c10b4115801e2182070c00f0795037600783528173003c44b40ab801e037204ac00f1e2d020600785fe80fb003c2d7407b801e0a4a03cc00f1ea9017e007816080bb003c7ad4059801e055202ac00f1e1d014e00785aa80a3003c6ba404d801e35b201ac00f0add00860078020805734a42b1842480530c7c69e401b807a1d9a006c493038234ea001c003001a006c59986270c9a2cba006cdb9001a2c642258b2a801b003433b8080801b003c00d8b330cb200346dc86770cea091c01580291ada00d4585403788ce1612014c00d1666006c326802900060d3432c8059004e0d6c17985c70eaa346c01b81b712be2cb458a862519e21c745144037966600342e28003069a009c1ad801b0cb20bcc01b80b909260124783860c806f00346af895e80570d540018247004e0d6c00d8b330cb200342e286770cea00dc1a680650036072400180b9004e0d6c1798253005500de00786590c9a35b41858df10c0a166201ac5c5004e0d7c1a68605053616646af8055129900ae007800d1b7219d433b82130ade1714306858f0056274a017c03f07ad00a62cf859d17f5006e0148db9001e00bc02980290426003401386770a2e19d428685050a26006c70185a1006e17042b785711b261d4c38c8de9006900de2898517004e14342828e03006e13145014037804e12b42578b5f006b0c14572401b801e000c014803500a6084c01386770cea0d341ad801b0b26382c2b782f1006e093c4af4037801e000c01480530cea19dc10980350036164c2b78e0b0a2614342e084c5005e00dc02684ad140501365d182d7159d00de03e8ba88037003c0068003005200d410985c50cee19d400d858f078e15ba00dc003001a15e4014802f00a6171400d8bcf0b42364c3a987190cde37a402e401b804e0d6c1a6800305e600342bc8029005e00d40298037003602e42d08d9300921d543a987591a621c646d6821f1bd22c3c007821305b211cc5438afd149e01bc09981bd0042113c04a4037804e0d6c1a6800305e6014c4e9402f806a014c0068003004e145c28685050a262d2c5d2857900f62f1c6c987551a62353c5698e0b17ca017c745821d005e090c21a8036806b014c014800d000600d45d88db9004e2d2c2bc8675178e160c6c982d300be1d5468d8d31079a013423b86350b1a00de5ef8289171d00d6029800d00062ccc03d8577162a00d45d185a10af202ac6c982a1146a1d543a98ac700a21c641d740358af23afc03c811501562f5c07080370af219d468d8d31079a0134110847705a618d42c68035179d04562bc8675147a293c2c18d9305a61d5468d8d31079a12fc02684770c6a16342f38a4680f301e458c40e18eaa1d6c3218bd880f3399c75f85790cea16842c18d9305a61d543a98d1b0e320f346f4847701c22b7432186350b1a01e2070cae100a304cc0de803b00a101ee6dc802880f32b5c5618adf0b3e15f2029c00d0052103c6dc83f9178d00d61448b8a8053003403d8035001a1714001802700f609c41a6835b00f20bcc02c895f022a00a40298027167e28d42158b6480a7009c16c8a29166e014c122402980b2009c5d38a4f16b62f945bf80291d5e37642b3407980060d6c1aa8079166501ee006800306aa0d6c03d820b1a422bda03dc3550006009c00685c504da0d6c03d84a7060d01ee0018b33004e0d341aa835b05e2257c05c80798c860c2202fcba505b22f9200dcbd705b22e8a006cb231666003433186751666000c00d8657004e19dc1af834d0a0a144c05b80e10b12161c24e829b00be2e3c5cd811514622e1c23d840b13a1017e2898505093a009c03d807902322d2c5ad8b430816017a03cc5130a0a12745d3807900bd046608c828917be2ee45fa840b1d7d04664a6894905b22efc2058be480f7009c51a8a29037e01ec52740e18c960d541ad80e104260c22070c00f0cea19dc12d40b7801e2df42e94079974a2e7c2058a348037009c1a6835b0035003659180031666009c1a6835b001a006e32b82f2801b2ccc0018b2301c2198c0318657069a1414289800d0b1200fc70f83db094206f404a80e31b310036007834d0cea0464013867706be145c28286090bae17742e8829b087a01e4253856f016e0e9400d800c81c3))))) (q (q (q (ReplayFast.packedGroup 6 0xee436681ed0fca0e1431287d309061db4240458383d20ecc1db80a9019202f4067811f0fa60a642f387dd0866192479644c78b0614ac1dc83b50b321b340f683850b3a1cd425b81790aee1ea43d38685098d16761d983b90e561dd424186250fc61f843e186851a91166605480cf10261f541d983b70bce10cc392877b1a921a143fd45839962032405e87b3093f047c2ce4319867e189c29981dd03d20ecc1dc83b7093e1b3415480a90e02160c2d587230c6e05e418c84a70caa1f4c32c8810894f0ecc1db87c50cb21fb224fc53303ba127c77384a6893f07a440b85990fc90cfe31381e90a4e0cfc14b8f2301a233cc3df8b21029a127c31a87b10a62205c3f281dd0b3118d609d86350f521a14346449f83e60d1434c81ff0426061c24f811e8d5f3d3c34cc65b01ea0082346c3b90f5e16143d346358a56129e0ee86550d190cfe313863d0a5618d421d833f094e1e2432ac6850ca9129e0ee83b707721bdc3a3843b0c8e11943f4433f8c6a129c21d863d0a561a6433b87a90f4a0db419f467782ba19da34cc15d0f0619de0f88b210ced18d631e86350bb21e343c18e510f0e131c341868516061e2219fc3b9076e1a1415f8e41067e1ad231ac63d03ba14ac72883b707721bdc3a386470a821a0c31a868d8fe216643f0468b857e0e243ec8a5e8cef3cbc1a380c5009e047c010834509ea1ffc0ff411b872e046c0ff459987660ee41db86250b31189e31387988ccb196c1ca852503fe08140c9850b09621604314465b81f23d2232ac3b9076e077472046278c4e1e82321c36d0ca9189e254863d0a56190c53687fb07660ee41db868506da390432a862716222c6c0d38493157119561dc83b708fa0cfc72046438c7a190c3d086550d06196c58187b28cb718f41da83b90a5612dc34c87490c8e1fea32cc5e70865195631e83b5077214ac25b86990e921502323c6850a81190e29581dd0b5518f60f4881c8c530164377449f8a1616021c8c0f9093d0a2e1bf83910515189e0f484f9163516761c885751c2d07a60f4868b100e07a431386030c52153429c881b0b3a1eca31ac37f1d8918a628f8453102516762ce86288c4f189c0f4c1e90ff518a666d87988b070ee41da85828c4f2064345860989e2153a302ced50fbd0eae34583aa89231a1c248460389d6361a2ffc41f006917e671983ac8b570ee41da85aa893f03d402c87be80bf017c01083d3093d10e627884388387148406887bf0d0e3cdc0e145d988b6201a2e9c0450d3917361f28d2b0ab2001c1ec45cb87b20cf20f4c1e91b0d131e1d983b91e2618946ad43e99b4a131c31e83e88b6f114c40341e9899e13ac40d85b70f6607a42e545b78b6e16543d045b789e216da25ac6370969160e2c18ea68b2b1a1c2d441e98a6616540f48bbc8b9713dc3cc45b79032133c27b85b70f3117061b583151bda14522dbc3b3077216be0a18617146d16b616388e08b57160c39a84b68acb147c2b245a98a7214842a645a3896a1ccc394459d8a6607741dc83b709aa1bdc2ce45a183ba0ee41db84fd0d9e07ea2cec7350b29166e3d08813052e1e3a2ccced70e7116561dc83b502f612da2c9c2270bb209d22c6c2c70636208c47e80208b1709e41a382cd0536341c02180208b0f28444888ae313c1160e1db83b90ded13ee26f8f130b0a1df427d8727079516062588e35014d15fe0a684b08afb14e40a582028acf1a142b3449189ee12422a2c5450afa221c0a488b28afb05040a288fe8a8b23ac453814313a10ad630f8d790a0214442218ea084b309642a24101856a040210bc2b5042d0a4e15a829284cb0ad4132420b856a082a145c2b50515097e15a825e89630ad425840cd856a0332007c2b5001d06fe15a81be8af30ad455d41bd856a06f20bac2b502e9058615a816082ab0ad40aa414b856a052a08fc2b5023d047615a811c82370ad408d4115856a0452070c2b501c1037615a80dc812b0ad404a4081856a020203ec2b500f901ee15a807a80f30ad403c405f856a017a02ec2b500b9016615a805880ab0ad402a4035856a00d2010c2b50041016e02d85ac8aef07b40f783450aeb13fc10142b5856a1eea2b9c38301c502d605a86bf099115be29b84eb07d9159e29782a68acb14e440a4563844e16da080c10101fe00840a58b1c8ac317742a8c273007a09b22a4c12f00ae1a32108c20103fe13fc1084545807a3a0a28bc96711be26044bf88950897112c28a4513853a14165498440897f0dac35a41af843a36e417541a986d606a45ba81af036a2f2466f41a986d61c143838ce70d76337c0d48cf6823b0c7c08e41c789a2071a25cc3670c0512be1a78ab085d70ca417542638076098a19ec51d0aa104661a881188037162c00d41e78a46079a040c393010104761c9811c837b0e0c0de428f867a0a3a058c3770161045618f8114835b13d40d6435f86662ce208cc35f023112b6167861e894f057406d40bb871202ea250c27915fd125e41d84310cbd11f625c854088f7034c41244738ebe1c1a227c36b0e2911361948aa088971aec3a38288886b135c134442f8a92327a215c6550c8e0bda20ac2f30b2a0bc21f6c68705f10f362f2861c856b0c9c15a43cb89be15021e3c52f0ec50abe07e82ae875f119c121435b8d0e15121a9c5dd04dd091619c8244869b17d4221425d8a66) (q (ReplayFast.packedGroup 6 0xefe0d183be84bf0e0412f471d870e0e2448f4719870e219a38bc45508b227f238ac36b08f91c4e22a845913c51b6e27189e6859f0c4c167468d870e0ae452f45a18286271a03cc0790405028e292853b0146032410944cd8076048a265c64f0cce132a213c36d08f9008e13c802286fb138c43c43638e8e0b3e3ba82ce806300c4346837c845b00f401d84cd04590b3e77885a080470944167802306c50b3e1678253084d1afe14f860d04fa343a077c27b014d03b607680ef123d1a46556829e898b3a4c262468d8d1200c20dacc6117fa303c0da8c148cab1b1c67383cf8d761dd43a28c4a8567227426e889a833f09440cf8dd28063117431e8030842b177419c8af283cb117422a886e818f0f2c68c83b08063031c36d85cf04f20b2c03e80310bea085432a8e708063031c36d85cf059601f41c086bf022a0b1c18f82b303ca2e0401843c9858e19041c9831f020a3a2417a8a8501cd04462808690818f031c26786bf08ba1b6c1c08f51178a15043a2874719ce04441c7c2c7063e0e3a088c8331a9620b2063c1af0d921b6c1c085f51ea2042434684690a4618c46f08e39079e04440ab80c7058e190418f819f05e6132c1e48dd28d1b117435f8f5102122f144148541189e1d1c41086bb106e0ec443e44e78662139a319c6330d191c4631081108e130af450b46db88ba1b6c22c886c8db71afc22e87110e121b6c389838904d611640d788268e27116441f46db88ba1afc22c81e90db51c4622c88348e13116443440d987a6036422046f393e6273454c88fa87d3062c29d83e88de31d1c3a7868f0bb11ba657189c28dbf1b7c43e451381b22b3428946df906e2b8c43546db906a21d457188688dab1b5436d83f30f711b6e651840d18251b5664b8c9b0802304233ac9d31206052450040c78cea031c01046d1870a0084302815903e91b3e07988448d93117443d46bf88ba1b0443d45ad863e16b22fbc5551dfa1e122f7c5f70bde00d233ac67500410b8e01382e28d63138c26f8a0089f7051427d468d87a22f9a33ac0511c0911be2678b28860f0b34183418f88de187a082c191020906160c781848c0b030c302465587262a0a324c6251271190e2348523035906160c280208c7b1a1443846358026001c0b9462780fa183a302c0d5004117e618f8e72849309240448af08bcf177419c8ad88bb30db41a08b748b6f0dc40f5437f823614240a68e12866f0dfc19b8d728b57149c68b8b211c2e03140a6811f0235168635d8bba8b3b17d4520459b8bba19aa2ccc6751a85152643f845b1405071e0e38548805b071c0164005838e00122c5c27b02950aee0a0814313b102c615d8277016108561cb81e10bea0e0413c85cf1ce21b144b080d900fa1d5c10a458382862b9a133c2670c25159e45a84dd117513f618a896289cf177469f44c781d60af439f44b786da159a253c68513ed127e1a3825482cb0e0c76485210bbe059423fc3950afa02846774427812a162a05ac5e7016910561c08223058e10521f6c52109210ee627883ec876f0ae438743b58d721dcc4b886d2838f109c0e3863d03b60ee41db852d076a39042678455093e204a1dac63d0a5a206421381c70c7a076c1dc83b7076a1c04720877308fe37ea24fc1c706f2109c0ed83b9076e1c041da86b90ee604ec2608dfb0cfe02a431085e5112111ce1118f1c887702440934427884e0c8c7928427884e1fea219c66b0bae12b401a415582aa19ac2eb8aa50069109e342863c878f09fc0a543b5838e076c1dc83b70bf10ece31082c086cb1a64102408f811e0b54044802086ab14ec03c820683e311cc1ff41c78c7a071c3d040d7818a035c01041c7838e07c43cc84e3100d07c60f881c6867f0ccc17b41f183e2206426e880683e310ec3fd81f106ca057426783b9076e1a1419f81dd0a5e0e242d0870102f21c145b081d2867f07c41a2833f1e961eca19fc81b09ae201a027c1f11e5e0d1c1a280c9017a013a18cc15b08e21b34258818f010a0742145c28b1e9a05640a68698814714ec234852503be0804102821300f20d54051428b83163d2c7a68577069e0d1407c83a516c612c20f4c46909ce3d620e3c1c70b6e204a0e3c1c7103607a440e87a1084e0cfc0b487e705161e3c2cd8f230f321fec18a868507650a2e19f84e708d207a440e828b0ff60c647ac87b2876714b4321428b86fe0ecc3d9853b05150ece0f4881d07720edc0ee852f09fa39043678683078e181219fc819067e18943f383830bb2038c3c7433f903207a440e83b30772120c396877911aa1fec79185d90f1d0c662978654838f1e8419f81c70f1e11740f484571021071e19f8627038e10ec69281f11e5e0d1c1a280c9017a013c05481e907660ee41db859910221ec43e981dd0a66179c3808723086508460c1818d0961013e0278699023e07fa0e3c627067e0c6424f814d02b204ec1d983b9076e12dc24287290e5e1ccc39281c70152033c10887ad0cb21e92108c0cf017a02a40f48699023e38542cc84a70b0620420e3c14d02b207a40e386af0f61071e0a68159076a071c0bc87b30d32084225bc6af0f5d127e0f483b9076a131c40b87af101614ac24f8cb103da15dc3f8838502f21a143e884b70e6e352224fc0c9017a127c2cc44c783d2131c40887b10b3a032405e8583093e1fda2cec1e90766) (ReplayFast.packedGroup 6 0x6f4126c685136506f6451815f037a247c4d981a911cd06f622382b30e2e1b0448f852f0e2e111c2a087470eea0e0c4d9838902ce05e4150874b058e0c7c1b6861d11aa366c2f2862105e606f45fc859707b506f618f84470a4e210c2a4835d1ba609340de4551849e00a224fc49f1c8501e60248078865b09b42a8823a82bf057c19689cd06460cb40af8d83139901ae0358f488f6b0d242f147a988ba21c23d0c4d713c90cb60af832d0e1711644f346a986fa150232bc63105c5170e26c85b989a222fa2d6c4d909ae22da220c0cd02590f360698f310a09057e0af835188b2274a17dc0d30bea2e1423d42c98d761dd43f7415f8e2e1f9415687e502be0b242b988e68593057c3f285ad0d0a0b2417d85c30e8e1aec67089bd0286228a164c68506d60b242e187470d761dd40f580a903a20d440e88523072a1a1430e85e50f6e1ebc0cc820686a30dac34285c30e8e1aec0f580a90eea148c07c83cd0f510bee17d84d909be26ea164c2c90fbe227a164c4d909c626da09bc2c902ae04dc6f042fb913a134444f42ad872a0b1c7a7831d0312095432d87a0846b1164501420189c6109a0e8c193059105de1b482b91499057e38b815f0fca034c1c08ee30d520d5c1a8827d02ee18042dc85bd005105de06985f5088211ec6428e4d0ba2192c32b82b50069057e34287e505f6057c0baccf30d9a032405e817482bf0bec1b6815f02ee11544d2417782ee115448341778d1a1c2c39387070d760ae41c382ad0f6a14b40bb82db140d057e3f282fb046a14b4472815f0c8e1d1c35d89550f722e720afc4cf02be26ac26b899e82bf08040af81d0846b1f9417d838705721a3438386bb046a0cfe22c8902846b113c5ce813b01521ed411a86210bca0cfc7988a7883a308040c5808b03a10bee3f282fb0706038c38b42fb8fca0db417d833191ca0e1c15c888b0a5a1d2435a42fb86da1c5c3f888990fe214b406389a90c62148c4aa833105f62d7432387470d761dd46708b9d0c3a0e54163813b0152179447e8d410f6e1ebc28881930f851fc61c382b90d1a113c383813b0d762e7405487f10a5a1ed411a871f0d6a18842f288bf099e22423f8c68d0e161c9c14482b90b5a0e1c2968a0309c61ad23f7c9710c391fb601c8d8c8fcf1f9c43547e98c762a923f3c46513a51f9622e87e388b221e23f0c63114d51f7e26b889a8fbb117441547d9975e1ad2282c0d30bea141423d44cd9b32010426647d581a204a23e9c09103121f460e7814d02b21aba3e7c3270bba290406e866a80bf148c02f47cd89d2218a33dc39101450a4633d82908f9311046a083d10bfd1f1e1a38e208f8b01241ec4133826635ba3e1c1390d32081a3e0c00702d902de01a80b716911eee1278df884033d34238869882eb047c28084ff040608041a780f90d3205d409c47b981523cc23d9c1cf012229da0a8c2cd02a23be23d8c2b912b9072e07e865b0532072c0c9827f0042023409547af819a1ea23d6c3950cb607fc3d681288ea302443a8479986521e623d6c19301991eae3c380348f53110422183d3084200821f4c3e91e991e9e1f08a048f4b02442ee8f5e8f4303d4048814f039d1e7e1ca82548f3705640f74799832213bc0eb478d8f1a1b1a3c9c4f51e5e057410881d2844b091c16a8723064a08923c8c0850041089607d80f7044a00820a7c14f02be00823c7c179129d083e1928a9c841b083410786fe8a0f0de41bb8882800b141c002478d88ce1bda29dc6fd062d01e629d80788f1301f43c3c393048e0c9c03d8aec8f0b175c2f986128f071894121425b86f2096a2efcb671a8e184a0a9c3830bbe054c3bcc4b103e51db645c8453116d07e619381f885cb0b94546442d910a22b40a488a4825f32f42168c44805b04bc01646658a5a191a314c373062a1db2070c0e111da051448240e18282050c4ea40598cb6199407a80e10c5201641a380c90962052c77c477180f619aa1b7c62516110b8e1c081e1072a0c7c1638f0d150a0bcc3d1822f05c601ec1b7476d870e11f23b3c41b1c890aee15d88ef028a24223b1c0f316d51c760808966878f0afc1e3461b8e3a0ffa2c5c36906ce264a2b0c10110a50bc648e868d123d088e163831b04460bc452c850e878f04044aa436f8b16186a080c327048e158408081cb078e2a72147c28f06dd05ce6c28ac502e51d3626c8ac083db0e5410281ed03fd114607e83c1053207b627f865b0cca064c258874d024600ec0f7400f870a033c22881ed09fe0e54102820301ea003c362c03b02590ed6362807c86c326cc176c92f04bf0e2c15042318e0a0ed452f419f822a0d8412f41978c820e4c0ef8383063e082c16382cb0bf2067c3b58035032e047452a823100420bcc13f82e283530dac29783890352150423e82ed02cd0ef60ce83bc845308a413a47618d0a22c23afc68511f512be34289968613091c13841f9848e3cac184817903f212ba3adc3931ae11d6607b80fb0041008e01380228eaf1a14497425f863e097a072c129025600e4072474989c6240a231c45f08c621623a1c32306151cfe27189b88e77223427189368d5317cc35442b38566138c26f89b48adb352c46842ed834e15b2171c2ed05c515f61ca857c8e731354407473780621522391c2790395082e1c9820a850f0de414342dd87120b7238fc37918b5))) (q (ReplayFast.packedGroup 6 0x15e3d28a78800b14bc2a087470e8a07740b385a506861bfc02b8004823304141ba852f0a821d1c35d87750cfe25c46cd845d0d4e21c2082c105003a250426e8936820b009c082811911fe135c07f89088233009c08284d109ba03fc480410588ba04140138a0109ae03fc507410585a6009c199852f03ba133c0d184d109ba05a438f811902360e241188cdf14be07f402b81050542024407f897282371a9c4f34119804e03fc43f410586ea37ec3698623050a05fa07fc641020903ee46784dd1199030615f8d9a805337ec5ed88c6803b009c1638189003a0c74513870d1e9e142407f814f03a6073c09c811b007a10aa013c02705a6067c0c240278e2e00a401380c10b5a2302060c2d3030a030401484cf059611a4319808180fa0b1c18f820b0102017408c85e2818300a401380c10b72159a060c2d3030a065c01484cf05a60614165831f0416047432083c900ba19b433783490bae181c1d3402985a6061435380270ec20b4c0c282ed0d4e009c060844708ee00a444640c185a6061417686a70182009c44688bf1162230400f88988183009c16981850d4e0bb40cb8507111a14bc2a087470d761dd433f888b116222641c489710d6900a6458879711160e2410d402785a60614014802709c61a9c17940278052030434282d3030a14fc17686a7088e393c09d86830eae065c29781dd13e6129c23380270e6a1bdc18f811d0e561064111848501ba0f0c5c440c185a6061435380290d06055c318831f041605ac17984650c7a03043e78137004203ec16c816180c604aa0abc0290d0a0b4c0c2802902ae0584353820902f614bc341875f095e27cc0a18a9b0d721af439984c30e5a097c471420985a6061435384a682c31a0c165831f04160474320805d0cd6175c313415785da0b4c0c286a70eae00a616981850052136426f84e302ae111c0cb89fe82af055c01484e302c206a4481416185da1cea0abc1570db600a61698185056614bc1e981a90712109c4228167062603a40bc80291c9e29ec16c816080530b1c1ac88de804f0e0c0ef89f3063e065c08e8393004e27dc13f817b02c20824128863700510f4e0ab870a85670bb415940f791a221047a0891c818309fc07b84210182029a1e7cd6116810bce34289e6804f0b1c3ad802705e5055e16986a703090476105862f0c56047408c805d00fa178a09bc52308da055c09b8431094905ae29183d302d60f3c252846b00b910c6218849305ed11c654b8746879f0f4c0b58a6714fd0eee327865285db1c5c169818505da0ed607e87ac86ab0fec66842ed85a6061408082ec85531dac08e419b8cba0bda0cac0fd072e29140cd819506aa03341544229811a08a2197c39703c209e42e78381076a157a176c53f08ba381c42542a984fe38120c2cce305da1a141768185006209341e7832f0c620b1c18f84470552143c44a42a98f2e2264154888a865f170c25b83870a560eec21382b9062620ac44a8899065e02ac44543cf830a057c44642ed91620616018824d02be03140c2425f8c6e12a429f874d1e660c4c310822389f219b20c2c25f05da0e1c26c87170a56088c22382890e8e1d3c3ba868f079e17d40c288650e222312111c2ed070e136438b852b05121d1c3a786bb0e561a3c1e786c1044606144674223870228dc11188c4879f0bc417643a78bc600d2018cce300610d8e30786110663174402e42cf850e1722159c459126d0aa6342836b0a5e0e1c34682310e0e1c7c67386bb0566337a018c0310e2d09ee239891484370de429785a502ce150468c802c830b1c54189832e806300c411a416986f21952018c031018b1a143854031818a0d8c018824d02d2190c154836d0a5e352c38786c719ce0ae435d87750e8a239462589a882d305a40628363049a00c41c5815f04f6086c3f0813b030a113c15c8b5c830b0db4198416986c600c4367824c818b0e9c3a5852702d20e0c1b18031049a1b3c267821b08e20ccc167815b03ea031406b818503aa0224421870e84371b3c38782b904350e9e0b482a886c709340188363074e190c4f982a90a5e352c4cb88fb0d8e339c1bb83ce874f22c436d876286c709340b489f30ec613744f3403182be1d5c0af803108b224d2018c15f00621f8409d81690c8624bc39d852d0a821d1c35d8ce111a10aa617d87368063057c126892f06c600c415489410e0a339c296871f0ad90aa617d82f0806300c415443638ae60c664208465126d09ee1c087371dc6034c13d81291dca04b20bfc17f0dfd0c5e054817685532104468869b12390a863b9877d19ce0e9c0fd878f075909364d881bd837a3b9c0de824d062e0e044d987b905420b1c1af89bc85430d8c15488e70542134426e8319136d0d8e199873709a22fac16382a10e8e1dd446a86210a1e1464469432f87020d8c3234317837a0c5c41d84f50cbe10c4273832f0f850c5e3dc81bd13661f0c18c831713790846163838302b61b3410887b2862f261c0de81a3137e007e1c4836d0a5e07742688beb1b36109c0b387450e8e05f43ba831711aa187437e8623050a007a3e1c45d10cd1ee60af891e8b2f139c197c7bd01220c1419743b387662f6a18cc33309de19040c8844d012217744fd8f1c859f13bc18c42b3805a07f2150c381071214bc2a08715059e1d1a016c057005a33da0dec9b119c6) (q (ReplayFast.packedGroup 6 0x46622c86d9126103ee08c80fb026e11641db899e826f11644dc40fb8102046407d815b0263148c09882f112860a1c38341318a5a247448f893709ae046a08cc131026e14bc08c86bb0e8e0e2435c8ce703fa337c0ee814f02d306bc11a414f8a8212ac2248700826f04c409b814f035e243a0a7c4d7120504de1c4816902cd04c6040815b02321aec3a3813108b206bc49a4131886a24da082c329031a075207dc0fb020a04c43d081af13dd04c608280fb09ba04c400286e88263041426e80fb11e9041600280fb020a14bc09b410581020014465892115c624b207dc0fb0262053c0828ae313510416002898f034604120a7c131029e2b8c0b583b708b226d20b5c7a512f5053e098800513ba053c26e800513a5053e1b583890a5e053c25f416982f2083c46f41318262116447f41318a5e04c42a084dd120504c60b5811281f704c40b481770102058c04080fa82ef0204002892709ba248a0b4c1690102001448c88c906d214b42a087470d761dd45ea80a9024e19fc048823312e22dc20a7c5410e8e1dd435d814e8263133c040800502623cfc09bc5410e8e1aec3794131899e04dc0b4852f0262133c09b81690a5e15040b5c7470eea3c4c48641698102056c0b1cae31281056e04088d0826f133c04080f70a5e04dc08941318a821d1c35d8130826f15043a386bb023104c650c85b6823328645ce4113800a23ca07bc0051251017e291851b0842017a040c081022604c407b85488227020408c815d09ea044a08cc45d026e11540988118826f117409b41578202237a09bc131026e02020a7c9710cfd04de2918837026e051e21a8878826f13d43a3825b0a121c3208dc387023504c604084f5005903de27480f6805b005c016411d8fd6277a016c3290059046e15c84be81ef11a41f4408188ba020407b887c81ff1c340c4832901fe13fc0ac8b3103dd046622c887282270ca45864081810203dc364408181ee0204293811307be3d340c58f4b0df613bc083834503e6035c59a806d0672132c5fb4113822604642a484d102be119c293858508ba04ec70b8870823316ac3d441138a92119c268852d1642149c00283990b161c3407f850b02be1f0c1c38113171a217c1cf82771e2618942c282d70ef60a4437385e5062e110a089c0050b161f6207fc70d03120dfa07bc08101ee1c3432d8395065213fc3e98255068e0b343bc40f787820a6407e84ff0a16061c0c084b10b021e6c010408188ba03dc040887c81ef020407b8113000a03fc35d874717d62b8c4e683df13bd044e07b80810226057c0a4845d07321c645c6844e822703dc040800501fe1aec3a3845d17d615241de885281ff2a644358f41132503de040845d106d03c61c388e68103005c0af80f106e21c340c483950a520204190802d099e15043a386bb19ee04ec0e78091093d00b61ca802c810303c400b8081000a26f44d489f305720e1c22784590ce903c64868081802e0204571815e81030204059cf51121d020600b815f00af1da45f54037802e057a018cf510a9100b60c4875103ae095404582cd0d5d00a61668698803b134401b4005805a046c014800505a6009c00e803102be06f402b84cf023a134404040578a5615043a7868f0d1a24ba016c2d3003a057c0028029004e00c429580570706056c016854117d6111c040c4d7126500b6016874680af0b4c00e815f000a00c402b84d7126d015e29585410e8e1aec07b4029800a0b4c00e815f12390016014811b05a6009c002815b0706007401881bd0232135c0598057010102ce41d86a3043202a407f89e681031344013887d0d3e1b1c016c775076500a600282d3004e0074018811909ae1344089899a800b00a4169801d037a00c401381a30236001426b890305a6007401884d109ae06f401381a306f202044f340058a5615043a7868f0d1a23ec29585410e8e1dd435d87450716059c0be85a501e209dc1bc84c1005a02cc6fd8623000904762cb849681031a34682808080530b4c00e81bd004e00c4295811d099e135c268802906da0a9c4cd84970b2e2162014c2d3003a00c408e84d70052265208ec02905a600740de86cf132d00a616382d3004e007401884a906f60d7c08e802904d104761bd8747071e239208dcee7004d0466169801d0ec606f2016c379005903fe34685a702ed02061c4852f04620a04016cce703ba07f4106802c803b009c00e8497107608ac27a863102c60b6c6f0846b0101007600e8027013f056c1c181df058e0e4c15482c080af0c741084029935213444d5401d803a00a448e802911ca00a416980270346027c02b81191336135c07f89a682330b4c01381a30052027c082c05709ba267a04fc0270656265a02bc38906f214bc0ee8541108a059c3a386bb0eea0d0c67b81eb005a19f433f8147013e15ec23c81c70dee1d7420e841b0bd100a600e811911a20464082811b023a199401383330db20dd400e87470d761dd45ea8bb3005219fc054813b0c42179417b8057127d0476013832b02320074497411b8232117400e88408233041416980270346077429785410e8a1d1c673877502320ddc5ed867f065623ec1c48d9b084e337c14286ff0c3204c4162853a8233041429785410e8e1dd435d802706ea2f545d984c9015204ec5ed867f0c4217944b88d9b02320cac19982f713da) (ReplayFast.packedGroup 6 0x5409b8929111a04c4497873b0c5103de062801c805b00b412680c50fca0054451837301ee239c0a0873f010103de01680c5049a1f9400a88a30a5e04c407b89b3062a1cfc213402d818a1f9400a8137005a065c0c68350805b1f940cb833f018a005409b81ad06a20e2c29780c506e600b20d6c1310e15065e06280150323116445b418d854a1452016c3150059055e06281568317093406288e70896228a0c3c6c10e2d0226044810483071a246324161862a0d9c062852f07120b740f8842702f217942678f450885055e692801e82ab0314360801e82633c8c38b4129849e18fc1864125864e1dc2091c467074a07cc09d80d7090e01ac394830d0e6612d208dc45713f904662f580dd0c720552089c525169903c62f88788818f0d1c5e640c58752031204ec42d01161682036cd2b1d8e01b40ff405389a2014a045c141028a23da029c4670f0500de7048d2b00da048a00ec01d0116014c0a88717006e3c8c07889cc806f0074045805309b214ac2a087470eea1aec3a28ce702a21c5c25480f1139a23cc4948689018e0de42608dfb0da6154c01b89dd015218842f280e91326079c093828d013903c626c852b0a821d146738151177a24a2029c08b02be007426c852b0a821d1c35d80fd0e06022c38b815f00be014c089409d87c6320a045c01d0e72136438b852b0a821d3c347809d1e46022c078870b05a612e4081c0db122903c626c852b0a821d3c347861b06c1022e38b805f00b2022c1ff8387137902761b9801d09b214ac2a087470eea19fc2f282d30952005429f809d009a1a245208516809b112c026409d86e6007426c852b0a821d1c3ba867f0bca03c43448cad14720272078c01d09b214ac2a0874f0d1e112c0ab88fb01e20ffa045c7171e4601644f9404d91f612e4468401d8752005401388ab002a22c400e8015004e1c5c045804d01f3225406dc4a10bba091c193826d065a0f8c5fc404d802a009c38b8057111a22fc451804d076e2262026c0d10bea11ec2828e6f01b60e1457f82270206177424d835704fa393408c82b5009a2af2045c01d0a560054446888b0b5a060a029c0fd0e4605f200ec01d00a5017e07e87d480a71c5c1da852b002a014c02f88b11146222c2d6811a80bf005444c4053802a009c38b80d30bea144c09487b702061a640c98202803b1c5c0718349068a1efc09d80d1002a00740298e0503fe049401d814a80a70e4445f403781a617d423d850504ce04b2016c0f316dd00a607c81611c290056773801f005200dc00a4029805200b400a4029803e00a40fb801501a617d40458d410f7a10ec21086f4802b1c4c00a8717005b0bec00f4015835e007c38b8037005214fc0fb853d0e2e007c069834b005a13d41c4852f00a6000c0988091024e03a40fe86c70d76338409d81d516f2005400c8a8f00be060423585ee82631c5c00f808b8a46034c2fa85051a8214440d6402d8712014c1b5852f06262dbc79c8a3a8053007c014802d006f08940be402d8052005c09840298052007c169803704f500a600f83cd0e2614b40988053065200b47a78189099e15043a386bb19c204ec0e78091011600a43cf418586e21d1c350874e83071bc43234053803e060c06780530259060e00f88df012211cc3de85e70672164c2ee83cd1b720f6436a890282fb17d423d817d01a639c20c0c5230f5d05fe1ab82e482fb141437641778aba1e1a0b5c01708a103de1c480f682c7005c156415b849a26ba0a8c1a3004d04de16981848233341c35f40bb9e62085c5aa408586e20524040401f9dce007a040c52f08e2150200fc455003e02140f28005003e02144e280bb010227ac02b811913d10206277819105d608743cc875100ca11341298d28803f007c040808508c6117442d4081835e007c09b808108be2672040c0bb003e020409b81510232015c4d44151800a26444c580050a5e077426b81190ece263a09bc005003e021405d898d1346015c08c89a08103054400fc455003e021405d815b010a020449f8163140e14bc4fe8f1309ba04dc3be4163800a275a0adc15d0aaa1bbc02285f6826f1c9c323410d86262a7200fc01f010a1b2200fc01f023202ea00fc085021a007c22a8a08803f11540d1801f140d04360408085000a043409b8455127504de09b8beb08be24ca09bc92500ae24e208cc3290f2504363a387751a9223543248924810b043404287a8821b1174086808510bd0436086868b0231007e02b801e823302143f1410d810a046207dc1af0a91021605d80e306921efc0a68b2101a20a5c293808101f61d6409680851e12043207dce050f22049205dc0bb0e1503de1c589b2817703ec07480bb026e14bc1c481fd19ce08c405d81370a5e03ec074838903fa339c3828bb706261b1c35d8ce102761d1422e80f7000a215c54c885d0f9a216421a8548826f03dc08cc081063103de05d80fb01ee14bc074838903fa1b1c6738705023217640028459131504661c4836b0a5e03a40fe8ce70e0a0e8c16486c681ef02ec07b815101020462098c45908aa24c207bc081017604dc07b813102c50546040891c829f060c0a8413781021e9448a40bb81f603a409b815b0a5e0e240fe8ce70e0a239405d8836826f03ec0ad852f01d20e240fe8ce70e0a04dc472868d11cd04de3d288de81f71f9438580fb0e2d)))) (q (q (ReplayFast.packedGroup 6 0x29478889e11222284c50884670c4a00a412140a5800a3c444c084f5014902c600289c0814b091405d8750813f01540964027803a15247a680271e95022629a8696810b00144b5402d81f60076016809f003900b6788802c810314e446b402d803a0cdc018801d010200b425080851b3d00b6002801d0062020402b86830652282c016807f048e17741968612805b001407f89450a660774016841b0fae1e345084081800a007407f80310102015c4a284a1010a1a2c00284a112a5020600e80ff0062015c04080890d16028e00289ac81030e4c0ef838504f21664040808e805b09e41c2802c811f00144c04089800a115c49e40858a4e0ca412482d5048e17747af80d704da0cb404783e314f60294222408195d2091c10a807c803b01ac793801d13623b9c03585211e4e00744e6849100d60074793886b098e24a203cc00514ad01ae0028a5700ad017e00289e080a738341018027868a1b5a00ec01d07da001400e81891e9e1c3408384ff0a1614a40298677004e18dc06e8a1108ce189402f8d810aee111409d83c3140a122426983e10b45017e002867714221c3429484ff06523d3c0c4806b00c204fc0eb8347099e1e9c09140278e1a13fc1948f4f03120e540134053800a015c22b8a0a809b0014508402989a62812013c029061601ac1a38d8103e50076788801d003f00144a2401d80a613d46c380051382014c27a804d1b0e001427a815d0a4a0e2429981dd06e6015c07582a7057a007c34f868306261b1c36586e50dd6367c01385dd135a19cc33880b11b2200743168a0b0bf602a403d81190f6a07d2029c04d00be01e427b84c7021226f44dc80ed00a501e600289c1009a131c02fcf1100af0014440404d9e220132029c4d3189d01367738031800a27e2013c385022613d40ae814f0112181200fc2bd070e0e7434f401d8dca0a3a00cc6410ff100561a28202800b00540628019033e001200ac3a90062006400a80c5003a007c08e4015818a00c40138015003e03144e688ab035224a2018c01f0fcd009e00f802711e5007e01880c50e2e013400f84cf00a6148c00e8015004e00640cb84e30282280c39e84690c42292424e8283009206540b6873b026a06a43858bef07261d0a029c0530d62007a029c0c5006201345718015117d013600f80270e9200c40628015004e222a018c45d003e00c41be882a8063117400f816909ae21e200fc0c5003e00c40268057018a1c5c291801501ee0b3c460404d80620dc4062801f0e2e005400c8053009a050404083b50185015e3ca8514809b031400a88bf118202143f5888c8063031400f8027003203dc48787eb0a5a23442a087450c82339c02b88de803f0ea400f804d08ba031441588710146112c018404d80f2007c062816904d21d1c19484f5018a0d04649401f804e0dcc47d801f1116013402f8f5101b61522026c0270032031439b804d020202ca00fc0190726031400f80b3048e2ba412582150bfa1eaa059c02711bd028e062882b0352210203cc027018a117436f405f818a20dc47280c111a1014e062844b00a622fa013c02702a2028c02f84e313a5017e38b80b30032061c02f80b30262009c0a880a3131201e400c80c5125214bc1c4884502ce11f40748179021a259a059c0b3004e006405181510e3902ce051802702a224a40598019004e028c0a880790e2e1284062868b132502ce01380a302a221aa051c019004e1c5c051805f0166128403c80db03d2152206dc31500320314144874f0d1e0cec1e385608147028c00c80270e2e036c0a8810281b7028c18c40b38032009c38b80db00be117406280b281b7028c01380c3818a13ec4a040b389f621f2051c0270e2e028c06880c500f20c5429783890972149c05980c309c62fbc0b040c3818a109a059c027018a01e425c8234814703140138079062a0e24297845d040221e203cc019092a006401381510f521c5c06d896c80af0e4c0fc402788ba009a011c2790726166403e82790726166468682530046025414d4027818a015c00a8019004e03e438b405790560064062801f00ae077c08a886a80af05a400c80c5003e09e41c2805710fa00b6292815d022613d40618393029e1b445178104803301e405981a3003200b40af80c5031626fc47385150a5a1aec3a3819d07961504320846f137901e605180b30e2e006401689bf00f219ec3e140b38032028c0b4889f1ea200b2051c0c5003a00643e14079803200b40af80c509f626f2014c1891c21006622e802d02be0dcc06280a30e2e01e40718137028e007401480b30a2a1b0c3bf867f0bca060400c800b037e08d20a3c0c50a5a20dc28a86bb0e8e1aa209bc0c5005a057c0d182d302e204dc0c140e380f200b40af80c501461c2c1c3826b0a5a1d24314407994da028c016815f00f2016406288710a5a0df43144079818a00b40af80a309f61c5c0d1887d13e60e1c0f880e30f7e0d742f2801d068a2fe403c8a0e826f05140a0890c81470644773802d02be028c09b838708ba031400a801f0e6e20dc0c28146826f031400a87a8814700b4062813702ae1c5c3ee801d0722028c4604137805a057c062871702aa22fc789877f07521a3c458868d0d822262016c02d123e00b406287e5002a04dc44689290a5a063446885150d761d1c39d8540831b00b429680c50fca) (q (ReplayFast.packedGroup 6 0xbc09641df83be326c0c78ca283bf06dc0d08c96815b017c056808e83931ef40becdb901f903c628f854d029e153c3db8d1d0092075a057c0af111a03ac2b2876c815f03ac34380f111320ea445883890eda05f441586a50d8e1aec2fa81c9094217d464280af0b622b4434a41c981d61db428f888b0982153405487b682fb1db4078889901d6147c06985f5190a02bc22185b1083e18042ce817c81e322541d488b101e2228c15c827701d607242fd82aa81e303ac3b68687039229042f080f0806b187c01a41c7984e071c619401d803a15220eecc2f031e30e20edc18f186d05b624c816c83b3001c1ed41d789e23c1a0eacc831816045c62440df80ee037a0c1c183187901c62dd807083a7074c6518cab0322326a0e9c1d3035a071c64b41d39942065464c4023882e008a0e7c40b0045072e2068022838f102401141c188c2008a0dfc453004506f62038022836f101401141b58822008a0d9c4db004506be2008022835b0ff401141a987f6008a0d0c3f90045067e1fb8022832f0fd4011419587e6008a0c8c3f10045063e1f78022831b104c0114157881e008a083c2c7020d05361ca8156828f0e540a3401987260062045c08b085904de0a6813682ff0d1c0bf418b9e9e07b20c3c1210fd904ce0e0813282ef15ac0bb401380261f020c1c4030045046608c80c482db3a5c07c416b9b6e11a4262416589c2008a0aecc17022e314203bc0770045055622d802282a3119c0b64149811a021c010409980c6026209ac1d9036a1db208dc11b004503de01180f70ede0bba091c58f1ab104761f080228117068c045411b9e7a30841fd8cb8820f0c7c5ee40c18182037a07ec1550045039609183da802f0ea476980fd0f5a072c0b58017065e02ce03f80b2802f3b4c0e5801701fa1eb43b680c1053205ac26680e500be2bec06140e5872e03f414c816b0f5a0bf4157827904fe039207cc6d50045027e1e280238046180c04f40af8bea184a056c31b0829027e04f8903015e02b422389d2815b008c04f8903015e13c4056835b126d02b608388b7140602b44f384b90d06008c30480af813e240c08388b71406008c50080ad13ce02bc4e98739026a1a0c2d48936815f280c08388b7013e240c50080ad13ce0db423384d5004614841c182c7063e059449b81dd0a662ef4363872b0eea1bdc20c80af027638fc17a8e970c421a0424185e5085210f44fe40af80461a1c26a838902f608f431b821f0c42166c4ba40ad813e240c1d58022813f027c1d489e6813f041c45b8a030046027c43c80ad015e274c28a86b90d7a339c3968bbd06de24dc08d8a00815f0de40578a0114661ae435e8ce70e5a2ef448989370c4219e4171899f0e3603e2057c02309e202bc08dc5390772046a056c879116e02b449b88b710f204744e98975000604fc4cf869b020226e208ec3790282057407cc9b9020225d2056c37907122ef44ab84b9015a1b1c18989d310ee267a04fc379020e22dc501811d133e027c07c8937177a255c25c86c7062621dc4e940f9804614e434387850aca10e44fe83d5085d027e5018107116e04740ed80230d0603e449b853905623b4404f89fd140205241d6411d8046054434180f9126e3b4c15889b9016a27f207cc023071214cc0bd811d0f162b9c50089d30276147427880f905cd054601186d913fa147c0a885bf0da6050c3b98a0119ce13c45de8d7d126d054601185e50d0e29044ba414988ce1b0c0c141079e22008a057c93706d60e240118687015e27f428f82f90a161f5c36386bb09823d04054834d133d027e29c81a30b2a240c0a1810706260e5432d8203040a064c07a8021029214e404f8439045a15120a4cf151335041e08381a30a721a1c2d48439192a0c7c2a241078a721a0c768899f14023c4477a876d0286240a07cc5010a8d03de0a88407082631b2071c839109e211c09a88488183021418a80d6800b001407180f90292041a002c00501ee03020c2cef50059060e29881b282e30f6467583d682db106c37c848082b317ec3ed415782960c1c010415582ae05540ac8c308133095c04c4169831e0b440d040b3818a02cc36c80a0813b05a42e5408b813a022c4744169867a01245f0416784de0bfc13a416180620e1c058415f82b60af407640f7828603da0aec79d0e1105660ab83f91875055e0aa840f07ee30ca0aac41308220d52099c493026505465ff84051805053e2818e1a828f052c5628020827f0c6c163839503c20e0417187a3045e18ac03d8551036d04de14985390a4215fc0ac8699042504d626a8315028a0972098c3830f95048e2c4858f0c250476299817b0b050016002890a823300143d84115800a161a089c00516a1043600288a0821300145064107800a22f2082c00513e1040e00289f481ff001450940fb800a22ba07cc005115103de00289da81db00144e540eb800a230a071c0051111037e002889281b700144be40d7800a2592062c00512a5030e00289108183001447840bb800a25e2059c00511b902860028976808700145054023800a2812000c00115d20e4c12585fd0f5617cc57a40018e46028402181df070a00042b1802280871c8c1238043052a0d4c05081211591010e39180a115d209e41c980010536158c021807d01be078c3ac40018bca17cc0008022814b043c0164029800a) (ReplayFast.packedGroup 6 0xe00080030d060e32009cefb0001003e3438000801718ec5764001811e002c03c800100ad002e19a8030800300a4075801501620004341808f048e0c9c2ee8177148209b4308859100f9000604780eb002a02c41c9800b003e14d41b6802100f2015c12380010146003c163831b139e05e40fd86c719ce177400c8775046209cc00980c3097a04c2007c36d0016007c0758021001e0e844ab870501fe339c04480e905d10006005801f004201e402b800104f21c8c06980e91a06022400786aa802b002c00f836d00f2015c6a586c70eea023c01680a3006e005402f80ad0156030a01bc68314821e142ee85e50bda1854092402d9a961b2c37580f300420ae41db8d910d060562014c091005213bc0164029812217743de80291e3900b62ee81c88027004c051402982fa13d40b6401b807e006a013c18f180d00860058112803b119c26a85ae803701140964017909a027c4274015870e0c5435640139a92010a005c3a9002a005c0188013001601e402b80590186028c05880b50085005600b8013020200540594017802e0404047401780d6004c00587e9002e1a0c03f836314820c9c2ee87cf0be202e431882b6802f002c3f4808f064e177400b82c703a208a447e8699019a06040108e0501ba1eec02e40178016016406181610062004c00e80a3002e0ae405785c100bd005e0ad826b0219004e00e800b0fd2195c0138057002e0164014876d002617b404a85f3006201ec061816100be0c540a0801b075a0c9c05b824f0d7a01d418684c30371006e0a083ad0d761c1c6cf83fe80270074005802700ae00a43b680590186195c0f48013000e032c14e804b008e00f407b814100bd004e0138057002e002c32b8395002606640c9814b00a2015434c80a7053a0a7c093842300360d1c30686010ab218fc2de8abd0471004e0138057072a004c07a80bf040e142c0774013804e015c1ca800b0052016400b8657003a07a4016803700261f1c186831106ae05fc17086910536184c54986670945004e24c80130c1a1ddc2de86010ab601941ec80f8802715a411f8e1d040e004c28484ff130a129201bc02d004e015c00b83bb006e196c71e40378cb60532016c02700ae002c014801703d20c9c2ee8a410c1a00b431f864d0c02156c01b8273010e053201bc49907b2074a016cf3b028d00a632b87e90a4617d4069850501b237cc3e48327029604a2013c01d021e00c400581e90a92195c1ca802901820404036811d19160af4013815e8053043c00581e90a920e54036811d19220c9c04d80df1825009e18a810c801f02bc18a805e80170ea4007801d0016041407680fb00521a0c39c802680530074007800b020a03b407d8f510206155c2f28a410109009e7a881028017003c00580c3003a009c03f80af009a017c19383150c4a0b7c01682c311c203fa013c00b022a003e0478f5106360e5401389cf00d60b1c005801d0932177411484f903fe080c34c85090a1a04e409f80fd030e003c0e9402783260074035831b033a17741148699004e00dc27c87ad172a074a013c06b003a0c6c0ce85dd03260b1c47e800b072a0334013800902de20c41ee84f900da074a013c31b02961774114400b872a0054035818b0cb603d400581530b1a064c2ba400b802a0c9c035818b01ea196c7a88015003a177400581930296052413a844109f2011c09a400b80d6196c1ca82030a1213fc00581ef1c2612c2005c06b072a080c00a85dd03163d44005808d024200dc0ef800f9e0e1edc349400b802a00742ee806b001e3d441ca802904e6002c24c817302ce0f8c11d8bf90eda13e40138190805301ac1ca820309fe196c0c5801509621a640f98047018e17740b3401d872a06247a580410052005400e8091064a1f42020c16300d500a6014806a805b00b426a8145072a0c541b787310d6e02040dd402d862a13541d780c3002a12a40d18477064e13e4649402782ca06cc0844015811e1594020802d030a14e42908027026e1e041d280c9017a047c00a402d808200b4052804f0232015a027c041014a015c027817505162c1c06b80a10176031406d85310c4a0542020c155012601040fb808e8083033c049876d00ae14e4290806103ea0354022804100a607e4343854b07ce19a407c41f9990e30340d88c5883eb015c23f8092819f214c06780928233005c08c40cf819e005c0fb8119823207d20fbc0c908fd024e049815510a5024e04785390a423b243c08213068a03d4362826480a7148429c805280c30184031826312b61e02030c5391c1a080c0308345012507d650a8084805b003c01641f18a3e37ca0f6cc110352325a0e1c1c3031e06a461541c3998a06f461a41bf9e2a070c0df8a0883d717740ef41e393de18944e440118f8a123c2ac81e3002234a20e7cc11036e305a0e5cc03034230020e3cc63031a2ff20d7c1af037a06dc61241af9842063465d41ad837a326a0cdc1bd18f903c60788c3c832f19a40cd40f18352334a068c7bf01a203c20cac1bd187d06460c88ccb032a33020c8c191032a072c0d64191839e06440cb8c3a835b071c6184195835a06bc0ca8c28839f330c66881cf1865079e60c8c9f032e32a20f2c1bd036a33320edc1db198e06a461641db837a076a0f1c55b07a21092002c5df03461a1c00241e1993e063c654402f9d4a))) (q (ReplayFast.packedGroup 6 0x12009c0050006000401b801f00c6071404d895904ae0e5413085db0baa01e400585fe801b00143318003000200340358078801b00140068651003e00e4032830c801b00dc00285b50002003408d81ab00b500160008013003e01ec057800500e9004e00080371c12077a002c1af0356073a001c005006e000c76f8499061900161f380038006000404380170ca2000c00f876d000a004c0118025003a0c340008663006e009c00f801504b2098404b8197057613f400d40278236079c1cd8008803b00540bd8941003a2342012c0030049008e01b8023002a283c04f8a088047007c3b6817b0006009400a80231281004e00b8663003e1db401b801500be009c0bd89410026008e04f893e8027005c331805f002a007c3b68037004e05ec4a086510006000423385c5099e0c340638029090a1cbc3908023012e004a011c11b011206ac2598022805304ec0094005802e198c328865d0006007c3b68d83006e0054267800500be009c0bd89411256031c233809f00521cbc1b784850c8a2482014c7250052070441e4029809e014c48d80a908361962013c0810a9100160018005004b00c40394005803e1db46c18015099e00940bd89411196050c0024025802e194432e8003003e1db46c18037002a133c47c89eb13de0c34063809f02860ec435e872d0bba122c0f18f0d0bf22a2411f40178002077a002c17b1282232c49584670762027c30b4003803e0004001800503d6026a002c003006e001425e803100750016001801f0eda00046c18015002e00943318e7d000a065c026801b01160384648812f031e1d9200dcc67031e31a200bc0030002360c00f801503be00f43318e7d000a07840cb804d0736022c62f818f18b900464e6855713ed001601c85dd061d000e0158001800a00c40018017002a0002001c0150cc600446a34001800200fc01883950406014474b80030612298a000cf0707ae01740308000802f001400a8059005d001600a800f00d6001432e86511722351c02280210052110c28484ad0661001600d800f002e007c02a8027007e012400280ae804f003c00a80e4802f00dc00f8257002a2e4474b8037003e000c00b81c504e1006e00a801b001e0392006c027035206f463d4005801a001200bc257060a1a74335400d801a06940d881a918f100360028043034e30240d08c06800700dc0014005839601a40d48c6e8007007c03d8033000601f43b64003802a01ec0068033009a000c00f8005064615246f8804100e20c7c1df807d002e072a019c07b1be2010403880050602011c0018015003e0c8c2a482fd063e19840068e97008a01841ed83cf0ae215642ad8601054602bc071807702ba07540e5859f0b8e1d543a98d31021600cc1208c1a800b005400f807b001a000c74b8005008a174c0308549101a0ea4057815501c5001600a801f00f600346f8804d00fa1db45ca8005038d01f6007806b00420164221825700f9010600f800f002a01ec305807d086e0102006ce97026600341c1810680d306340e54047811a31040d48cd6800701ec6f88015025a01141ed855d08ea3a94095800300d2020c1f58047008a039203dc3e703bd005e03b884f1092005c00e882e80eb02140c6819a804f009c602406d831a06b202dcc11005606dc2da8c168097305c0d08c128087308c0d08c248083095c0188028807b322c0c78c88805707b40c781bd18250096012818f036e32fa012ccbb034232e200ccdaf0c2100460108028801300240c781bd183d002660e81a9196d001e0048007038600646a38021172201143db8011004a00a2008c011000e06d407840258cc6002200cc011000e06d400a80f08023001c0048c35033e03c40088663188500460038c35033e03c400481c30022011400a8b9080231a0c00880210f6e00a2008c0070386002461a819f01e200546a34009800e002461a81a1187d00260c681a919a9001e0048007036e0652004c0070b6a00dc1e181e50305001e003808f0126024400480111b7232d45928019007a0f9c21f8c81195e016c36e86e11a621acc01584a9009612ec02185b307d63a5c6388c471966372401285710ab2088469482d30c6900ae00c843f195e36e465a83e71902016c3718dad008207342498c5518e2045c09e4019836a3362008c0190013001c0478ccf00f616d2003c08f01262c9464e85cd0096004403a8009000e34a4015855907aa1234036409397d22ee42c485788123023c6158c3f003316242da8d2f000e0f6c0218018811f0634615805502ae30f202ac03700a90046008869280ab0054020cd2b011e0f9201ec03d00820154695808f8ab20762046c1a1031a30e2044c1dd037a06a4664406580ca388a043c08718e900d632e85d70069021e0c78c72807712f401d839503260d92042cc05036e3022000c1f1000102060df800080ff0344000407d83ae000203dc56f000101e668e800080eb05c4000406d813a0002035c14f0001018623f800080bf16a4000405d8afa000202cc5650001015e158800080ab1d0400040539d920002028ccef0001013e77a8000809b1e04000404b8a6e0002023c5430001010e2728000808313cc000403d89da000201bc4eb000100c629c8000805b153c00040298a9a0002010c51f0001007e27b80008033000429b8ecf0c9605aa00ac4f10001) (q (ReplayFast.packedGroup 3 0x1c00180670031001e000866903be001600086670cd200540028055009606a40c68ca2800b048c309400380da073a000c01f015e00dc00285b50cc6197400180011b06007c00a800d000e01fc02b825701ce005c04c81db03ce009c2eb82fb046e19e417b801112d1001e006800900de007c01b8303000200142da86630026079c32e81db0ca2000c33c8007066201640b44009800200dc00285b50cc60034328865d0006005400b8009001611d401085d10662337421940098002001400986510cba000c6c18015069e0e4c0048475000a19440018021000217441988cdd0069002625681110bea210c00440178bba) (ReplayFast.packedGroup 0 0x7802d006e001400086690cce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23165 : (runProg 6 (evenMask 217) (s23165,get4 s23165 0) p23165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h39 h40 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s23165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4554 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1828,Z6755,Z1828,Z1828⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R Z166 u20 20),(R (R Z4897 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1083 93),Z6084,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,Z7383,Z2156,Z2156⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z343,(R Z5151 u100 100),Z343,Z343⟩,⟨(R u91 Z1396 91),(R (R Z6296 u16 16) u80 80),(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R u109 Z2314 109),Z3591⟩,⟨⟨Z539,(R (R (R Z5411 u20 20) u63 63) u127 127),Z539,Z539⟩,⟨(R u93 Z1531 93),Z6442,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4734,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),Z5962,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1906 109),Z6829,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946⟩,⟨⟨(R u65 Z221 65),Z4974,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z6134,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2185,(R (R Z7454 u16 16) u80 80),Z2185,Z2185⟩,Z3352⟩,⟨⟨Z380,Z5236,Z380,Z380⟩,⟨(R u91 Z1445 91),(R (R Z6326 u16 16) u80 80),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u109 Z2359 109),Z3656⟩,⟨⟨Z560,Z5474,Z560,Z560⟩,⟨(R Z1629 u16 16),Z6498,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2578 49),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4783 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z958 u20 20) u27 27),Z6006,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R Z1973 u104 104),Z6872,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u124 (R u91 Z3035 91) 124)⟩,⟨⟨Z277,(R (R Z5046 u63 63) u127 127),Z277,Z277⟩,⟨(R (R Z1224 u20 20) u56 56),Z6182,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2224,Z7734,Z2224,Z2224⟩,Z3456⟩,⟨⟨Z471,(R (R Z5297 u63 63) u127 127),Z471,Z471⟩,⟨(R u29 Z1477 29),Z6362,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2458 u16 16) u46 46),Z3741⟩,⟨⟨Z595,(R (R Z5580 u63 63) u127 127),Z595,Z595⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113),Z4318⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4816 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z6048,Z1025,Z1025⟩,⟨(R u40 Z2043 40),(R (R Z7195 u16 16) u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u124 Z3094 124)⟩,⟨⟨Z296,(R Z5092 u100 100),Z296,Z296⟩,⟨Z1336,(R (R Z6236 u16 16) u80 80),Z1336,Z1336⟩,Z2257,Z3503⟩,⟨⟨Z500,(R Z5345 u20 20),Z500,Z500⟩,⟨(R u93 Z1498 93),Z6398,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2510 113),Z3813⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5646 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u39 Z1770 39),Z6638,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2708 113),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5806 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,Z6773,Z1832,Z1832⟩,(R u120 Z2877 120)⟩,⟨⟨Z175,Z4916,Z175,Z175⟩,⟨Z1108,Z6094,Z1108,Z1108⟩,⟨(R Z2161 u46 46),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R Z350 u103 103),Z5172,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u91 Z1408 91),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u109 Z2318 109),Z3617⟩,⟨⟨(R u91 Z544 91),Z5432,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1556 29),(R Z6458 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2551 113),Z4007⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4744,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z5976,Z923,Z923⟩,⟨Z1930,Z6841,Z1930,Z1930⟩,(R u124 Z2975 124)⟩,⟨⟨Z247,Z4986,Z247,Z247⟩,⟨Z1158,Z6146,Z1158,Z1158⟩,⟨Z2189,(R (R Z7460 u16 16) u80 80),Z2189,Z2189⟩,Z3373⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5246 u63 63) u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u124 (R u91 Z1449 91) 124),(R (R Z6334 u16 16) u80 80),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,Z2382,Z3707⟩,⟨⟨Z569,(R (R Z5493 u63 63) u127 127),Z569,Z569⟩,⟨(R (R Z1653 u80 80) u88 88),Z6528,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2588 49),Z4211⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4788 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,Z6014,Z968,Z968⟩,⟨(R u40 (R u39 Z1981 39) 40),(R (R Z7068 u16 16) u80 80),(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,(R u124 Z3082 124)⟩,⟨⟨Z284,Z5060,Z284,Z284⟩,⟨(R u93 Z1286 93),Z6194,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z7739,Z2238,Z2238⟩,Z3463⟩,⟨⟨Z478,(R Z5314 u20 20),Z478,Z478⟩,⟨(R u93 Z1486 93),Z6374,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2483 u80 80) u104 104),Z3760⟩,⟨⟨Z606,Z5602,Z606,Z606⟩,⟨Z1734,Z6578,Z1734,Z1734⟩,(R (R Z2651 u20 20) u56 56),(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4828 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,(R Z6056 u88 88),Z1035,Z1035⟩,⟨(R u109 Z2110 109),Z7239,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3098 124)⟩,⟨⟨Z300,Z5116,Z300,Z300⟩,⟨Z1348,(R Z6246 u88 88),Z1348,Z1348⟩,Z2272,Z3533⟩,⟨⟨Z504,(R Z5366 u20 20),Z504,Z504⟩,⟨(R u29 Z1502 29),Z6412,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2514 113),Z3843⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5718,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6656,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z2757 u56 56),(R Z4515 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4603,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5846 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u40 Z1836 40),(R (R Z6783 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨⟨Z184,(R (R Z4942 u20 20) u100 100),Z184,Z184⟩,⟨Z1117,(R (R Z6112 u16 16) u80 80),Z1117,Z1117⟩,⟨Z2176,(R (R Z7435 u16 16) u80 80),Z2176,Z2176⟩,Z3319⟩,⟨⟨Z354,(R (R Z5186 u63 63) u127 127),Z354,Z354⟩,⟨(R u91 Z1412 91),(R (R Z6309 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u109 Z2322 109),Z3633⟩,⟨⟨(R u91 Z548 91),Z5437,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1582 93),(R Z6470 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2555 113),Z4080⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4753,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,(R Z5984 u88 88),Z929,Z929⟩,⟨Z1943,Z6849,Z1943,Z1943⟩,(R u124 Z2988 124)⟩,⟨⟨Z263,(R (R Z5011 u63 63) u127 127),Z263,Z263⟩,⟨(R Z1196 u88 88),Z6154,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,(R Z7505 u88 88),Z2199,Z2199⟩,Z3424⟩,⟨⟨(R u1 Z420 1),(R Z5268 u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u124 Z1454 124),(R (R Z6346 u16 16) u80 80),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u45 (R u39 Z2393 39) 45),Z3715⟩,⟨⟨Z579,(R (R Z5520 u63 63) u127 127),Z579,Z579⟩,⟨(R (R Z1658 u80 80) u88 88),Z6544,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2602 113),Z4235⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4794 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z979 91),Z6022,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u39 Z1996 39),(R (R Z7076 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3086 124)⟩,⟨⟨Z288,(R (R Z5072 u63 63) u127 127),Z288,Z288⟩,⟨(R u93 Z1299 93),Z6206,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,Z7776,Z2243,Z2243⟩,Z3488⟩,⟨⟨Z489,(R Z5321 u20 20),Z489,Z489⟩,⟨(R u93 Z1490 93),Z6382,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2487 u80 80) u104 104),Z3765⟩,⟨⟨(R Z613 u80 80),(R Z5610 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1755,Z6586,Z1755,Z1755⟩,(R u124 (R u120 Z2659 120) 124),Z4343⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4858 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1039,Z6064,Z1039,Z1039⟩,⟨(R u109 Z2122 109),Z7278,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3103 124)⟩,⟨⟨Z314,Z5122,Z314,Z314⟩,⟨Z1354,Z6258,Z1354,Z1354⟩,(R u124 Z2280 124),Z3546⟩,⟨⟨Z508,(R (R Z5375 u20 20) u100 100),Z508,Z508⟩,⟨(R u29 Z1506 29),Z6426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2522,Z3868⟩,⟨⟨(R Z720 u80 80),Z5733,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1820,Z6666,Z1820,Z1820⟩,(R u120 Z2772 120),Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4671 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5954,Z883,Z883⟩,⟨Z1871,(R (R Z6792 u16 16) u80 80),Z1871,Z1871⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z191 u100 100),(R (R Z4965 u63 63) u127 127),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1142 u88 88),(R Z6122 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2180,(R (R Z7446 u16 16) u80 80),Z2180,Z2180⟩,Z3333⟩,⟨⟨(R u40 Z363 40),Z5209,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u91 Z1440 91),(R (R Z6316 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u109 Z2326 109),Z3642⟩,⟨⟨(R u91 Z555 91),(R Z5464 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1606,(R Z6478 u88 88),Z1606,Z1606⟩,Z2574,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4768 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z5992,Z933,Z933⟩,⟨Z1968,Z6854,Z1968,Z1968⟩,(R u124 Z3028 124)⟩,⟨⟨Z270,(R (R Z5028 u63 63) u127 127),Z270,Z270⟩,⟨Z1203,(R (R Z6173 u16 16) u80 80),Z1203,Z1203⟩,⟨Z2212,Z7688,Z2212,Z2212⟩,Z3451⟩,⟨⟨Z455,Z5278,Z455,Z455⟩,⟨(R u124 Z1459 124),(R Z6354 u88 88),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u109 Z2412 109),Z3733⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6552,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2612 113),(R Z4292 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4803 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,Z6038,Z1018,Z1018⟩,⟨(R u40 (R u39 Z2035 39) 40),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,(R u124 Z3090 124)⟩,⟨⟨Z292,(R Z5079 u20 20),Z292,Z292⟩,⟨Z1322,Z6218,Z1322,Z1322⟩,⟨Z2249,Z7818,Z2249,Z2249⟩,Z3496⟩,⟨⟨Z496,(R (R Z5330 u20 20) u100 100),Z496,Z496⟩,⟨(R u93 Z1494 93),Z6390,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2506 113),Z3799⟩,⟨⟨(R Z617 u80 80),Z5632,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1761 u100 100),Z6596,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u120 Z2667 120),Z4380⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),Z6076,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2146,Z7344,Z2146,Z2146⟩,(R u62 Z3169 62)⟩,⟨⟨Z331,Z5142,Z331,Z331⟩,⟨Z1358,Z6276,Z1358,Z1358⟩,(R Z2290 u100 100),Z3559⟩,⟨⟨Z512,(R Z5398 u20 20),Z512,Z512⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6434,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2526 49),Z3876⟩,⟨⟨(R Z746 u16 16),(R (R Z5746 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u40 Z1824 40),Z6694,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2785 u126 126),Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4556 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z773 u80 80),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u40 Z1829 40),Z6758,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z167 u20 20),Z4906,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1095,Z6086,Z1095,Z1095⟩,⟨(R Z2157 u46 46),(R (R Z7402 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3264⟩,⟨⟨Z347,(R (R (R Z5156 u63 63) u100 100) u127 127),Z347,Z347⟩,⟨(R u91 Z1400 91),(R (R Z6298 u16 16) u80 80),(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u109 Z2315 109),Z3613⟩,⟨⟨(R u91 Z541 91),(R Z5421 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1532 93),(R Z6452 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2531 49),Z3983⟩⟩,⟨⟨⟨Z35,Z4736,Z35,Z35⟩,⟨Z920,(R (R Z5970 u16 16) u80 80),Z920,Z920⟩,⟨(R u109 Z1917 109),Z6830,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u62 Z2952 62)⟩,⟨⟨(R u65 Z227 65),(R (R Z4978 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z6136,Z1148,Z1148⟩,⟨Z2186,(R (R Z7455 u16 16) u80 80),Z2186,Z2186⟩,Z3353⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5237 u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z6328 u16 16) u80 80),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,(R u109 Z2360 109),Z3671⟩,⟨⟨Z565,Z5475,Z565,Z565⟩,⟨(R Z1630 u16 16),Z6500,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2579 49),Z4194⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4784 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u20 20),Z6008,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1974 u104 104),Z6877,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u124 Z3079 124)⟩,⟨⟨Z281,(R (R Z5050 u63 63) u127 127),Z281,Z281⟩,⟨Z1254,(R Z6188 u88 88),Z1254,Z1254⟩,⟨Z2235,Z7735,Z2235,Z2235⟩,Z3458⟩,⟨⟨Z472,(R (R Z5302 u63 63) u127 127),Z472,Z472⟩,⟨(R (R u29 Z1483 29) u61 61),Z6364,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2467,Z3756⟩,⟨⟨Z599,(R Z5598 u100 100),Z599,Z599⟩,⟨Z1712,Z6564,Z1712,Z1712⟩,(R u113 Z2617 113),Z4319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,Z6050,Z1029,Z1029⟩,⟨(R u40 Z2045 40),(R (R Z7196 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u124 Z3095 124)⟩,⟨⟨Z297,Z5093,Z297,Z297⟩,⟨Z1341,Z6238,Z1341,Z1341⟩,Z2260,Z3505⟩,⟨⟨Z501,(R Z5346 u20 20),Z501,Z501⟩,⟨(R u93 Z1499 93),(R Z6402 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2511 113),Z3816⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5708 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z6640,Z1789,Z1789⟩,Z2731,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5810 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z6779 u16 16) u80 80),Z1833,Z1833⟩,(R u120 (R Z2887 u104 104) 120)⟩,⟨⟨Z178,(R (R Z4920 u63 63) u127 127),Z178,Z178⟩,⟨Z1111,Z6102,Z1111,Z1111⟩,⟨(R Z2162 u46 46),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z351 u103 103),Z5173,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u91 Z1409 91),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u109 Z2319 109),Z3618⟩,⟨⟨Z545,(R Z5433 u100 100),Z545,Z545⟩,⟨(R u29 Z1567 29),(R Z6460 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2552 113),Z4016⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4750 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z5978,Z924,Z924⟩,⟨(R u40 Z1936 40),Z6843,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u124 Z2976 124)⟩,⟨⟨Z255,(R (R Z4990 u63 63) u127 127),Z255,Z255⟩,⟨Z1172,Z6148,Z1172,Z1172⟩,⟨Z2193,(R (R Z7468 u16 16) u80 80),Z2193,Z2193⟩,Z3375⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5259,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1451,(R (R Z6336 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2383 45),Z3708⟩,⟨⟨Z573,(R (R Z5498 u63 63) u127 127),Z573,Z573⟩,⟨(R Z1655 u80 80),Z6534,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2589 49),Z4212⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4789 u20 20) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z6016,Z969,Z969⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,(R u124 Z3083 124)⟩,⟨⟨Z285,Z5062,Z285,Z285⟩,⟨(R u93 Z1287 93),Z6196,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,Z7748,Z2239,Z2239⟩,Z3464⟩,⟨⟨Z483,(R Z5316 u20 20),Z483,Z483⟩,⟨(R u93 Z1487 93),Z6376,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2484 u80 80),Z3762⟩,⟨⟨Z607,Z5603,Z607,Z607⟩,⟨Z1735,Z6580,Z1735,Z1735⟩,(R (R Z2652 u20 20) u60 60),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4837 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z6058,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2115 109),Z7248,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3100 124)⟩,⟨⟨Z308,(R Z5117 u100 100),Z308,Z308⟩,⟨Z1349,Z6252,Z1349,Z1349⟩,(R u124 Z2274 124),Z3540⟩,⟨⟨Z505,(R Z5368 u20 20),Z505,Z505⟩,⟨(R u29 Z1503 29),Z6414,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2515 113),Z3854⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5719,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1815 u100 100),Z6658,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u120 Z2763 120),(R Z4516 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4619 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5856 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1837 40),(R (R Z6784 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨Z188,(R Z4947 u20 20),Z188,Z188⟩,⟨Z1119,Z6114,Z1119,Z1119⟩,⟨Z2177,(R (R Z7437 u16 16) u80 80),Z2177,Z2177⟩,Z3320⟩,⟨⟨Z356,(R (R Z5198 u20 20) u100 100),Z356,Z356⟩,⟨Z1413,(R (R Z6310 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2323 109),Z3635⟩,⟨⟨(R u91 Z550 91),(R (R Z5442 u63 63) u127 127),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6472 u88 88),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2556 113),(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z5986,Z930,Z930⟩,⟨(R Z1949 u46 46),Z6850,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2992⟩,⟨⟨Z264,(R Z5014 u100 100),Z264,Z264⟩,⟨(R Z1197 u88 88),Z6156,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z7552,Z2209,Z2209⟩,Z3427⟩,⟨⟨(R u65 Z434 65),(R Z5270 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1455 124),(R (R Z6348 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2395 45),Z3716⟩,⟨⟨Z580,(R (R Z5541 u63 63) u127 127),Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2603 113),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4798 u20 20) u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z980 91),Z6024,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u40 (R u39 Z2031 39) 40),(R (R Z7078 u16 16) u80 80),(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,(R u124 Z3087 124)⟩,⟨⟨Z289,(R Z5074 u20 20),Z289,Z289⟩,⟨Z1307,Z6208,Z1307,Z1307⟩,⟨Z2244,Z7777,Z2244,Z2244⟩,Z3489⟩,⟨⟨Z491,(R Z5322 u20 20),Z491,Z491⟩,⟨(R u93 Z1491 93),Z6384,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2490 49),Z3793⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1756,Z6588,Z1756,Z1756⟩,(R u120 Z2661 120),Z4351⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4859 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u88 88),Z6066,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u39 Z320 39),(R (R Z5126 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1355,Z6266,Z1355,Z1355⟩,Z2281,Z3547⟩,⟨⟨Z509,(R (R Z5376 u20 20) u100 100),Z509,Z509⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6428,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2523 49),Z3873⟩,⟨⟨(R Z721 u80 80),(R (R Z5737 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1821,Z6676,Z1821,Z1821⟩,(R u120 Z2773 120),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4691 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),Z5956,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6815,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z192 u100 100),(R Z4969 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1143 u88 88),Z6128,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2182,(R (R Z7447 u16 16) u80 80),Z2182,Z2182⟩,Z3337⟩,⟨⟨Z365,Z5211,Z365,Z365⟩,⟨(R u91 Z1441 91),(R (R Z6321 u16 16) u80 80),(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u109 Z2328 109),Z3644⟩,⟨⟨Z556,(R Z5466 u100 100),Z556,Z556⟩,⟨Z1624,(R Z6484 u88 88),Z1624,Z1624⟩,Z2575,Z4148⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4770,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5994,Z934,Z934⟩,⟨Z1969,Z6863,Z1969,Z1969⟩,(R u124 (R u91 Z3029 91) 124)⟩,⟨⟨Z273,Z5036,Z273,Z273⟩,⟨Z1204,(R (R Z6174 u16 16) u80 80),Z1204,Z1204⟩,⟨Z2217,Z7691,Z2217,Z2217⟩,Z3452⟩,⟨⟨Z459,Z5279,Z459,Z459⟩,⟨(R u29 Z1468 29),(R Z6356 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2421 109),Z3735⟩,⟨⟨(R Z588 u16 16),Z5566,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113),(R (R (R Z4310 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4804,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1019,(R (R Z6042 u16 16) u80 80),Z1019,Z1019⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R Z7191 u16 16) u80 80),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,(R u124 Z3091 124)⟩,⟨⟨Z293,(R Z5081 u20 20),Z293,Z293⟩,⟨Z1323,Z6222,Z1323,Z1323⟩,Z2251,Z3498⟩,⟨⟨Z497,(R Z5331 u20 20),Z497,Z497⟩,⟨(R u93 Z1495 93),Z6392,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2507 113),Z3800⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5633,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1762 u100 100),Z6598,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u124 Z2669 124),(R Z4382 u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z4875 u63 63) u127 127),Z163,Z163⟩,⟨(R u93 Z1076 93),Z6078,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2150,Z7353,Z2150,Z2150⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z332,(R (R Z5147 u63 63) u127 127),Z332,Z332⟩,⟨Z1359,Z6282,Z1359,Z1359⟩,(R u45 Z2302 45),Z3566⟩,⟨⟨Z519,(R (R (R Z5402 u20 20) u63 63) u127 127),Z519,Z519⟩,⟨(R u93 Z1527 93),Z6436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2527 49),Z3877⟩,⟨⟨(R Z747 u16 16),(R Z5754 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u40 Z1825 40),Z6696,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2787,(R (R Z4551 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4564 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),(R (R (R Z5782 u63 63) u100 100) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u40 Z1830 40),Z6769,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u120 Z2868 120)⟩,⟨⟨Z172,Z4910,Z172,Z172⟩,⟨Z1099,Z6090,Z1099,Z1099⟩,⟨(R Z2158 u46 46),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u62 Z3280 62)⟩,⟨⟨(R Z348 u103 103),Z5158,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u91 Z1406 91),(R (R Z6300 u16 16) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u109 Z2316 109),Z3614⟩,⟨⟨Z542,Z5422,Z542,Z542⟩,⟨(R u93 Z1534 93),(R Z6454 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2532 49),Z3990⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,(R (R Z5972 u16 16) u80 80),Z921,Z921⟩,⟨(R Z1920 u103 103),Z6833,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u65 Z233 65),Z4980,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z6142,Z1154,Z1154⟩,⟨Z2187,(R (R Z7457 u16 16) u80 80),Z2187,Z2187⟩,Z3357⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5238,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1447 91),(R (R Z6330 u16 16) u80 80),(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u109 Z2362 109),Z3675⟩,⟨⟨Z567,(R (R Z5480 u63 63) u127 127),Z567,Z567⟩,⟨(R Z1631 u16 16),Z6508,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u49 Z2586 49),Z4195⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4785 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z6010,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1975,Z6991,Z1975,Z1975⟩,(R u124 Z3080 124)⟩,⟨⟨Z282,(R Z5057 u20 20),Z282,Z282⟩,⟨(R Z1278 u27 27),Z6190,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2236,Z7736,Z2236,Z2236⟩,Z3460⟩,⟨⟨Z475,(R (R Z5306 u63 63) u127 127),Z475,Z475⟩,⟨(R u93 Z1484 93),Z6366,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2473,Z3758⟩,⟨⟨Z600,Z5599,Z600,Z600⟩,⟨Z1723,Z6574,Z1723,Z1723⟩,Z2628,Z4327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,Z6052,Z1030,Z1030⟩,⟨(R u40 Z2048 40),(R (R Z7201 u16 16) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u124 Z3096 124)⟩,⟨⟨Z298,(R (R Z5101 u63 63) u127 127),Z298,Z298⟩,⟨Z1342,Z6240,Z1342,Z1342⟩,Z2269,Z3528⟩,⟨⟨Z502,(R Z5347 u20 20),Z502,Z502⟩,⟨Z1500,Z6408,Z1500,Z1500⟩,(R u113 Z2512 113),Z3823⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5710 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6644,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2734,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5838,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1834,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1834,Z1834⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z179,(R (R Z4936 u63 63) u127 127),Z179,Z179⟩,⟨Z1114,Z6106,Z1114,Z1114⟩,⟨Z2170,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2170,Z2170⟩,Z3317⟩,⟨⟨(R Z352 u103 103),(R (R Z5177 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1410 91),(R (R Z6306 u16 16) u80 80),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u109 Z2320 109),Z3619⟩,⟨⟨(R u91 Z546 91),Z5434,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6466 u88 88),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u113 Z2553 113),Z4023⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4751,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z5980,Z926,Z926⟩,⟨(R u40 Z1937 40),Z6845,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u124 Z2986 124)⟩,⟨⟨Z261,Z5005,Z261,Z261⟩,⟨Z1193,Z6150,Z1193,Z1193⟩,⟨Z2197,(R (R Z7473 u16 16) u80 80),Z2197,Z2197⟩,Z3417⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5261,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u124 Z1452 124),(R (R Z6340 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 (R u39 Z2384 39) 45),Z3710⟩,⟨⟨Z574,(R (R Z5502 u63 63) u127 127),Z574,Z574⟩,⟨(R (R Z1656 u80 80) u88 88),Z6536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2590 49),Z4219⟩⟩,⟨⟨⟨Z88,(R Z4790 u20 20),Z88,Z88⟩,⟨(R u91 Z970 91),Z6018,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z7073 u16 16) u80 80),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R u124 Z3084 124)⟩,⟨⟨Z286,(R Z5063 u100 100),Z286,Z286⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6198,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2240,Z7749,Z2240,Z2240⟩,Z3465⟩,⟨⟨Z486,(R (R Z5317 u20 20) u100 100),Z486,Z486⟩,⟨(R u93 Z1488 93),Z6378,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2485 u80 80) u104 104),Z3763⟩,⟨⟨Z611,(R (R Z5607 u63 63) u127 127),Z611,Z611⟩,⟨Z1736,Z6582,Z1736,Z1736⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4334⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4849 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),Z6060,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2116 109),Z7251,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u39 Z309 39),Z5118,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1350,Z6254,Z1350,Z1350⟩,Z2275,Z3542⟩,⟨⟨Z506,(R (R (R Z5372 u20 20) u63 63) u127 127),Z506,Z506⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6416,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2516 113),Z3861⟩,⟨⟨(R Z718 u80 80),(R (R Z5724 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1817 u103 103),Z6660,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2764 120),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4620 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5886,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,(R (R Z6786 u16 16) u80 80),Z1838,Z1838⟩,Z2893⟩,⟨⟨(R Z189 u100 100),(R (R (R Z4951 u20 20) u63 63) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1138,Z6116,Z1138,Z1138⟩,⟨Z2178,(R (R Z7443 u16 16) u80 80),Z2178,Z2178⟩,Z3323⟩,⟨⟨Z359,(R (R (R Z5207 u20 20) u63 63) u127 127),Z359,Z359⟩,⟨Z1425,(R (R Z6312 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2324 109),Z3639⟩,⟨⟨Z551,(R Z5454 u100 100),Z551,Z551⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6474 u88 88),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2557 113),Z4088⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4758 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,Z5988,Z931,Z931⟩,⟨Z1957,Z6851,Z1957,Z1957⟩,(R Z2997 u126 126)⟩,⟨⟨Z267,(R Z5015 u100 100),Z267,Z267⟩,⟨(R Z1198 u88 88),Z6162,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,Z7618,Z2210,Z2210⟩,Z3434⟩,⟨⟨(R u65 Z440 65),(R Z5271 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1457 124),Z6350,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 (R u39 Z2397 39) 45),Z3718⟩,⟨⟨Z581,(R Z5544 u100 100),Z581,Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6548,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2604 113),(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z6030,Z985,Z985⟩,⟨(R u40 (R u39 Z2032 39) 40),Z7158,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,(R u124 Z3088 124)⟩,⟨⟨Z290,(R Z5075 u20 20),Z290,Z290⟩,⟨Z1309,Z6210,Z1309,Z1309⟩,⟨Z2246,Z7782,Z2246,Z2246⟩,Z3491⟩,⟨⟨Z492,(R (R (R Z5326 u20 20) u63 63) u127 127),Z492,Z492⟩,⟨(R u93 Z1492 93),Z6386,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2494 49),Z3794⟩,⟨⟨Z615,Z5618,Z615,Z615⟩,⟨(R Z1759 u100 100),Z6590,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u124 Z2663 124),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4861 u100 100),Z141,Z141⟩,⟨(R Z1041 u88 88),Z6068,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2133,(R (R Z7298 u16 16) u80 80),Z2133,Z2133⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z328,(R Z5138 u100 100),Z328,Z328⟩,⟨Z1356,Z6270,Z1356,Z1356⟩,(R u124 Z2284 124),Z3550⟩,⟨⟨Z510,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z510,Z510⟩,⟨(R u29 Z1508 29),Z6430,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2524 49),Z3874⟩,⟨⟨Z722,Z5738,Z722,Z722⟩,⟨Z1822,Z6680,Z1822,Z1822⟩,(R u120 Z2776 120),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4707 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z905 u20 20),Z5958,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6819 u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z193 u100 100),Z4972,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1144 u88 88),Z6130,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2183,(R (R Z7448 u16 16) u80 80),Z2183,Z2183⟩,Z3339⟩,⟨⟨(R u40 Z369 40),(R (R Z5221 u63 63) u127 127),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u91 Z1442 91),(R (R Z6322 u16 16) u80 80),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u109 Z2356 109),Z3649⟩,⟨⟨(R u91 Z557 91),(R Z5467 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1627 u16 16),Z6494,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2576 49),(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z5996,Z936,Z936⟩,⟨(R Z1971 u104 104),Z6864,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 Z3033 124)⟩,⟨⟨Z275,Z5037,Z275,Z275⟩,⟨Z1209,Z6178,Z1209,Z1209⟩,⟨Z2219,Z7696,Z2219,Z2219⟩,Z3454⟩,⟨⟨Z460,Z5280,Z460,Z460⟩,⟨(R u29 Z1469 29),Z6358,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2433 u103 103) u127 127),Z3737⟩,⟨⟨Z593,(R (R Z5571 u63 63) u127 127),Z593,Z593⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113),(R (R (R Z4312 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4806,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,(R (R Z6044 u16 16) u80 80),Z1023,Z1023⟩,⟨(R u40 (R u39 Z2039 39) 40),(R (R Z7192 u16 16) u80 80),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,(R u124 Z3092 124)⟩,⟨⟨Z294,(R Z5083 u20 20),Z294,Z294⟩,⟨Z1327,Z6224,Z1327,Z1327⟩,Z2253,Z3500⟩,⟨⟨Z498,(R Z5335 u20 20),Z498,Z498⟩,⟨(R u93 Z1496 93),Z6394,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2508 113),Z3810⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5637 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1763,Z6630,Z1763,Z1763⟩,(R u124 (R u120 Z2672 120) 124),Z4403⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4888 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),Z6080,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2151,Z7356,Z2151,Z2151⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨Z334,(R Z5148 u100 100),Z334,Z334⟩,⟨(R u91 Z1394 91),Z6284,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3582⟩,⟨⟨Z525,(R Z5403 u20 20),Z525,Z525⟩,⟨(R u93 Z1528 93),Z6438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2528 49),Z3878⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5760 u63 63) u100 100) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1826,(R (R Z6749 u16 16) u80 80),Z1826,Z1826⟩,(R u120 Z2817 120),(R (R Z4552 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z776,(R (R Z5801 u63 63) u127 127),Z776,Z776⟩,⟨(R u40 Z1831 40),Z6770,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u120 Z2871 120)⟩,⟨⟨Z173,(R Z4911 u100 100),Z173,Z173⟩,⟨Z1107,Z6092,Z1107,Z1107⟩,⟨(R Z2159 u46 46),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z5164 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u91 Z1407 91),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u109 Z2317 109),Z3615⟩,⟨⟨Z543,(R (R Z5430 u63 63) u127 127),Z543,Z543⟩,⟨(R u29 Z1555 29),(R Z6456 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3999⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4741 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z5974,Z922,Z922⟩,⟨Z1924,Z6839,Z1924,Z1924⟩,(R Z2970 u60 60)⟩,⟨⟨Z244,(R Z4981 u100 100),Z244,Z244⟩,⟨Z1155,Z6144,Z1155,Z1155⟩,⟨Z2188,(R (R Z7459 u16 16) u80 80),Z2188,Z2188⟩,Z3359⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5240,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u124 (R u91 Z1448 91) 124),(R (R Z6332 u16 16) u80 80),(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,(R u109 Z2364 109),Z3677⟩,⟨⟨Z568,Z5488,Z568,Z568⟩,⟨(R Z1632 u16 16),Z6524,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2587 49),Z4203⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4786 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z967 91),Z6012,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1976 u104 104),Z7022,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u124 Z3081 124)⟩,⟨⟨Z283,Z5058,Z283,Z283⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6192,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2237,Z7738,Z2237,Z2237⟩,Z3462⟩,⟨⟨Z477,(R Z5313 u20 20),Z477,Z477⟩,⟨(R u93 Z1485 93),Z6368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2482 u104 104),Z3759⟩,⟨⟨Z605,Z5601,Z605,Z605⟩,⟨Z1733,Z6576,Z1733,Z1733⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4328⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4825 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R Z6054 u88 88),Z1031,Z1031⟩,⟨(R u45 Z2084 45),Z7238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3097 124)⟩,⟨⟨Z299,(R (R Z5114 u63 63) u127 127),Z299,Z299⟩,⟨Z1347,Z6242,Z1347,Z1347⟩,(R u124 Z2271 124),Z3531⟩,⟨⟨Z503,(R (R (R Z5351 u20 20) u63 63) u127 127),Z503,Z503⟩,⟨(R u29 Z1501 29),Z6410,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2513 113),Z3830⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6654,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u62 Z2754 62),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4600,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5842 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1835 40),(R (R Z6782 u16 16) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨⟨Z181,(R Z4939 u20 20),Z181,Z181⟩,⟨Z1116,(R (R Z6110 u16 16) u80 80),Z1116,Z1116⟩,⟨Z2171,(R (R Z7434 u16 16) u80 80),Z2171,Z2171⟩,Z3318⟩,⟨⟨Z353,(R (R Z5182 u63 63) u127 127),Z353,Z353⟩,⟨(R u91 Z1411 91),(R (R Z6308 u16 16) u80 80),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u109 Z2321 109),Z3620⟩,⟨⟨Z547,Z5436,Z547,Z547⟩,⟨(R u93 Z1581 93),(R Z6468 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2554 113),(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4752 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,(R Z5982 u88 88),Z927,Z927⟩,⟨(R u40 Z1940 40),Z6846,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u124 Z2987 124)⟩,⟨⟨Z262,Z5007,Z262,Z262⟩,⟨(R Z1195 u88 88),Z6152,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,(R (R Z7481 u16 16) u80 80),Z2198,Z2198⟩,Z3422⟩,⟨⟨(R u1 Z408 1),(R (R Z5267 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1453,(R (R Z6344 u16 16) u80 80),Z1453,Z1453⟩,(R u45 Z2386 45),Z3712⟩,⟨⟨Z575,Z5516,Z575,Z575⟩,⟨(R (R Z1657 u80 80) u88 88),Z6542,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2591 49),Z4227⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4792 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z6020,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z7075 u16 16) u80 80),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,(R u124 Z3085 124)⟩,⟨⟨Z287,Z5066,Z287,Z287⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6200,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2242,Z7754,Z2242,Z2242⟩,Z3467⟩,⟨⟨Z488,(R Z5318 u20 20),Z488,Z488⟩,⟨(R u93 Z1489 93),Z6380,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2486 u80 80) u104 104),Z3764⟩,⟨⟨(R Z612 u80 80),(R Z5608 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1737,Z6584,Z1737,Z1737⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4336⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4850,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),Z6062,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2121 109),Z7259,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u39 Z310 39),Z5121,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1353,Z6256,Z1353,Z1353⟩,(R u124 Z2278 124),Z3545⟩,⟨⟨Z507,(R (R Z5373 u20 20) u100 100),Z507,Z507⟩,⟨(R u29 Z1505 29),Z6422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2521 113),Z3866⟩,⟨⟨(R Z719 u80 80),Z5732,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u40 Z1819 40),Z6662,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2770,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4655,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5942,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1842,(R (R Z6787 u16 16) u80 80),Z1842,Z1842⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z190 u100 100),Z4957,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1140,Z6118,Z1140,Z1140⟩,⟨Z2179,(R (R Z7444 u16 16) u80 80),Z2179,Z2179⟩,Z3328⟩,⟨⟨(R u40 Z360 40),Z5208,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R Z6314 u16 16) u80 80),(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,(R u109 Z2325 109),Z3641⟩,⟨⟨(R u91 Z554 91),(R (R Z5463 u63 63) u127 127),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1593 93),(R Z6476 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2558 113),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4767 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z5990,Z932,Z932⟩,⟨Z1967,Z6853,Z1967,Z1967⟩,Z2999⟩,⟨⟨Z268,(R (R (R Z5020 u63 63) u100 100) u127 127),Z268,Z268⟩,⟨(R Z1199 u88 88),Z6170,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,(R Z7643 u88 88),Z2211,Z2211⟩,Z3439⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1458 124),Z6352,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2409 109),Z3719⟩,⟨⟨Z585,(R Z5545 u100 100),Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2605 113),(R Z4260 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1017,Z6034,Z1017,Z1017⟩,⟨(R u40 (R u39 Z2034 39) 40),(R (R Z7173 u16 16) u80 80),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,(R u124 Z3089 124)⟩,⟨⟨Z291,(R (R Z5078 u20 20) u100 100),Z291,Z291⟩,⟨Z1321,Z6216,Z1321,Z1321⟩,⟨Z2247,Z7785,Z2247,Z2247⟩,Z3495⟩,⟨⟨Z495,(R Z5329 u20 20),Z495,Z495⟩,⟨(R u93 Z1493 93),Z6388,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2505 49),Z3795⟩,⟨⟨(R Z616 u80 80),(R (R Z5624 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1760 u100 100),Z6592,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u124 (R u120 Z2665 120) 124),Z4378⟩⟩,⟨⟨⟨Z159,(R Z4862 u100 100),Z159,Z159⟩,⟨(R u29 Z1044 29),Z6074,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2136,(R (R Z7305 u16 16) u80 80),Z2136,Z2136⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z329,Z5141,Z329,Z329⟩,⟨Z1357,Z6272,Z1357,Z1357⟩,(R u124 Z2287 124),Z3555⟩,⟨⟨Z511,(R Z5385 u20 20),Z511,Z511⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6432,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2525 49),Z3875⟩,⟨⟨Z724,(R (R Z5742 u63 63) u127 127),Z724,Z724⟩,⟨(R u40 Z1823 40),Z6690,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2779,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4708 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),Z5960,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1905 109),(R Z6820 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2942⟩,⟨⟨(R u1 Z195 1),Z4973,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),Z6132,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2184,(R (R Z7452 u16 16) u80 80),Z2184,Z2184⟩,Z3351⟩,⟨⟨(R u40 Z372 40),(R (R Z5234 u63 63) u127 127),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R (R Z6324 u16 16) u80 80),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,(R u109 Z2357 109),Z3651⟩,⟨⟨(R u91 Z558 91),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1628,Z6496,Z1628,Z1628⟩,(R u49 Z2577 49),Z4156⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4774 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z957 u20 20) u27 27),Z6004,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R Z1972 u104 104),Z6869,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u124 (R u91 Z3034 91) 124)⟩,⟨⟨Z276,(R (R Z5041 u63 63) u127 127),Z276,Z276⟩,⟨Z1215,Z6180,Z1215,Z1215⟩,⟨Z2223,Z7699,Z2223,Z2223⟩,Z3455⟩,⟨⟨Z466,(R (R Z5284 u63 63) u127 127),Z466,Z466⟩,⟨(R u29 Z1475 29),Z6360,(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2435,Z3739⟩,⟨⟨Z594,(R (R Z5576 u63 63) u127 127),Z594,Z594⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113),Z4314⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4812 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1024,Z6046,Z1024,Z1024⟩,⟨(R u40 Z2041 40),(R (R Z7193 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u124 Z3093 124)⟩,⟨⟨Z295,(R (R (R Z5087 u20 20) u63 63) u127 127),Z295,Z295⟩,⟨Z1330,Z6228,Z1330,Z1330⟩,Z2255,Z3501⟩,⟨⟨Z499,(R (R Z5342 u20 20) u100 100),Z499,Z499⟩,⟨(R u93 Z1497 93),Z6396,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2509 113),Z3811⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5642 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1765,Z6636,Z1765,Z1765⟩,(R u49 Z2682 49),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4893 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),Z6082,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2152,Z7357,Z2152,Z2152⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨Z340,(R Z5150 u100 100),Z340,Z340⟩,⟨(R u91 Z1395 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u109 Z2313 109),Z3589⟩,⟨⟨(R Z536 u27 27),(R (R (R Z5407 u20 20) u63 63) u127 127),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1529 93),Z6440,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2529 49),Z3879⟩,⟨⟨(R Z771 u80 80),(R Z5768 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1827,Z6754,Z1827,Z1827⟩,(R u120 Z2820 120),(R Z4553 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23165 ok23165)
