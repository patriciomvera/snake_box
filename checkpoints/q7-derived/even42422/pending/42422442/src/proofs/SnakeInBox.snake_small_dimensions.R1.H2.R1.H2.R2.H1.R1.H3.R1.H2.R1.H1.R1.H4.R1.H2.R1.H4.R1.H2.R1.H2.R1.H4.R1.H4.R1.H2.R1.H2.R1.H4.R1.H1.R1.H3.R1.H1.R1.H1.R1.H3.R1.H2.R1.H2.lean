import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 792724804888477732) (lf 57349)) (node (lf 7181017131) (lf 85764591550480) (lf 7181017131) (lf 7181017131)) (node (lf 57729259987013) (lf 7896071253637961613364) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 7969624018563054534664) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 40134926016521) (lf 3219847) (lf 882806687403638840) (lf 40134926016521)) (node (lf 131954281685166) (lf 918844280247222288) (lf 131954281685166) (lf 131954281685166)) (node (lf 1062970472097464516) (lf 9372081006510169096264) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107185) (lf 891787498379329544) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 7896107269240841109532) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 1130494775464869902) (lf 5973401685) (lf 5973401685)) (node (lf 16443580601) (lf 828739302619283468) (lf 16443580601) (lf 16443580601))) (node (node (lf 103914386137229) (lf 1135007172595253302) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 6641611587432091074604) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 107763951951940) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 9076536755975767752724) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3162451) (lf 7305793448880598712356) (lf 1335443)) (node (lf 11068532865973856010252) (lf 100059182333968) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 9372026952319524274228) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 6789068426640514777096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 85766403489808) (lf 891820483728162884) (lf 1155085)) (node (lf 64325255864357) (lf 1144031961552699408) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 9372081014206750490710) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 9002983960264349253640) (lf 16577880275) (lf 16577880275))) (node (node (lf 98966516703378) (lf 112163272884264) (lf 98966516703378) (lf 98966516703378)) (node (lf 1007677) (lf 819749693805658152) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 85222083919892) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 6051198666989325418510) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 1144019869408149568) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 7527172396562072010796) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 891794095449096212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 127554355527716) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1135001672419213328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972888033719779464) (lf 8855401025763917086774) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298240007368015970476) (lf 792723703497785352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835717) (lf 112163272884240) (lf 130855037943876) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 6641602571436743295004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 1130504670667014152) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 8559928838321111941132) (lf 16980549861) (lf 16980549861))) (node (node (lf 117657878806662) (lf 1135001675037114412) (lf 117657878806662) (lf 117657878806662)) (node (lf 1466523) (lf 963869282075574312) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 137998776270870) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388927) (lf 7969732108252646506510) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026919682161262724) (lf 112161125466188) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 7379508373079091216430) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 138005084799056) (lf 16577798375) (lf 16577798375)) (node (lf 3440941) (lf 90170020102166) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617434119) (lf 3375473) (lf 1044926379995037734) (lf 2617434119)) (node (lf 131403519221903) (lf 1144013269854748688) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 9371909865326282195008) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 1062946278210371592) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 783712101566103580) (lf 1062977062656868432) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 9297942725255005323292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 698140415009931276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 6789140486433576091660) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261056277933637652) (lf 900818892459933748) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389107741) (lf 1080973869248479272) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1071946881670430756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 9530114062) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707295297670) (lf 138551552344148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 7896125293534955274286) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960214593576) (lf 1130537662727225452) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522875) (lf 107762206408726) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 7969741127546529169444) (lf 1106053)) (node (lf 15772000427) (lf 819740897712504848) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 7896107282434980642868) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 5534662808028219293704) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960357789828) (lf 3441021) (lf 107764488110136) (lf 109960357789828)) (node (lf 7717953587) (lf 1144024264971190288) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 9002902895471056437256) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1946329107) (lf 1144000075715338268) (lf 1946329107) (lf 1946329107)) (node (lf 3825655849) (lf 7896125283639350624284) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 10403037198) (lf 1777879) (lf 1777879)) (node (lf 135256306679992) (lf 7969876222341210996748) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 157236471513110) (lf 900825483422752832) (lf 157236471513110) (lf 157236471513110)) (node (lf 8523341871) (lf 7895990184446622285868) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 118759068229720) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 1098975076034707476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3539285) (lf 107763145932836) (lf 872488965)) (node (lf 130303739125901) (lf 5637472272) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485861384) (lf 8855301946572114755638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057823949) (lf 7969660047360073564168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740152582149) (lf 94562496643088) (lf 972885277557784644) (lf 24740152582149)) (node (lf 93091568025198314593337364) (lf 774704900767809564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226405969936) (lf 1130481580922486792) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68727329415253) (lf 9076842994153359736840) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 117658683621416) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 963864884028997672) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130531059751780372) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 792716007318929422) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29139809902597) (lf 918844288233209928) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575601) (lf 9298059827641410191404) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 891820488761327684) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 9002983966861419020308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 882802295128490022) (lf 13221601413)) (node (lf 61026049810447) (lf 918829986595848208) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044953874296242312) (lf 7527172407557188288576) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574827) (lf 90169080578056) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828891447050372) (lf 117658683621392) (lf 1062958370958999622) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 7527046286976412385308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 137997836746760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980596) (lf 792714907673067532) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1543675913) (lf 864786796906020910) (lf 1543675913) (lf 1543675913)) (node (lf 2056347) (lf 918834384642424872) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 1130533258909286422) (lf 16980353229) (lf 16980353229)) (node (lf 140204511707326) (lf 9076536752677232869390) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 56628540153895) (lf 963882476215304259) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115943860034904130) (lf 7379517380278345973806) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 1130531064315183192) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 828759098526203926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 134151559610406) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 100061195714576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 828737103596027912) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898505) (lf 864780749122306076) (lf 16375513168) (lf 44531361898505)) (node (lf 135802102669479) (lf 7896017197248293535772) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 882790748511567884) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 8560027917512914272268) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 107214463991860) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 963882476215304232) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 96768164585510) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174537) (lf 1080981565829988419) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 963865983540953134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 16846274670) (lf 16175145189) (lf 16175145189)) (node (lf 3440961) (lf 972859988790345750) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 972874287541846052) (lf 1597573)) (node (lf 1417261) (lf 85767544340496) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 7896125296833490157620) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162339885) (lf 6789041405042750504968) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13422895236) (lf 3359103) (lf 1044936275599687736) (lf 13422895236)) (node (lf 16308936883) (lf 1135019264605519888) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 9372026965513663807564) (lf 16040648847) (lf 16040648847)) (node (lf 1990771) (lf 1062924286098538504) (lf 1990771) (lf 1990771))) (node (node (lf 5704491029) (lf 95668450738216) (lf 5704491029) (lf 5704491029)) (node (lf 4362543145) (lf 963856087936303132) (lf 4362543145) (lf 4362543145)) (node (lf 761939) (lf 738675560972320788) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 972854491232206860) (lf 2056315) (lf 2056315))) (node (node (lf 1573020) (lf 105564055699520) (lf 1573020) (lf 1573020)) (node (lf 17114341567) (lf 7896017206044386557996) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 138004682637422) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 7969822183543728963604) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 9002902910864219226148) (lf 1409392645)) (node (lf 130304812916909) (lf 139646432772112) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906183) (lf 7896107283534492270646) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057627309) (lf 6789077433839769534472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143932933) (lf 100066497314832) (lf 1107993268392165444) (lf 42333143932933)) (node (lf 134702591025331) (lf 864776894657396764) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 1130485978969063432) (lf 5704933395) (lf 5704933395)) (node (lf 13724936101522781798484) (lf 134149546344456) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 450583) (lf 783720904101576748) (lf 450583) (lf 450583)) (node (lf 1548459) (lf 819750793317302312) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 738675561106538518) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 675618014800035854) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274414891845003001860) (lf 963880277192015939) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118384) (lf 8855355984270085161004) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 1130534361507938372) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 134150351650836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3228009) (lf 11812519974) (lf 1105927)) (node (lf 11142328850567594852366) (lf 1144009971319816208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 9298059838636526469184) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 7969741112153366380552) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 138549404860432) (lf 118760544075846) (lf 1171471)) (node (lf 31339772698647) (lf 9297933718055750565916) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 81373255860236) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972877321) (lf 963865983540813870) (lf 5972877321) (lf 5972877321)) (node (lf 4362575917) (lf 900825483422728232) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 16845553686) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 96766553358350) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 1135019269370642508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 7896071250339426730030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 16846094424) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 7231952421693516349462) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 12349472824) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1144014369366392848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 1080973869248577608) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851336) (lf 900827138327379996) (lf 129756868477016) (lf 1225023080250851336)) (node (lf 7010591510958326464662) (lf 7527091322972686172188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 972862741059141644) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 90169349013516) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1279072873654419468) (lf 1135006073083625524) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12684992669) (lf 117653516222504) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 972868789379727398) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 82473304375316) (lf 3162383) (lf 3162383))) (node (node (lf 57728185999397) (lf 1144031964036055126) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 9298122879135705120814) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 5460866824533992112136) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 10066984982) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 7305739405685070168100) (lf 1597575)) (node (lf 11068316684945203691532) (lf 1144000075715018768) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166948361) (lf 1135006070466052148) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016824868412175078228012) (lf 5534689829625983565832) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722763) (lf 3506559) (lf 127555697705016) (lf 9597722763)) (node (lf 1482805) (lf 138546787287056) (lf 1482805) (lf 1482805)) (node (lf 15973531790) (lf 1144031961552699476) (lf 15973531790) (lf 15973531790)) (node (lf 7986896947) (lf 9127460872) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516339626131) (lf 109962102112296) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 138000521658388) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 8707836057283482812428) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 963875879145463872) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 7527091331768779194412) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 2056368) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 7305793440084505690132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 8707836070477622345764) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 918828887084204048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502109321) (lf 7896125297933001785398) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127393965) (lf 7969669054559328321544) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017446539126980612) (lf 109955995164688) (lf 118760409858116) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 963856087935942684) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 1130494775062216712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101521842143284) (lf 6124958620587021942796) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5838921751) (lf 900814488306286627) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 1144009971319816232) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 882790749182656534) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529086) (lf 792723703900438542) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436549) (lf 1135017065582231619) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 8855401020266358947884) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 13288824902) (lf 7986798663) (lf 7986798663)) (node (lf 3457321) (lf 7305649325995941199894) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 107763280150566) (lf 4764803079)) (node (lf 97318524477583) (lf 98961684070416) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 963875879145603136) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 828759097586679816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3154239499) (lf 89620666974236) (lf 135253218738246) (lf 3154239499)) (node (lf 65424633258007) (lf 7379481341585722294300) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 10402988040) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880247) (lf 675616915288408076) (lf 16577880247) (lf 16577880247))) (node (node (lf 5973155861) (lf 1144009971319988270) (lf 5973155861) (lf 5973155861)) (node (lf 4094074909) (lf 1080969471201902632) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 828752501791981604) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 101164599672846) (lf 3326211) (lf 3326211))) (node (node (lf 819750800901554310) (lf 117658683621460) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 8855337970971087274030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040680) (lf 1130538761970434152) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 8707691947592964833302) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3277175) (lf 14496956504) (lf 13356032135)) (node (lf 132504104607917) (lf 963875879145439248) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871693) (lf 9298122893429356281928) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695761) (lf 8707745983091911983112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422740499) (lf 85767544659996) (lf 134156257230956) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 7379562406379015110684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 1130537656284774412) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577798361) (lf 96766419140620) (lf 16577798361) (lf 16577798361))) (node (node (lf 10537312397) (lf 918834390481076278) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 1135024762163740712) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 11141341222) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 7305649324896429572116) (lf 3408145) (lf 3408145))) (node (node (lf 10920940896786378440712) (lf 1144046255204073539) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466154191170060422) (lf 8855256909476329340980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 792710509358055432) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 129752439291926) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 6789149506826970382372) (lf 90117)) (node (lf 7181033515) (lf 774704900767711248) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 8855301945472603127860) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 8559919828922833928200) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 4899282953) (lf 3375485) (lf 8560172056890246201400) (lf 4899282953)) (node (lf 131954281685164) (lf 109956800512016) (lf 131954281685164) (lf 131954281685164)) (node (lf 990904631520952460) (lf 963882476215369804) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192074417) (lf 7969885227341442498568) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 1134992876326379548) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 8855337961075482624028) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 96767426281486) (lf 5973401673) (lf 5973401673)) (node (lf 16443449529) (lf 8707691942095406694412) (lf 16443449529) (lf 16443449529))) (node (node (lf 8117414155484147122316) (lf 1135007169977540662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 6715398563727063498796) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 138001864065092) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 90169885884436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3375445) (lf 7969876235535350530084) (lf 1597587)) (node (lf 97318390292645) (lf 105557411561488) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 7379562420672666271798) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639725) (lf 7231790284410349322248) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42332338626571) (lf 107212852920336) (lf 7969885260326791331908) (lf 42332338626571)) (node (lf 64325255864341) (lf 1135039055815114768) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843385361) (lf 698134917183275016) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 118756383326216) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966046916740) (lf 10939433000) (lf 98966046916740) (lf 98966046916740)) (node (lf 516147) (lf 864785690750451752) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 137998642053140) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 792714907807285262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 1144019866924638272) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 900814489111822380) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 1130537659237564472) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 8560181044298291658772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 129753378816036) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 1144008871808172048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044945627757707400) (lf 9298122883533751631926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 6789140484234552836104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552966797) (lf 10939432976) (lf 134153572876356) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 6715389547731715719196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 78074720927756) (lf 16980549813) (lf 16980549813))) (node (node (lf 117659959222418) (lf 1144008874291871788) (lf 117659959222418) (lf 117659959222418)) (node (lf 2056371) (lf 1080962874132037672) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 972862741730230294) (lf 1810637) (lf 1810637)) (node (lf 140204511772910) (lf 8560027918612425900046) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 8412526040113556504708) (lf 112155823800387) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7896017207143898185774) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1269840) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 792724803948953622) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3408241) (lf 118758396592166) (lf 4764917767)) (node (lf 131403384938639) (lf 864791188308672528) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 9298239982621621616704) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 11812274184) (lf 17114718443) (lf 17114718443))) (node (node (lf 95667109314694) (lf 810737553593761820) (lf 1108013059601662032) (lf 95667109314694)) (node (lf 101717107957927) (lf 9371729701549977747484) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 1130494775330652172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 7231862344203410636812) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056277933637640) (lf 918833290969448500) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953559221) (lf 1135017065582231592) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1130537657895387172) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 127552879132686) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 139648916504660) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504451858498) (lf 8855355985369596788782) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145191) (lf 15838961772) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 891795194960723990) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 91270471270436) (lf 1138821)) (node (lf 11745452171) (lf 864776894657298448) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 8855337974269622157364) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 6051171642093026263048) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 109960357789828) (lf 3473789) (lf 7969885253729721565240) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 112155823800336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1062970472097415308) (lf 9298122895628379537484) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990128) (lf 108860778528776) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004465171) (lf 1144021518205829148) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 8855355975473992138780) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384969) (lf 16845488142) (lf 14564384969) (lf 14564384969)) (node (lf 135256306548920) (lf 8707745985290935238668) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 157236471513102) (lf 900827140743299136) (lf 157236471513102) (lf 157236471513102)) (node (lf 1040447) (lf 9297942734051098345516) (lf 1040447) (lf 1040447)) (node (lf 7852630117) (lf 127555161251944) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 11812372500) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 7969885242734605287460) (lf 1409359877)) (node (lf 103915728511141) (lf 117653515862032) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502125765) (lf 9298023804341949300790) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 8559955857719852957704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957921293) (lf 107213926793232) (lf 1044942872669454404) (lf 24740957921293)) (node (lf 93091568025196665124454420) (lf 783712100156768284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396716465226405969936) (lf 698139315229851656) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68727329415221) (lf 127552476479496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 188435) (lf 131952334995496) (lf 188435) (lf 188435)) (node (lf 11585104751533025017898) (lf 1080958476085461032) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056403) (lf 1130537656821645332) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 6789077437138304417806) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 55528894341157) (lf 109962102210632) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559225) (lf 9371846803936382615596) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 107762542051396) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 118757188632596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 96768163971110) (lf 11074183301)) (node (lf 61026049777679) (lf 963865983540641808) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 900825484228100160) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 792724803009429512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828892453707914) (lf 117653516083216) (lf 13288210502) (lf 918828892453707914)) (node (lf 9002857885867424645268) (lf 774704903452196892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 972862740790706184) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 6789068428839538032652) (lf 2023543) (lf 2023543))) (node (node (lf 3825393685) (lf 864786790463569966) (lf 3825393685) (lf 3825393685)) (node (lf 9224227824150015983770) (lf 963870381587218472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1071941933532561430) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 90169483231246) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 1080976068271767619) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 7896026214343152943150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1130533263338471512) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 96767090229270) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 882806693846089784) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 963870381587218448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 9298077857433082495048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 7969822176946659196936) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 864776894858919964) (lf 16509747280) (lf 44531361882121)) (node (lf 100617327796375) (lf 8855247889082935050268) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 1130511268005314572) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 8707601870102859120652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 963869287243235380) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 1080976068271767592) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 138000521805862) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 7231799298206673846292) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999399) (lf 1135024764781297750) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 1135002771931168814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241481) (lf 16375832692) (lf 15638241481) (lf 15638241481)) (node (lf 3473729) (lf 1044917583902015510) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1044931881579905060) (lf 1138823)) (node (lf 24741897609229) (lf 963856087935844368) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 8855355988668131672116) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 7969633025762309292040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1138699) (lf 3383707) (lf 1062950674377605176) (lf 1138699)) (node (lf 12282388627) (lf 1144026463994478608) (lf 12282388627) (lf 12282388627)) (node (lf 15973564614) (lf 9372081008709192351820) (lf 15973564614) (lf 15973564614)) (node (lf 7986913395) (lf 1071931485487497224) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704687637) (lf 98966985670696) (lf 5704687637) (lf 5704687637)) (node (lf 106115288719541) (lf 1080949679992766492) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1130493676355878932) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1044912086343876620) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 105558753960000) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 138005085290612) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 8707691946493453205524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 108862657576996) (lf 2483134469)) (node (lf 130304007577741) (lf 783720896249823248) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125705) (lf 8855337975369133785142) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590605) (lf 7231799291609604079624) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217674757) (lf 105564055535632) (lf 13153992772) (lf 42334217674757)) (node (lf 99517816152213) (lf 900805692213231644) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 738675560167014408) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101522781798452) (lf 5460875833932270125068) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 712727) (lf 810742501865848876) (lf 712727) (lf 712727)) (node (lf 1548443) (lf 900815587817930792) (lf 1548443) (lf 1548443)) (node (lf 1126020867216195738) (lf 747682760361295894) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 9335178535360133824700) (lf 8559964868217642598414) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044026257412) (lf 1080973872671359048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 9298077842039919706156) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 13154607172) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 6125057705276382412822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 828753596270444582) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 819754091852234768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925323) (lf 9371846814931498893376) (lf 1925323) (lf 1925323)) (node (lf 69826438291503) (lf 8560036922513145774088) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140973579) (lf 138546787147792) (lf 127556637229126) (lf 1140973579)) (node (lf 65424767508519) (lf 9371720694350722990108) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1130534357481406472) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 6051207673089068548108) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5973155863) (lf 1135002774548742190) (lf 5973155863) (lf 5973155863)) (node (lf 4362575901) (lf 918839882200645672) (lf 4362575901) (lf 4362575901)) (node (lf 1040479) (lf 747687708499165220) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 1044931880103510030) (lf 3227907) (lf 3227907))) (node (node (lf 100617059360903) (lf 1144026466477916236) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 7527172397661583638574) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 7305739397988488773654) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13154779204) (lf 13355835527)) (node (lf 106114751783085) (lf 900825483422728208) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 1135017065582329928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 882780299124572168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250834952) (lf 918820090991370268) (lf 130856380121176) (lf 1225023080250834952)) (node (lf 9076653869361651925158) (lf 7896026204447548293148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068102) (lf 1130522263121756172) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577896681) (lf 792724803277864972) (lf 16577896681) (lf 16577896681))) (node (node (lf 1279072875734867988) (lf 1144013272338382900) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 16980091053) (lf 131948912214056) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1044926383417786406) (lf 1892515) (lf 1892515)) (node (lf 3211535) (lf 6125057704176870785044) (lf 3211535) (lf 3211535))) (node (node (lf 57727112224777) (lf 1144031961552699459) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 5534653800828964536328) (lf 7449960491) (lf 7449960491)) (node (lf 3178821) (lf 118757322850326) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 7969822192339821985828) (lf 1204363)) (node (lf 11068532865973856059428) (lf 94560953106448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 8855401024664405458996) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091627) (lf 6051198663690790535176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3539327) (lf 129754720993336) (lf 11476770955)) (node (lf 31339638579237) (lf 139646433132560) (lf 31339638579237) (lf 31339638579237)) (node (lf 130855441318030) (lf 1135039055815114836) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577896691) (lf 8560262102494514708488) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 109964249595944) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 9372080982320913285148) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 828747553519894548) (lf 1007711) (lf 1007711)) (node (lf 2056435) (lf 8707908114877520871436) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 7896026213243641315372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 972878684984377400) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 882786896194338836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 8781623046772594769956) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 94563637493776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 8855355989767643299894) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167116) (lf 8559964864919107715080) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049483) (lf 109964249595920) (lf 9076843027138708570180) (lf 95118293049483)) (node (lf 134702591025301) (lf 1134992876326158364) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 96767426232328) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 792711609138135052) (lf 16980549875) (lf 16980549875))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 900818886352863272) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902398014) (lf 6789140487533087719438) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810742502000967812) (lf 1135017070347386952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 9298122878036193493036) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 16845946950) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 7969732112650693017622) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543626759) (lf 3211631) (lf 7969885243834116915238) (lf 1543626759)) (node (lf 131403519221927) (lf 963869282075574288) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 1080969471202066496) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 882802293115224072) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239495) (lf 774708756574732316) (lf 1044953867785797712) (lf 3154239495)) (node (lf 65424633159703) (lf 7527055294175667142684) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 16845438984) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783975) (lf 82472767504396) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155849) (lf 819754099167117364) (lf 5973155849) (lf 5973155849)) (node (lf 8389107765) (lf 918844280247222312) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 1130504672546062372) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 107761669537806) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652258) (lf 117653516222531) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026930679425286276) (lf 9298059828740921819182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 15570526312) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 101165136543766) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3342711) (lf 15570698344) (lf 1122313)) (node (lf 105564995961004) (lf 1080969471201902608) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 9371909869724328706120) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657386792662171728) (lf 9002893888271801679880) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5570224147) (lf 107212853379100) (lf 135255768875116) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 10403020812) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 972874285931233292) (lf 16577798329) (lf 16577798329))) (node (node (lf 12684861589) (lf 100061195821110) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 1144031961552699432) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 16845684774) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 7969732111551181389844) (lf 3440913) (lf 3440913))) (node (node (lf 10920940896786378424328) (lf 1144052854756982908) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 6789032397843495747592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 130851950936086) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 7231871364596804927524) (lf 286725)) (node (lf 90068884478223274941366282) (lf 783712100156669968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 7527172400960118521908) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930661) (lf 8707493781512778776584) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 8707746009480191049784) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1080973869248479248) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 1080976068271833164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057856689) (lf 8560181037701221892104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 9298059818845317169180) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 85221681266702) (lf 5973385289) (lf 5973385289)) (node (lf 15638143161) (lf 101164465455116) (lf 15638143161) (lf 15638143161))) (node (node (lf 157234323701774) (lf 1144014371850010678) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341879) (lf 7527055302971760164908) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 108863463579718) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 828759098391986196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 8560172045895129923620) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 109955994943504) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135164195684672269221896) (lf 7527136373262611120182) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307900154029) (lf 7305577260705321746440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143932939) (lf 10939072528) (lf 8560181070686570725444) (lf 42333143932939)) (node (lf 64324987297813) (lf 1144046255204073488) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513271052884082760) (lf 1130480481410842632) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9224480056519836713138) (lf 8707908112678497615880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 5637693480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516139) (lf 900814488306286632) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 972862741596012564) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 6051207674188580175886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 918844280247222307) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 7896107278036934131756) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547813) (lf 12349300792) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 1044916484390387732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 134151425392676) (lf 10000375941)) (node (lf 1433647) (lf 819750793317302288) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 9371909859828724056118) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007367613317292) (lf 7969732104954111623176) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 774704907278172292) (lf 5637693456) (lf 972886377069412422) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 7084324429206577840156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 1130512367248523272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 5534689831825006821388) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870385950048390) (lf 810743601377476654) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 1135006070465789992) (lf 1400987) (lf 1400987)) (node (lf 2072797) (lf 1044920335768289302) (lf 2072797) (lf 2072797)) (node (lf 1148555360443678910) (lf 8781388847497343172622) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368103) (lf 112163272949836) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 8855247898978539700270) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 2056272) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 6789149499130388987926) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 127554489745446) (lf 4765048839)) (node (lf 131404458745999) (lf 900819985864507408) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132458639373) (lf 918844280784126024) (lf 51132458639373) (lf 51132458639373)) (node (lf 140203773485231) (lf 7231952413996934955016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 15570108496) (lf 9346855575561)) (node (lf 105015777091751) (lf 7084360458003596869660) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 96766419492876) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7305649320498383061004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261056277933621256) (lf 98966985932852) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559213) (lf 1144024264971190312) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 11007123492) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 6051207677487115059220) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 139646433132611) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664485213765386246) (lf 9298077843139431333934) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789404873) (lf 16846258284) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 8560181045397803286550) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 828759099465728036) (lf 1204357)) (node (lf 15772016811) (lf 900805692213133328) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 9298059832039456702516) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 6124958618387998687240) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 109960357789828) (lf 3506557) (lf 108863999754296) (lf 109960357789828)) (node (lf 12282405043) (lf 963882476215304208) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 9371909871923351961676) (lf 13624729743) (lf 13624729743)) (node (lf 132507124957360) (lf 972852292208951304) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1946329093) (lf 94560953106467) (lf 1946329093) (lf 1946329093)) (node (lf 4362543157) (lf 9298077833243826683932) (lf 4362543157) (lf 4362543157)) (node (lf 1777865) (lf 698140415546802196) (lf 1777865) (lf 1777865)) (node (lf 135255501242552) (lf 107761535320076) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1288081174635397134) (lf 918839888039215168) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12953575607) (lf 9371729710346070769708) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 138004279984232) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 7231952420594004721684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 8560181053094384680996) (lf 2483101701)) (node (lf 97318390243469) (lf 131948911853584) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 7527172402059630149686) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091597) (lf 9002677715489687502856) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42333143965709) (lf 95668450738192) (lf 1062957271447371844) (lf 42333143965709)) (node (lf 93091568025198314593222676) (lf 810733698323644444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1130484879457419272) (lf 1728595) (lf 1728595)) (node (lf 68727329300533) (lf 129751499767816) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838659603) (lf 138549404860456) (lf 5838659603) (lf 5838659603)) (node (lf 1564861) (lf 1135001672419213352) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 7231799294908138962958) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 55528357404677) (lf 109956800512067) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953559217) (lf 918828887621337132) (lf 12953559217) (lf 12953559217)) (node (lf 7986815079) (lf 1130531062973005892) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 8707908119275567382548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 1044931881714122790) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 1080959575597105168) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679563) (lf 7896107289032050409536) (lf 1679563) (lf 1679563)) (node (lf 69826572574823) (lf 6789149491433807593480) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980775231620) (lf 131948912074768) (lf 8560262136579375169606) (lf 7527046286980775231620)) (node (lf 1499191) (lf 7895981168451274506268) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1044920334828765192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975260759) (lf 666609716033650700) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972877333) (lf 918829992434565166) (lf 5972877333) (lf 5972877333)) (node (lf 1548349) (lf 1080963973643681832) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 1107970730551590934) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 792724803412082702) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 1080976073842098252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9297978763947629002798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 1071975468972752984) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 1107982275423682582) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 1044936280431722552) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 1080963973643681808) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 9371864833728054919240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 8560117987306438590472) (lf 17114718383) (lf 17114718383))) (node (node (lf 1224988445433233416) (lf 900805692213190684) (lf 8707908156658962727000) (lf 1224988445433233416)) (node (lf 105015642742935) (lf 9297969746852769595420) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 85221547048972) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 8781388846397831544844) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 963869282075697204) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1135019264605519912) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 828753601303609382) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 675621313334919188) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241161) (lf 1135024762163740739) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052551) (lf 1144009971320127534) (lf 14430052551) (lf 14430052551)) (node (lf 16175145161) (lf 16846323828) (lf 16175145161) (lf 16175145161)) (node (lf 3506497) (lf 1062931982679932950) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 11812503588) (lf 1204359)) (node (lf 59926403964941) (lf 1080949679992307728) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 963869282075836468) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016824881924623630630988) (lf 8559928836122088685576) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1006739467) (lf 3408255) (lf 12348686392) (lf 1006739467)) (node (lf 16308953267) (lf 117653516222480) (lf 16308953267) (lf 16308953267)) (node (lf 13557612686) (lf 1080981565829988436) (lf 13557612686) (lf 13557612686)) (node (lf 7852679219) (lf 1098953083654373384) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465157) (lf 100066497314856) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639157) (lf 8855401011470265925660) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 747682760227078164) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 1062926485121794060) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 963875879145439267) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 9297969755648862617644) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 138005219508342) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 9002839851673342902292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 11006509092) (lf 4630618117)) (node (lf 130304812884133) (lf 819749693805658128) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 9298059833138968330294) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 7305586267904576503816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 105557613084688) (lf 8560262135479863541828) (lf 42334217805837)) (node (lf 134702322573461) (lf 918820090991149084) (lf 134702322573461) (lf 134702322573461)) (node (lf 102158438002440724053245970) (lf 1130493675550572552) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781667380) (lf 5534662810227242549260) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5838921751) (lf 819749701120606252) (lf 5838921751) (lf 5838921751)) (node (lf 2056381) (lf 918829986595848232) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 96767426347030) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 82472901722126) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 1080973869248479299) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 9371864818334892130348) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 16845930564) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 6789140491931134230550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 101166210285606) (lf 1543577607)) (node (lf 97318524510375) (lf 900818886352863248) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663115) (lf 7896125303430559924288) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 9002758780282980319240) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140973575) (lf 139648916504592) (lf 129755660517446) (lf 1140973575)) (node (lf 65424767508503) (lf 6641611578635998052380) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130537656016338952) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783987) (lf 792716007184711692) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825377289) (lf 1135002771931029550) (lf 3825377289) (lf 3825377289)) (node (lf 8389140541) (lf 105558753935400) (lf 8389140541) (lf 8389140541)) (node (lf 1810649) (lf 96768030367780) (lf 1810649) (lf 1810649)) (node (lf 3293443) (lf 828740402130911246) (lf 3293443) (lf 3293443))) (node (node (lf 127005875364007) (lf 1144026463994478659) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649893058) (lf 900815588623450158) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129453998121) (lf 1130534363923857512) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424565) (lf 828744800177422358) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3211639) (lf 127555160834128) (lf 11208417415)) (node (lf 132503030849709) (lf 918839882200645648) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871749) (lf 1144024264971288648) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 7969876220142187741192) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 918841536836894748) (lf 134154915053656) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8855256896282189807644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972895731106496662) (lf 1130531059214909452) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577896665) (lf 7231871351402665394188) (lf 16577896665) (lf 16577896665))) (node (node (lf 1279072875734867980) (lf 1144013269854871604) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 16980091037) (lf 138546787287080) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1130531060959739942) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 6789140490831622602772) (lf 3244303) (lf 3244303))) (node (node (lf 57728185999369) (lf 1135039055815114819) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 9372080992216517935150) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 6051162634893771505672) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 8707908120375079010326) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 8560118002699601379364) (lf 1335435)) (node (lf 11068532857727317475340) (lf 95660598951952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333810761) (lf 9371909858729212428340) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057873101) (lf 6124985639985762959368) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 112161125400643) (lf 130854232637496) (lf 13624270987)) (node (lf 29140480991253) (lf 1080981565829988368) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 9298239994716249522262) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662547) (lf 8707836055084459556872) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 112155286634531) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499763) (lf 783720896249823272) (lf 499763) (lf 499763)) (node (lf 680011) (lf 1130504671472320532) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 129751768203276) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 7379562415175108132908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1044936279022436408) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 8560172037099036901396) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9076770951952484466724) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 963864884028997648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906121) (lf 1080963973643927606) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368016167084) (lf 82472499068936) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293049477) (lf 112161125400592) (lf 127556503011396) (lf 95118293049477)) (node (lf 103915996881045) (lf 1144000075715117084) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 138000521560072) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 6789041407241773760524) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145159) (lf 94568939421740) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 918833285130780712) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 85222218137622) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 7231862345302922264590) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026919682631049378) (lf 1144024264971190339) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 9371909854331165917228) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 138004279394384) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 8560027923010472411158) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 9002902911963730853926) (lf 2617368583)) (node (lf 105015240155279) (lf 1080962874132037648) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140421) (lf 8855401031261475225664) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114734831) (lf 96766150705160) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961448974183116652550) (lf 878296495806578716) (lf 1062968266563715152) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 783712102706954268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 698136016963354636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 6125057699778824273932) (lf 17114783959) (lf 17114783959))) (node (node (lf 1261038683465875464) (lf 864790095440904244) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4094009373) (lf 109956800512040) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 972867689868099620) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 7969885230639977381902) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583015338118) (lf 117660831105108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 9371846805035894243374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282128667113555558440) (lf 16846225512) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 882787995705966614) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2751602697) (lf 3449251) (lf 15839133804) (lf 2751602697)) (node (lf 131953275027628) (lf 1135012667535654928) (lf 131953275027628) (lf 131953275027628)) (node (lf 121509793800333) (lf 9298239987019668127816) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792527921232) (lf 9076680864566774104072) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 7527172387765978988572) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 16845471756) (lf 1777753) (lf 1777753)) (node (lf 16577667257) (lf 11812306956) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684861581) (lf 963870386754863158) (lf 12684861581) (lf 12684861581)) (node (lf 532543) (lf 1135039055815114792) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 101166882185272) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8560027921910960783380) (lf 3457297) (lf 3457297))) (node (node (lf 1400875) (lf 1144052852273938499) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 134150485868566) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7305658340891777351716) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 810733698323546128) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 900818887158333492) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 76974940848136) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9195012228) (lf 3416479) (lf 9002893914660080746552) (lf 9195012228)) (node (lf 3691421747) (lf 1135017065582231568) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464460) (lf 1135019264605585484) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990184) (lf 8707754990291166740488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 9371846795140289593372) (lf 4362543159) (lf 4362543159)) (node (lf 14564384969) (lf 1130533258372415502) (lf 14564384969) (lf 14564384969)) (node (lf 135256306680024) (lf 882782498147827724) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 157236471185422) (lf 1144014369366499382) (lf 157236471185422) (lf 157236471185422)) (node (lf 516143) (lf 783720898799976492) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 16845766736) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 96766956011540) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3424597) (lf 9076680879959936892964) (lf 1089541)) (node (lf 130303739125925) (lf 112155286634512) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754491495030974873608) (lf 7896071254737473241142) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 139104396091621) (lf 666607517010395144) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559941) (lf 94568939094032) (lf 108864805060676) (lf 15944059559941)) (node (lf 93089501971846011145191444) (lf 1144052852273938448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513254010118275088) (lf 698136016694919176) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2007157) (lf 9003056017858387312648) (lf 2007157) (lf 2007157))) (node (node (lf 98966516703364) (lf 13086916648) (lf 98966516703364) (lf 98966516703364)) (node (lf 1007679) (lf 918828887084204072) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 6124994650483552600078) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 918844280247222339) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575609) (lf 8855337969871575646252) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 16845832248) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 1062930883168305172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 828759099599945766) (lf 11074117765)) (node (lf 25841409253391) (lf 900815587817930768) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296258696) (lf 9298239977124063477814) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 9002749773083725561864) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 117653515821072) (lf 1044943972181082182) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 7379472334386467536924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 85221278613512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 6051198665889813790732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117659959222406) (lf 819750800632234030) (lf 117659959222406) (lf 117659959222406)) (node (lf 2056363) (lf 900819985864507432) (lf 2056363) (lf 2056363)) (node (lf 1810589) (lf 1130531059885998102) (lf 1810589) (lf 1810589)) (node (lf 140204511772862) (lf 9002749776382260445198) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 30239724216359) (lf 963882476215304227) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042021381) (lf 9297969756748374245422) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577847527) (lf 1044953871208480856) (lf 16577847527) (lf 16577847527)) (node (lf 3359023) (lf 91269531746326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 129753513033766) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 918834384642424848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 7896125307828606435400) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 7305739390291907379208) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 819740898585133084) (lf 15838576720) (lf 44531361898509)) (node (lf 101717107859607) (lf 7379508363183486566428) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 138000521592844) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 7969732107153134878732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286299) (lf 98961684193332) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 112155823800360) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 16845668388) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 792716007721582612) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241189) (lf 1080981565829988387) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 9371864819434403758126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 1130537662861443182) (lf 15638257865) (lf 15638257865)) (node (lf 3408193) (lf 108861718052886) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 891809494249029668) (lf 1335429)) (node (lf 8633859947400709554314) (lf 918820090991050768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 9371846808334429126708) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 792711608869699592) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13422895238) (lf 3539325) (lf 972878680488017976) (lf 13422895238)) (node (lf 12148170899) (lf 1080976068271767568) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 9298239989218691383372) (lf 16040681615) (lf 16040681615)) (node (lf 132506990739632) (lf 1044909887320621064) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3557007381) (lf 94568939094056) (lf 3557007381) (lf 3557007381)) (node (lf 3825639465) (lf 9371864809538799108124) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 675621316220600340) (lf 778333) (lf 778333)) (node (lf 134155989614776) (lf 7969885229540465754124) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1581213) (lf 918839882200670272) (lf 1581213) (lf 1581213)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 138004548419692) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 828743700665794580) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 8781541981979301953572) (lf 4630585349)) (node (lf 130304007577765) (lf 138546786926608) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 900819986669961270) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 81372987424776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217707533) (lf 98966985670672) (lf 1098986069003206724) (lf 42334217707533)) (node (lf 101716973740197) (lf 819740897712603164) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 698140414741495816) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 130851011411976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188423) (lf 139648916504616) (lf 188423) (lf 188423)) (node (lf 1548467) (lf 1144008871808172072) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 16845537300) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 7305586271203111387150) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274378863047984037892) (lf 963880277192015907) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526449) (lf 7896125292435443646508) (lf 12953526449) (lf 12953526449)) (node (lf 7047274567) (lf 1130533261996294212) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 129752305074196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 1107982276497424422) (lf 13221798021)) (node (lf 11142328850567594852390) (lf 1135002771930857488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 8855337980866691924032) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 747672310303211528) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707908) (lf 131954482479120) (lf 8781623065464292442182) (lf 918828892453707908)) (node (lf 31339772796967) (lf 8855211860285916020764) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 7969660049559096819724) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3825393673) (lf 963865988708352046) (lf 3825393673) (lf 3825393673)) (node (lf 4362575925) (lf 1144014369366392872) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 10403102742) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 91268994875406) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 1135019264605519939) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 7379562416274619760686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1130537661385048152) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 11812388886) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 1107986675215024184) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 1135007169977434128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 963880277192114248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372026984762366017710) (lf 101164197019656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1225023080250851340) (lf 900805692213452828) (lf 127557845188696) (lf 1225023080250851340)) (node (lf 135801968320663) (lf 7379517370382741323804) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 137998105182220) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 9002749775282748817420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1279055281468375052) (lf 1080962877555081268) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 16980091061) (lf 1144026463994478632) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 137999850012710) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 7969669061156398088212) (lf 3326221) (lf 3326221))) (node (node (lf 31338833158153) (lf 1135024766928781398) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 8855401021365870575662) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 16846340214) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522881) (lf 1107967979624726550) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 7231952429390097743908) (lf 1335431)) (node (lf 59926403915789) (lf 1134992876326060048) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 1080962874132299828) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016382146554406048989228) (lf 78074452492296) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885804043) (lf 3473791) (lf 118759604551736) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 131948912214032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15973564558) (lf 1135024762163740756) (lf 15973564558) (lf 15973564558)) (node (lf 7986896979) (lf 1107960283043332104) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801187861) (lf 105564055535656) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 9298122869240100470812) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 96767426330644) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 9395896332) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 963875884313002048) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 7379517379178834346028) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 1441947) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 101165002326036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 8560262117887677497380) (lf 2483200005)) (node (lf 130303739076749) (lf 900814488306286608) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 9371846809433940754486) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497500845) (lf 675614716265152520) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81000833945388945089052676) (lf 109962102112272) (lf 8707836088069808390212) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 85767544438812) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 6051171644292049518604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691175955) (lf 864785697394393132) (lf 3691175955) (lf 3691175955)) (node (lf 1564851) (lf 1135002771930857512) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 828747553654112278) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227999) (lf 6125057700878335901710) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125906229502117) (lf 1080973874818842696) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 963864884029325356) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 972886381565771846) (lf 7449927719) (lf 7449927719)) (node (lf 3424553) (lf 7231862349700968775702) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 882796791798988838) (lf 2617319431)) (node (lf 105015240155303) (lf 918833285130780688) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 91268592222216) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 139646432993296) (lf 134153707094086) (lf 3154255887)) (node (lf 30239992635415) (lf 6715398554930970476572) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 1130538755527983112) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 6789077436038792790028) (lf 16577880279) (lf 16577880279))) (node (node (lf 5972860937) (lf 1144009973803499566) (lf 5972860937) (lf 5972860937)) (node (lf 4094074925) (lf 963875879145439272) (lf 4094074925) (lf 4094074925)) (node (lf 1802456) (lf 138000521789476) (lf 1802456) (lf 1802456)) (node (lf 3318163) (lf 8560117990604973473806) (lf 3318163) (lf 3318163))) (node (node (lf 127005875298439) (lf 1144026468625399884) (lf 127005875298439) (lf 127005875298439)) (node (lf 918844288368394372) (lf 7896107279136445759534) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960349040712) (lf 1130537662458789992) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359031) (lf 7969822184643240591382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 1441872) (lf 13355901063)) (node (lf 132504104607919) (lf 105558753935376) (lf 132504104607919) (lf 132504104607919)) (node (lf 112713566560397) (lf 8855401035659521736776) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 8560172030501967134728) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 89620667334684) (lf 135255500439656) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 9297978754052024352796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270019068054) (lf 1130533258238197772) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577896633) (lf 828759097855115276) (lf 16577896633) (lf 16577896633))) (node (node (lf 10478164998020038557708) (lf 864791194952532022) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564735) (lf 1080981565829988392) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1130533259983028262) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 7231862348601457147924) (lf 3375377) (lf 3375377))) (node (node (lf 10920724715757726105608) (lf 1144046257687216240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430036103) (lf 7379517383576880857140) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 6124949611188743929864) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 127553416003606) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 101166076067876) (lf 1597579)) (node (lf 11068532865973856059404) (lf 98959536488464) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 9298239976024551850036) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057873069) (lf 792714907404632072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 89620666875920) (lf 134152767569976) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 1135024762163740688) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 9372026971011221946454) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 8781623031379431981064) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 112161125400616) (lf 85771907383428) (lf 85771907383428)) (node (lf 499755) (lf 810742494416699432) (lf 499755) (lf 499755)) (node (lf 12765696389844770111562) (lf 891797948303196180) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2072701) (lf 5534689832924518449166) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 7896071249239915102252) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1130533261190987832) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 107762072190996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 118758262374436) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 1080958476085461008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044953874296258756) (lf 1135007169977679926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8855504637150434525356) (lf 6125057697579801018376) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479093893) (lf 112155286855696) (lf 129755526299716) (lf 112710479093893)) (node (lf 134702322458773) (lf 6420241642551826022428) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 828747552714588168) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 7969633027961332547596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100065692762246) (lf 963864884029186092) (lf 100065692762246) (lf 100065692762246)) (node (lf 1466539) (lf 98961684070440) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 82471627128854) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 7305649321597894688782) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026915284114751620) (lf 1144024269602144328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 138004547862608) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 8707601875600417259542) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 108862791794726) (lf 4764852231)) (node (lf 131404458762415) (lf 1135006070465789968) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 9298122889031309770816) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735727) (lf 1044931879700856840) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 14496235600) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 7895990175650529263644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 1130481581190922252) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 792723703766220812) (lf 17114783927) (lf 17114783927))) (node (node (lf 1261056275651919880) (lf 900818886352863267) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389107757) (lf 963880277192015912) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 1044925283906158628) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 972855590743834638) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981061849222) (lf 138546787287107) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 918829987132964910) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 1130534364192292972) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506491) (lf 8560172038198548529174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899086345) (lf 3187075) (lf 7305793459875714990136) (lf 4899086345)) (node (lf 1080969475564880044) (lf 1144019866924613648) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 9372026963314640552008) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107241) (lf 107761266884616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 1080949679992627228) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 900805693018800156) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1130485979371716622) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580633) (lf 7231952416195958210572) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832345229) (lf 963870381587324982) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 1144052852273938472) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 138001058758712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 8707601874500905631764) (lf 3490065) (lf 3490065))) (node (node (lf 3154485291) (lf 1144052856904466556) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 864790090139303988) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930667) (lf 630578719991365640) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162439) (lf 135249997512726) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p28362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffa92cc19f1059495e01f8088a4ab1ec406e487b8da621ec3da52538dca0bda924c095249149461b28238a49f1b9427c43db87760f6a926c03f010d4926924921ca4970f9c924c0dd246b1dd440147f58fea22040329234a48f00f40435245807a0222921c2d1039d490629484f2a3f70ebc8fd523f889a125a8e6c1972399185e2f88616a3f705e40c848058b860ef421891fa8f6709648c2447d8f66201223bc47d08ee14ca8c3c3bd0b8210c48c3523d8b6a0f9a91dc179008a031a91cc6d50afd48de34f834a90f71f8c43d48439102210c2b047fb833e077a3abc7570ff548d640091c8844b01140bc809b044a0312910c5992441033600d80cca467065c02b91cd8b764732918c5f50c7d48be17481dea4430eec910522d8efe1e62915c20d06951d9e3b387f4824b06040925229805e4812913c1970b760b6c0e75221809a4882912c1970b7a073a911c5c52311488621b83daa43f05e402280cea43b0ed42dc84d107d1486e12d91848ed31da43da51218012006489052198012485e00a811ea42b456c40052138576048a908c009002a481a3d9c83d0f65483e2ba866ea41b1774905c3e7241346bc426520782f2047a902c3b30b1e12f41e743e5876a0f928dbc3bd085e46da901c4bf079d48061dd9120a3eb01140bc91ce90ab0b6c8fa47698fc621542ec42f9907a1da217bc2f7066e0be28d1c195234547d60cb91f4a3ff01048fec06d01191ec63d8877590ee1dd22bdc57b0ade47ee27683f8a3f30034004813ea3ef00240a051f58b6201840e751f3887a023a165c6dd0dbe050a163c2cb065e0b1a8f8d10f031147be1f684f2905b01e441651ed8cba1d0a8b0c39722c1051e01e8087002603220a1c147002a050a322c19d008e06ea320c44d0929159632285650c8147ae389853d015e1cc4309821f11161f0e43487c2813b1264249809d01c547a62d785dca3cf07fc12851e5813203128f1c39305e1478607e8140a3bf158c2b2866ea3bb1e0423687f11031446e12887152235476e3f18854a3b3167c8a651d78132038a8eac099019111ce1c78472a3a7226c3f0c32b0fe21f823ecc87d0fb147461dd85a707b9473e04c80c690db220443647ff80b21ffa8e6c2d3039d472e00b857ea39316f41f3c3b507cd471e1da806507d11e9e3d3886f90be21ba8e2c28d0695470e026811ea383067c2e5857e89d31eb43b24105820a13a425c47a5810a1e943b3c8810ecd46fe3d6884c9b4746bc40d47ff876a0f9c04287ff10fe1d92695cda3053e34aa8dec889104f21f441351bb8cda038c24a51b9877610e48dbc04307b546d62bf871b0d4214ca8d9c19522b206ca8d8c3550e450f361d983cc87c70ed41f151af90fe1ffa8d6c5270a62120a8d5c2d3168d06be0ca81ae8e471c4c39151a980d20222390c7130e41469638d91a4a34f0ecc2c384130799469634e8532a3470a7c2c48037036146862c384170bb9033e07e811e8197032c00580cea33f1c643778746a33b0e0c0988188a33717b4347519987221c6436a8746a2fb0dec8be473186be184c39345138e320e443a385c706d2151439885f5024111ce103827304d911b6236851308e5445629e86072229465e38c83910e91465626e91938eba1e6a8c8c5490e61049e229871d0cc61d2419c85fa82431c5c39787310d3616742bf409182420034093408f81220024047518f80d2023a3a8c04d07ad1d3e00387510e9d1e1e43e8786a31b0e5c3a2518b8b320f528c4c19f05ce077a8c3c4eb07f146160cf85c503b9460e2a38190a3030a541a5517f851a0bca8bdd17b01c545f61aa83a0a2f7006c0a051798b3e11ec1ea48718b3e11ec1ee47578eae21c28bbd16f109d45d62d3804f07b145ce41e87faa2e304fc00d80e2a2df22043d247ab81fe0d2a3adc75b0f55027e0b5809e84af095c12a834aa2db150c8b5c44d090545a6323826ca2cf173c0ef5165820604fa8b1c0fd027d458638c866d0e9107860cf85d103c1216643b8858a2bf150c241515d8e2e1cc28adc8810fe920b62e881de8f7f221c3df475d8eba20b28acc7fb107a1ea28abc365227d45563ea887d0f1d1d1638c8744a2a717748a8c7f51102213a8a7c37f07122f3a8a6c5f50c792186430867aa2971f5443e8888a293081c1345147a20a2232448c0a10bfa44fa430c89111262182433c67b0ebf1d7c433513186ba44c28a2d10d1105450e17d833f04e145060d081a3069544fe103823ea27b1c5c1b986390e65448e3899122a2771d7c3be80ee8f1b1f9c3bfc8870f191d863b0877ea2730d541a88ba8a26f0aa43f387d3910e1f4a89ac3bf078214ca899c4af09b906d606081b50481218e431867ca26315043048726a25f0a34895512d86aa0d4c582512b840e0dac1a551298a8205ca893c8850fcd44961bd83791791448e2a08724a243168c1ed511f8f461eb643f87aca23b44241d1484191361fbe1ce87638ec61fba3a6c74d1082158288dc73d112e1f2643487c8a233094443087c791261f1a88bc0fd0049445633d872710c7218c442c8871109444e1be83a1031644463f2879791261e5a887c8990f3f20fc3cf510d91262242885c3a12213224444987e4a20f0d4c1d080ab0fda05d4882c7610f25440e0558175220303bc1d2c78d110e1de21d1c3a506360e8a87fc30706f20e8a87ec4530925) (ReplayFast.packedGroup 6 0x10cc81a805d016e220481b90230766491c7738095226200d407a87f31f7604ac3a54881811e01b41fd903511024b24926806d248e01740cb90251f7a3df49688ee8a04b16c481252cb829a3b1a812d2a90b0e0ebc81252a98fe24b2a812d15b109e175c33882830322460c1b8818281eb0ecc04a9131006a03d43f94881811e10bc036843325924b3a05bc88100ba065c047842f00da10cc1fd90352552409496a92471dd202dc96b8fbc816f118401a809501ce0ecc96980f5097e1db47be80b7007e05b406752d38766025423080f525a54b560f5901ea5a300e404a846125a9409681281eb202d2206047842f00da10cc1fd9035248e4b4481b90231dce16c444052d180da491c02e819725924b3c9688fbd1dd24b5e04a803508c24b549268f7ca5ab0ecc07b84bf0e964b4e3f983caa5a301b42d891a10ab6213c8ad9131249a3b1a967d24d1eee3eda07ac74b01ea0502966c1531f794b2e8988ec6a59301b492ad255010d4b1e0ac8f20a58b10e4810520987ce19dc90452c3a35e4722960c6a109714afe2a18480a56b115c22f80c9203708cc81c41cf8b0e073a3b8c0dd0ee20f2a7bad2b51eea053480d52bd9f723edc769805f012a1184951d2a301b93dde7bb814d20454aee2c285dca26300d489852b98b1e0f3a95bc133026230c23b9c77301b94ad60a581531ef5001e00380dca567010c2cc83d8a5630a3416152af808647f2806c06b011521fe43f900c800f1dd400345e180d621f22efc81f0fed15662f085590bbd4ab676984d31dcd4aae2cf928aa553406c81b81eb20114a9e0368868a2870e4c8a152a588c20f32951c7730eea456c401925da4ba0f32950c0e71dbd4a7e03491a924ab00340a05203a2a245c28f5d01708c23b828e8c7e5073d45ee8b885870072213c8ad83cea2e3161c2ed51538b920fe223ed1c908fa4892898c461234d4456387869b0e19440e01884bf08c20f2a809c59f07b13d262948494912716641ed4887a2ce3d22440c461006a161c8a991a68f6303743d881cc90ff404c0f5900090fb096c43cc5cb03b9074604a824b24aa074243bc5d107f121a62e183f890bf148c24a484b8e264452424c35d2205211e1af91ea908b013c8e8483f80de45c241ec06f22f520ee0338086907316fc93747318e261cc2289c513232d1ca63898728836706540d941b1832a06c21e4c3b307910f2e1d983ca87a30ecc1e841d1832e07420e5c19703950fa61da83e8839b065c0e647398e2a1ce239fc7150e7d1cee38a873a902f1c4c89847258e261c921f5c3b507d51c9e38987268e7b1c5439e47f1882e480a3d0c7f10f411e563f887948f031fc43c047d1907e1f423f1c83f102d1e2641f87888f7b1f8c3de47598fc61d623b7c7e30edd1dae3f1876a8eab20f43aa481590d22052406c86910191ee643487b88efb21a43be480b90fa202a3eac87d0fa91ede43e87b68f9f221c3e747cd910e1f32409c88710251f7644987dc8faf224c3eb47bb90be1eea41bc85f10f1207e43b881e8ea722043a944b590fe12d23a5c87f0e9515864258560906b21242b04833908e1582410c8450ac1147e41d851e8fbf20dc28f47dd9066147a3e8c8390a3d1f3e41a851e896b208425a432b8fbe0caa3e6c7dd06550a2e3e7828a8f7b1f4414547bb8f9a0a2a102c7bd04091d4e3dd8204800f1d4c003474b8e96001a3aac755000d1d663ac8006a47b017c91e457b80ee15ea941c069248d48960329224820b0f0408251ed8e3247b28e4c0652391464638b9190a34707c48d1475187761d428bcc3bb22f121c61dd8870a3170eec8c5518980ea4622352c71b0d49083e0d0820e8e871c643a147478e321d1a3a4c7190e9107760cf81dc83b7067c0ed418382ce060a0e1c19d038507060ce81c0837b06740de41bf833a06fa0ecc19f03b10f5e1dd83d687bb0eec1ee45fb8e3a17ea397c7170e5d1cb638b872c8e571c5c39543f9877a0fe214bc1a3052d12e61e084b8837706740dd47338e2e1cca891c36122450f661dd83d887ab0eec1ea516780ea459a938c5cd24e1488e03a92228f6701c43d9519f872a467a0f0c07903c145d61dd9174a27b152489e528180be019479b47718ee21fca2adc4172505090e2ad8654839f16c40cb9281039d08f611e833104854a762918496a537025406e52998cc21a32901c03924054a5e00d80c4a52b17d431d529380d6021a948c28122560a0a897c393225d1e4e3c9832b107e1f7a947c29902454a36035922e8f6b1f8c3da524383d6490a0a2c4cf02890b8e171834aa5171134243528980ce0222943c043087246a2942c5f521f94a0e01c91a122a2480a940d1bf0bb9459e0cf82ef22cd482690485daa4ff113424941df833e077c0ee82e304ad48be0cf922e904b221c41252038766161c901527d8f1a0e6a93ac3b524e90f3e1d983cea4f7065c0e75243832e16c4921527981ca021293bc5af07cd20b60cf882ca4eb134c1f4482d85ce20b2905c5af241548be2e7922ea4e745448f451db8ed6476c2ed518d8cda4632402c077100949c61de807709e20fe2937c6830bdd49b60b6926b8732064242bc88110ad49a62268532a4cf163c26186b68ee321fc3b8485d90ee2172932c04301111f6e44987db0655498e1d78282a4c30dac164525f8b2a17d433f863ea4bb15641f3525b81ae)) (q (ReplayFast.packedGroup 6 0x702802c04907ad3ece21583da9f0710ac1eb4f818b460f727bdc4af0a3d3dd62d7840f005a16247ba40538052014c93c45a78b4e013c1ed4f75a3b602127b9c4e50a653d162d592089e8301349004f3f88de3cf640a87de9e4b12342994f2185720702772c2a11dc93bbe2c983cc9dcb16440d84ee388060f9a770c59325491d962e185ee89d30a3417a42b7a5861d920efc07903bd0abe2db805701d2092c04284e9039906ee0dd81df0ac607040df82af0446095c1a582e503b106ee11582b703751db62e881dc8e971d2c3b680b89da70f348a885da9d8f0184168927a910f00ec20081b122ee47a2416c28d07260bd2401c59b037d1d6e3fe875b03611dd625f83ce8917164c0d79159079d121619c823e87cb474c39c43e38b4e06fa1e5c22d037d090e0208086845300ec94781b081bb1214291848a816f161c939913080c7098c43c4027a40644c2001c08f016e000c0138f3f00d6018c79284331e82021c01f814d1e41018e219882d1e7601ac06e8f40804f000c05b806b011e0fec81a8087004e010c01e803f1e7a3adc79084611e7221f47a285b504523d0c21e8f41097e0f2c3f991af07c6018c26888871e4908a62da86770b0e3dcc898406380c649d2096c6bb0afd037692692c6800702dc035808f07f640d4096843d086a171421d81dd048a491c00180e7254249340438ee51dc63b9c7d98ec7004e16d491e84bf1002200c8ad885d07960f3c2508242800702dc096806b248e17140ee8245011e10ec21a843d07f640d47bd805f1f0208a40018ee7012a118401a92a2800701ac2e281dd048a491c114805f1eea4ab476983e51002200c8ad877501ba000c9028eef02a61c047704f7580be025401a80dd257a1dd4269880307c908a602f82291eea48d41f24f819ef6017c81a80b7025a01ac92385c503ba0914047843b087a0fec91191671f023b9c81e80950b72492a7c0cf8323c23e047708fb782b23b1a7c0c05f012a00d406e87710eea12fc401921d1f013e0e02f8ee32492409a7bdc0b7025a023c21a806b0932486c8074f77886a1262114d02309a63eda04dc2290bf2026a3b8c09508c21dc240dc38d076112a601a84610952207440d915b235e497223fc47f07b904b680a812d07be02dc035887d09313b7614682c08fe3173c0ee412d811e1fc421984fd1eee04b405b83fb206a403c035887d248e40bc772867701ce3b723f8c7f120293dd67db8ee300b64a6a778c20d0afd3bb629484968fe31fc41d78ee9a306155a3f8c0b700d640d477680e70fe2491c77347f1a06a3bb407387f1016e40d4073806b248e3b4c0a98ee08fe302dc035924d011e0fec81a92831f663b947748ec70b5619dc7bd87f10b0e3dca776c0b7011e40d4776812d1eee3dd48154eeda00a401c05b806b10fa126405b806b10fa023c1fd90351ef6491c949803f25521fdc40f8ef11dda16ac2c386770bae213c8ad87f11f05401e966901ca00b02dc03592549f7716bc2c3920c9f7315b431d4fb380d621f49238eec9ef7023c21790288137026c1074f779eee40b421e902a9eef10cc21a90369eeb01ac1fd8433202221f4923903b1dce19dc76ed13108c23b727b9d1510bad02de05b90149ecb08cc3434f4780da021a79bc45f234d3b762ef84a8825b04b421992c4825b40ac2179022816f023c1fd9035016e10f421a843b025a3cdc7a08f3f1e7a4a042de8edd1e4a134c1f4880122b60534790803f010e00540a98f3b1e8e47ec75b4f47806a48149098f469dbb4a0c7de8eb7004e00fc2308f21097e1fd41e541fba392368c253412d811e02dc21d8435087a0fec81a812d200e4024802805f1ef23ecc26983e51006207c7788edd02a6053480191fb1ee504b604780b7087a0fec81a812d23922004401915b103e3ddc0fd8ef11dce00f49239283002600547dd92b5240e3dec7b280390d0a0f342c690389ecb3dec7ba8039075e0f34141858d20353bc607392ce83f740d404783fb1eee4724401881f1002456c21d901903f6039c7b2803f010e00549038ef09ecb40d404783fb239220048ad8803103e3ddc21d901903f6039c80b8f65029a3e0a0fdd035011e10f42e983fb00f64b3c7dc803f010e00549038ed3255a054c0fd8fbf875e3b827dcc08f087a174c1fd807b206a405c7b284d302a63ee47ba4f659eca00e425f83cb08ae117c0a382331f7d405e9659016a033200c40f880122b64a0c7de8027007e481480c80e71d8e3bbc25f83cb02b21c048f55019a59e3bc280bced322063d927bbc08f206a10ec21e901701ce3b8c01e9247250600547db92071eed405e047843b087a408c2e9807b1ef23edc2698153202e3ee61d781fa9ef301a492a47b78466051a13ec24504f904b604780b7086a10f4815812d007a4a0c7dc9247002a05348124197889a1202096c08f016e10d421d9021076610f4815805d032e174c1fd807b206a3b940738095006a11843db8f79075e0bf47dc903503f6129c40e812d0e9d3de67dc815320311ede01a805d032e01a47de803f1ef212fc96940b78f6e02dc04792c925a3143421f52cf88c2129a964c439207d3ef603480868f6f02dc7de41fb945629e40fd87b70fd20e8a921c5450e5540969038f789f7b13f47bec85f0aad22062c186790bad02de80580b71e9503d60309242816f065c047842f00da) (ReplayFast.packedGroup 6 0x22c9a58cb3268214c44ee8d33907210c424a4cb39a6632cc65b81e3197d34d66b281e51af1345e026931c9a23344468b4d339a6607bc0f48d529a6735b40f28d589a3f36740f98d5893bb07d44ee4d179b3a07b46b64d1183ea07a46b94d0383e207d465949dd999a07bc6af48398d0a171499c42378b4208dc0df408b811601a40b485270282023c1a2c5070aad022e9ac8d1123e6362c9aa81690a5a05ac69b808b087610d427a8345033e01ac0128d0313ba4d546868d431a7212fc69a8333068220e2681d35506660d0468f8db71b5212fc6c28839a6ba20e4160829f12d127764ee8d8900d64d4a4eec16b02d201ac0cf802509a627749a98d17097e360241cd35d0f66000a1a2cd331ae2078c0a98d8926ba3572045d3551b1634dc2ca8531201a022c033806d068a20e46b443459a6614b427a935506820cec178834505a24ca41338d891b0a340c2698d7d14d54ca62ca8531107320e424d4d339a66078c69a935d1a6134de69b8d1b029a366a6c5cd8b2527149c2ab4d8b807a365c34280430a62149c21e8483265134469aa8d8b008234449498d9d1abe078c6b95293a52607c40f58d52a52735640f38d6c9a23365c2f092931a2234dc68d814d267e366a688cd970bc201040f88d11267e05646ae52939a8a349c0a58d9c9b174d549af8d9d1b164d746af81e3252635ca9afcd9726aa4d749af81f103ce4a4c6b6535f9ab207ac9498d52a6bb010499b535b8d0a165431f47658d0a16543b25355a6aa4cea99bc22f25b135c699b8d70a6b300fc98e5357807e047a9aac3af1b2d237e46f80ab12614d4e29887b32436126a9a8c87d092d1e963d281aea69f14c40b3852702d6032c062804909014d360688494a6970ebc99d534184b201c443e9340a693079404247b1849616dc3d853478aa6062a9a2c5cd07f14d0e2c181ed0bb54d06298876d09254cfe298808f0866124a99ec54106c21c9a6a6c1390da23532682d111073d1db603c876c99bb337468280e501ce331a682cca301d233b266ecca719ba03ac682533b82ce0642995c5f50b960cec1a085952656470436c82f4a67316542f75337829a34526becd691a6a0cec1a08d7d05e20b4406b8bca99c304c40558ce0a66b0ef424951bd822646f2999ca81141a02d451b5331a446352a997c1491a894cae0cf932aa65b056c6d052078aa6481a69ec1491a794cae2ca83410a5a17d42bf87010df61a92994c5950666149c2f7856d0dfe1cbc31d53278aea190a7bac0591ee94c96298849287d301641f4532382d2059c025811ea64316b42ee531f82d213b40a0531d82d2059c08f531b88760f6a98cc31703214c5e2b68642a62b46cc1e65313946e2b1c0568ba0975b2b240888bac85cf0b9c8fc4dab86fa0e7a674cdab08c6117c6744dab99da119c6d548ab815a22aa988c133030d18a605a81748c3b1874314857ea61f0dd42a692fb22ba1aec363530d87760efc24046c78c4e186c2bf46bf8d7e1b1c2bf530b8b463d041ed9309817e060a110c52909ed0876110831f04394c1e8868797071611540c5864701a2126a982c35d015605d2981d0ab1d1e100c8635301882a104c75552ffa16639fc21090bca51f1c4c94751bd8a721abc39491bd25f14bf67b98494a5f70dd439752f9895e140426452b98a9a4ae297bc35125894bd62ba86c885570ca415552f387ee126a137c6dd0e8d09ae137833904d54bc636e91eca5df1b748c652ed80e60fe232fc65f25d54a3e9478726831b04a4068818ca5d70e5c3a4439d873a4426884873aa5d315148ae52e78b9e076a972c1ff108d4b8e0578f1ca5c30da48ae52df8a4213da444d27110ee0bca41ac83511114b7632784558716154c39e409f88aa027a96dc35f06ba2c1296cc5a1037d4876083921ca22f0d7488b86af0f2a223c95e520f8ade483a96bc53d0e4d45a60689168a5ab1f2c12852d380ea0762967c5a103794b3636f8746a5971c543898c808f971e7c3e552c9838e0932963c5a50b421cca962c1ff043d4af6309853d0e514ae61ba915c8e6314f439847c186a24ae43f3839d064a0c8c10f82a90faa1f0295cc7bf0fa64ae293ac6af24e94ae610f832905514ad6361872ea463167491852ad8a2e132241ac827099118ae3aa88348c3f18ac30f857ea5530dfc39d52a786b61abc392525d86e64972952c30b07394a8e327873ca5430a34162529b8b3e0f6a947c7d111194a0e365812905ed449e8938726a5030dcc2a2872ea4f31f8c234527586b6452c39252738fb21e6a92ec545241149562e581daa4971e544145249847216840e0523587ea15fa90ec6a70589484e06b8f28a41b128442552098c5e4572430c8610e79481e1c5873b2407443c0c551fb821e05ca8a5d14b055147ae19c823aa3b71464237503d816a40f28e9c6d10e7540f61e29117207a11b279ecf3d08d1460e81e846aa22f0d5c29b80b5022e05da881c5c503b540f640a87908fc71f8c446503b8b4a06f281cc77f0f0940de0269012a05f04a436582f4a05b184c78e502b8b3606f2813c77d0f3940961c982e304e1408e02081bea04310d4953501d80763b948ac9204a03701bc88b50198b7a073280bc0ff052d40262509008a023130c95c406380e2018a807c299036140263fa83cc8453164c11450078d3e0a5a092c04502490afe02585a5057e))) (q (q (ReplayFast.packedGroup 6 0x1e243f6538188a617ea895c6c50e111bb61b5912b22820a442bf42d7849a0b5c0c246e98a96060a228c78702c5113e37686e884db1d843f6426984d24dec136420f889e1144107534f8a4e14c49a78486a6ff01242244ef1a2823bc41a5537d808e200a9bdc0710ff54de63c683a2a6ef17b4346537581ae062a9b9c13903094cd61df9334a6e334148ce536fa23e06c29b6c28320f94dae350857ea6d301ac0ec53678652093a374c6e90afd4ce63099338a6cb15440c553638c8e19ea9b0c371018608fa6bec0d71af94d7e1aa8731108e223c192935d8ec60e821e5c04707954d6609c85510311218e30384a110c64b5e30392d6a6ab15049825353902e15048a39304a6a30c441d1534b8afe4cfc0ea82f2a6871aa44215341847a09041038280a67f1b64371857ea67302bc10f53318cae196c2bf532d87da13e2995c307073540262519008a6530ff490544a987fa12a23d8c05d0f614c7e2d8934283bf17440ef4f45880e3d12443c593110d02de20380b6804f104c01341cf882e073a7ddc4011f753fbe2d18feea5470e249514cf3889a33ca6aac585264116462c88d549dc7016477151bd86b646f2988c551262147ee1ac91fa9eeb07cc7ba531d80de0502770c0331dc1122e01d848a8eeb00e43ba44b5877212d2145c19b05151ef60cd87bc8f77066c3dd4205833208123a9c1990ea54c2e1ae8628a3a7154c8e951ad870a46b26cec36f1b39362e1b08d8aa5f7150c9454eef80763bba80cc06520314a9e29c92a6a453106491450118072404295ec35f25790ad60268fb281ff0ad407f4d5d8b4635721f1c04f07c54ace1b492e8a557153497d443b88764aca43bc07910ed48e61c58797221a154c8e981890d9604a427b46298a7e18a290ec53f073e1e34314521b911e1d8c8be51d387161cea8e5c3610a821dfc4428173243a448a8dbc53902220d840b951ad8a9e474a8cac6d90dc6187281bc35107353fbe1ea854b26153f2e29d93049ef7154c3cb910d03120b5439d4d6d8a7e35b2679d2ab090533c66798cf10a6537362a185569b8f46540c44db78316409c0784da9892e148c2ab4da18aa204cc0c44d9d8d861cb26c5c54102e936163348d5f8db61d0a129cd5f07220ddc1cb8da1189a362c1298d850cba47b434386f90aad36165e78a7301ae15440c5879d0efa36a46ce8647189236149454d5f87220ddc1cb8bcf14e6035c6d08c4d0aa2062c3cd8787072a308c09c8d8b04a60cb4050928b189202b457c8183020e155c27e8d5e9b532f3c53980d71b3a31242268d69090d36866c58d889b3b29cc6278d9b894203ba6c5c391072e2f3c53980d7072a308c1bb85350a8e150c2a28af918923144056836102ea1e2c3cb8d7d82620612129c39114e617f46be8c4904a614d42a3854515f2314405683611a7f05d43ca888f0e4d119629f80ad01de1ddc3bc87971026476c0c5425388ca094c36e874288cb0e446be8c49072e2f3c53980d7072a308c1bb8c4d0aa204e40c5879b0eba11942508c4f23da155c36584fd09ba12bc6254465872235f41bb8397179e29cc06b8c4d0aa2062c3ce877d0f420e546118139065a050c0c88d3f189203c40778fcb005201f405080af03062e7481b822f1fba40d422d84651ef6122a3a0c5011895094e1c88d7d18920e5c5e78a7301ae0e546118377065a191c32e8741189e12846c48c4d0aa204e40c5879d0f361df43e4878701de094c05080ad15f2060c0a181070aae3fbc27e82d302c1362628485569afb0e441cb8bcf06ee11342a18d7d253645ac6b486470aae36142848c4c9b0b29cc06b855103161e743e4825103fe2e746c0c0c3032135a66b484969afb150c226839706761c64005800901c6125c320915325fa155a6bcc04d253535ce31c91909ae3198c2bf4d6d815a05d26b4d1d700e6124a6b0c6db2471357e611816106122d423efc32906f20e6c23dc2cf0499060623a847b0a65049619087de819b01140c080cd024903fe07f9006845345bc1144d5d809a0f726acc599236d073e0f581ce9a973ce47a681e51c1d35166a286731a95355615281b09977456c65d4d4389860a9459f4d3980ee4c7a699c5931a651d6e2c9803b0eb534de03384949a6700ec699475ba0220a943ad41af8076164c0d74d358032472a699c3cd22b206ba68fc63b018218f2688c1130222281a681c13f09ed11fe2cf804908fd32ee2c383cc8117022c6cb4cab862a050a11bc047046d27766b48d5503ca32ea045cde313ba022c6818d351a061a142ca9337045e012c0de8d1119560c641414d118b2a08bc0de93371996011c34286c3235a1592681cd031a6634446e6808b1a3e35840f7815126623682699c5c510fa096c00c80752656076a68fc5950b8a4cdc1178009037a486c3fd8315265a3732681c647268214c424b4ccd80964cda665c04f266d022e0458cd89957022c199834119660b14117902a93bb378c9a5808b1956332c4ee8d1e999732fc6818ccc9957022c6889337009634cc65f8cab02b2332a699cd331b8e056c6ce4d3383ea346c0ab8d9a9a23022c1998341269634cc2d09337045e012c0de82c50dfe32dc9a08d36996f34446668cb703d632fa69bc5311a664cdc00493509a674d2c045853119664d0469b8cbf1a0634cc6664d3781164d2c65993410a6234dc6998d1e9a6f) (ReplayFast.packedGroup 6 0x4eaaa63c35b25ad5316a529147254d530e318868ea9830c3493e91faa97f1b9438654bd862e0ec2a55d4ab0fc952ee3cb910d268e115406894baa32335842a4c549232152ee3238270a97307548a154b78bfa4b828c8c6330d821caa096c54923221cbc3108633025951262e1857ea7231524316928aa58b1134a244629a58a4e4431447938f2605baa5ac7e5206d4e568be91130fce143c9ca5469a8d21e3aa59c26104fd52c608581150eb11f863f0888f0e4552be103913f047652b6023859b038152ae3cb9346a9531e5c886902f067e45a2448c207112222543cc91689e8707bc7a154a78a8247eaa52c3590a76045c0b952758a82045c93a489186c215043bf8885112145a61c59168a94750648a392d6a6b30e0c9ac48919b16224439352738272154416f92730311508e13b9422a9431f543cd549f911a44148fd549d801a0054043549b81ae4fc2729c54106c2394c6c546b9808e011416046b5a79248b4985455d8d72157435a4f559e0239a40728f54a9330d4410d54978b1206c2a4ac1311f9d3d7e7af8f1101ca3a32a49c2c500960b0aa48c01300120322a47c01f00220312a46c55307160622a45c03d20194d1e1c59346a9131e544185487a8f20104160548587f63bbaa41c39f22224f22a14d42904e15206330923ea8ff166c2cb82c6a04f409c0c241b98b3a18f208dc11b03720b1a420c8410e7951f6105809ea8f749cc16e520388aa0e2c2a99202a8f30b04a3381bea8ef168431e473f8da21cfaa3ac363284551ce14686c50d7a4d2a915c71d24553be6333866b0afd383e2b6863c85b30e142a991d305b206221f2c3e51c1e03940748ef8a613152c1b69308a8e349349238182a8df0d441d0546d838a0bc2a35c79b28d31e1c0b05235892e12642299234a05f154c1c58797221a40ba966c3952599519e16085a5058950de36584fa8f7b1ef42b04657889a125c32b9436a8cb51747bd5463811e39aaa06c5510a025032a30c1ff25ab0e1c06b92d4a8bf14f43038728a5ab4b547bd545d8f3e0caa9c1c2c30b424e0aa2dc79b0f0e0572a2cc07d204e03b2a2bc101023d515600d811ea8a74e4410f5451838a0bcaa27c5a1229951361bf83a0a89701bc09f5449a5161204a23c04923c951162f6870ea887475c00491e4a88309ec34552ad8f161e3c8868827255a1cf2a1fc4a301e550f63c7878702bd50ee3b68498a87301f406b80eca7c30e1c3e393e104a111ee3cc879d0f9a1f2423d4ebb83e24132729c7951d7539361c893a69c7f393471f81f11ca550de24b865b0afe18742d18480a86b1e443e1821ca86703ac70854318f160e243cb8f7aa85f4724846542d895e371e2a88dc6a07340e40b254258a765092a15d1d70012473aa14d2590935509e29d8353284b04440b95423871e0ec28f5d1eb07614ffe03e93fea843398c82881e52029507e08892f8a83b0e3c13983b0a42f493401f92168b97172c337444f8e921d1c331844e88cb1284232541b815a05c2a0cc3611ad9505e323845488a311443cd512986c244a2a0ac10702b90fbe1f78498a827178c3865411896e1b5c35e86a4a81f187c9c0857ea81b12bc6e351f18716154c8f8845490cf17f4433540b8f2e0612a04c4011d01099e1c58266a80f0a341785405894211baa01ce631f1605247e75401829a3f3a69fc3610a8234fa9ffc1c71c953d460a68e2e9d77223c3944e0f9c1e3aec0758f509aff32f46bf81f51b190f967078df901ce3972167c2cf07c94ff61f68492a7f71dfc6c553f980fa4efe9df8e569c2b382c70881f11c294fde08f82c0a7eb019c04393f38016038a9f8cd8b074a03b26b8cd851ae21d229f7c551071646b409c91f0a7b30e1c9ec5099a1324fb69f181eb03d23aaa9f5c2b306954fa625180f0a7cf1f5c3c543e587020b4c12383e4a7cb223488291b6a7c7415472b81ef20154f863238748a21f365c8974267840e099c8a480d10c8e443c9a353dfa4aa4b9c3a253dd904a1e129edc06b0ff54f663278f7b221f443c22a47838fae1e0a9aed35d111d4f5e25e9088a7ab023c03e8e62a7a714140b253d1a3f23ef2899c50122654f3e09882dea79b127c07853cb872a4e9a9e4c55323394f1e061854b25154f167a484f4a7874b9c0f081d900ea13e29e0c0d701e14efe72481e71d554ed614681b7225e1c6c9da532b86f24caa9dec28f05851c961aa8724a5ab193c96a53bb8fca0e8a9dcc62f1b394e8632393a0a76f49f40b753b5851a44bc1c9871d26954ece18f839aa7634e1c7bd53af8bda111a97bd2f706a21efc9cf420d841a4e029d6c3ed08814eae9c58d6ca75349f46b651018d964632325c0ad2201080e101864b04a14e9e32e8748a74b18b48c853a386a635b29d0c0d1247d40be8e9902f03114e7e3f383a08fdf0dfc3f7516988aa45a49a353758e3a08241a541b786d606dc36282c285af1e5c3e382d70fb53dee2a993748fdf220c4478f7b0fdd1ba606186e8a73b0cfc162513ba2761e729cdd38d07354e662a08726a72f0e1c0c55395910a1c9a9c9c54106c24e4c0b9530982364c229b2c0d7070e4d929c9d14722454e463e1879083bb01d40ee538f8f8e1e2a08cc119023600929c6d11103094e2e3c683a0a71336849c3d11107414e1625c8532a65b142c99646a585221a929c1c2c3058a1fb602581be8f13)) (q (ReplayFast.packedGroup 6 0x3032847c3ad2ac22a1c03e808f1cde0c3c1848c0d256230d2834d0351d1a07bc8475045a1ea411484f90c309fe078c1e283ff191241a4abc90d6a0bf1be437986fb0bd6166c2cc8e4520be023c87cd5752aca12f4758904503de427a82fd05f1c8a16642f485eb0df61be4ab990f8aacb559473f5577aaee39240f18e6eaaef4f8c73f887707fe3a2a87ccc71152e0204ab78ea2a03b407487c55738bd6023a8d9c3632a8e0ec282fc6f91b9a46ca819d03320be078c8465565a05207bc84451b3aaee39142cc859b0bd6160437d86f32aca023cab986090c0e2a0403e8e7f1c9239bc758803b097a0f2418791b2a1d340d485990e92af600ec25e91b307a155ee81a90e905424252ab2ce450b2a166c2f586fb2ac9419e84d904303c6419aab2d565208607bc84d55798dca4962abbce450b3617ac37d86f9011e55d684b903f03de3a8a750d03f03de425a722c5990b2a17a42cd85eb0df61bcc37c8e451b9a3a828f5c36523d555ce047956faade55c60ad8419211155be73f8e6f07fe054c74592711c7955b60478ea2aad7100c0a790d124e23fcaab4d03f21ea425c01d8ee522b345641e8501da1e212f485f4ea19d422d845ad860721e242fc84d9043203a43e2750c08f1d42289c03f8ea30a0a2d9a750cea12acf0f1428290b89d433a845b98607217d3a8675084192aca181c5b95565811e3ab2750c08f1d463a8403f8a2c9d43181c8784e458de61654ab085990bd2166c2f586fb0df22df45b1956316da559c517808f00fe391474e8e6b1d42559473a5567aac214145ba55658c160a841e281af0f4f1e9c2ae55638df23732819d03307fe40a2ab0c3690e59557e2a38182a45b44a49168188aabb47ec9168da0a95752ac1d1555b86aa1824893946eaa170da49d2547d8bce10fa41ad2a70d5e20d27abc35902e5385670a8f56a83714fca0d537386e6542a2c8c38326e500de01b85908ccf037ca3e420d8cce08323b8c0e70ee14a3e1aa928ea60f154c983488980ee2222aacc4ed2a9d41ae73a84131d3541261618f410581397672e81e52095396e72d904903d241aaaabd1470e6155561be8da0aaa701d48f0539781ae4e5aaa8c52f092d553e03b83f8aa9b004c00480c4aa9717442bf506183e60794830540f9cca100473342098afe0824a075533aa6239d4a998e9aaa93158c1fc5547866e0cb41615545803a0312aa1c01b001a0322a9ac19d2a6955062a68732a3cb14bc24946b98d724792a9fc07f02c554f620d90a8aa77169c11680dcaa7301241ed553786a605d2a98d531216a100c8665535834208eaa99c4011d0554c6207841b214551361aa944ca2eb45d41ea87510b460b1aa97c5970b360b0a9c2c37f26b948761ae921c851f0a3c9c253278ace4c9a9c2c34305224e121ecc3d9001e15faa96c5a120454c5e2b19316a7db0df41d0400b801600240715099a18a436c2078e8c99d333a46f150038b3e0f52721c467174138fe84c93ed1c86079c0f98e3e9c87390c0f69002a09b16ac2ed4e5f9cbe411c82681f51c95397ea968e5f03d63962a96c1ed03d241b29ddc797277554ae1fc856f097154a61a883551281549e3cb919caa4b18c49e355238a46124a9aec35526ba1c9224dc529093550d6188830714414646a52922d26b1091e1c382468f1b4c2c3c6946e825b02d430594352615049e6c2812d0c42049a096c12d23220cb43a34629816a182c3145521870e3682918d2ab24624ae2a8fc59d0c7d4e66094945aa6cf4f243ce87c90c9e071c9b39398aa0b0c04a82551d87c64b3c32280dca96f149ca5b808aaa33069c80a5505850e043ca8c939903ca5412a8cc28706b2043c9e494a1054d4e661c581312a3108f61b0877f110a362c9cc80a104794516951914525ad546e29f91faaa3351ec9e442478f2e1f5c3ed8185048e0b72a7ac38329e945362ca914ca9b30e443a34f43a9b23d0c2bf53f380ce4fcc04455178cf241daa8ac6af022e38b2a89c03d239d544600d801501c54dae89a936b0a6511961c380d708c93d0e69a801f01c5385670a81f51e853d5e79d8f5703e63852a87c491087d54360d18021002e050417d550b8c6a5426360872c9f130a8414f8f88aa0f0a1c939c38324e553c62ce86c88dd30dc437454a983ce3a3a39fc3850e7d3dee1c48f7a8fc30e4ca54429ba9e24932109c35704260a8414d87e0a07740ec967872caa0b0e142a9813128b7516c0c455038dca0502a80c369297b0e34a5e42a9869e0aa29d8c34f276153fe1a783a0a9fb0d54393514ba29653b2a7dc6d70dc2187a8dac5cd236953e624f80f2a9ef044c97c54f58f361f649e754f383fe0d5c3e653618c624d829e7c28706064f3aa78c015024553be099815ea9db0d6c39452f5a5ea190aa75c303055102f605e8182a9d3221496b54e78d5e427aa28c7990f3a1f343e4828528a20932a72d1a50d9135ce1b98d72a6f30c349bc91faa9c70dcc35d872ea9c30bfc68254df86e60d2aa6ec5a10c75536e9169364a9b3007400b80e2a8db0ca4142946d0499535e18182dea9ab1dfc8fd423d8bfa08f28aad15523f5528e1b094a2912309cc1c783651121520e1c59482a9a70a54179484186fe2102a68ce631dfa03ac83b54cf8036003406354cd8036031a8b4c797221a45a2a65c303054d53261a983a08e7f153c39f53ab86a6) (ReplayFast.packedGroup 6 0x4f6c7ad8f0d21823f84372805b006640840d990a70f46134c2da91af07d51b7e2a480690d62182430380cd0b32166c2c086fb0de6104487446b1819a16642ca859b0df6170485f906707fe01ac3fd90d50dca408230cc0cd0df21bec84b85991bf242222a4c549019a2e5437d86192ae61ac4737808114f91ac6ab986190a9203345ca859b0df61be4aba83090a06317c3728c2a8c331bec30c831120e118662a480cd00d22e542cc85e90b361bec37986f9050655cc30c86b1093a373487c8c868d6341a484084191cd11866185830521f230645ac8c3e8abb130c7d545498b2a1bcc92141c9834e04b2066c069172a16542cd85eb0de607242ae8c5116a24ae46ce93730e5a152457c8bfb18962e746248117034e02d43058f7f019a3baa2aec1c900d216642ca85eb0de61be42ae8b6326e615245ae8b25135e2d6a2aec6f90de61bec2f5859b0b2a166403481c90aba0c2c5b986f90de61bec2f5859b0b2a166403481c90aba0c2c80f86f90de61bec2f5859b0b2a166403481c90aba0c2c0d481a7039216642ca859b0b021bec379909f2112426c1e787f70ff2216443786b10abe186422f957a8abb16045be8d9d0aba2d8c18286df0e71157684b909f2112407c750803b0aba1d5c1e746df9b3a1b2c37286df051a31e464081b70a9e0c441bf913907392df660693730a92301c5c78c05135f182c80e4739986a36745fb41c980d22e542cc85950b3617ac2c086fb0de61be462d8c9b135e072459d8b7d060a2fda0e4c9af0df21bcc37d85eb0b3616542cc8b9500d2316c64d83550b021b2c699830b0392422484f909b203e0dfc1d986ab0c0e17fc0ca92a51dde1f943f9910d0e9a193439c4d33968e0bfc844909b203e181c3048d32839326bc03486f90b821bcc37d85eb0b3616542cc8b9518b6326c2c0830b20e2422484f909b203e0ecc35586070bfe065477787f3235e1d347239055039239142678b4c9c8f4dec92c92e71eb2423412d923d213939160f285bd1cde408484649af80d21be437986fb0bd6166c2ca8599172a316c64d86cb0dca1b7c72289af16ca0c2c84b8ea118e926be36586f30df616042f5859b0b2a166403486f9172a316c64d86e50dbe39141aa837f1c8e2d7c4d789b106164a94844909f2136407c3f286ab0c0e17fc8868eef0e721fcc326874c9c8f1be437986fb0bd6166c2ca8599172a01a462d8c9b0d962caa722cc0f1656302264dcbfb16a20c3c84b8ea11895316e2c08c5b1936308c5a8829906122df264dcb510dca0a3462681b705862e74631860921e2435483384d322ce3fe262dc2990b022df418383110d962d1c37286df16be2cac5b24b7da112426c80f86070c1200ec98a4b739d42425a5acc28d036d2d365a686e50dbe31ea5a6cc310dba30da595c37f0a9e4424a264069972a17a42f58e4500d22d841888c4e80d3391437c85e90b322e5403490b916562d341888c5b09fe31725a6c6f90bd216645ca8e4500d242e459586e5169a141462d4b4d860a4032595cb5916562ddc372830716992cae27f8b7280d3391437d859b0de6326c16385eb0b322cac0348b7d07fe106425e90311d12391cabb81e30dca496472a5031a4ae01ac036905d03c640c25bec0691c8a326c37c86f30df6166c2f48b950b822df414682c3066a0cccaa3929120f12df681f957503c64f6c83140699656391437c85eb0a0a01a4ab58ea280d317a45ca8b591c8a1bec379859b1936551c16385eb007e0c1c034900c965717a459583ff08322dcc2f48b951c8a316c182900d0de61bec2f5859b19360b1c372828d0586318c2cc859b206639847454b2b8df21bcc37d859b0bd216545ca924316fa326c7228c5b0b020c1c806828d036e0c4459590f10c2655a2806c311169901a6046806900d6501a722ce450de61bec2cc86f90bd617a484b8c711d434f5c84f4e4599361bcc37d859b058e17ac2cc86f9212e4224ab7803f07fe106484691fd1cdd326e2f48c9b16862e5460186f90df617ac2cd8599182e391475093d7212d3a8660b8c0b060a2fe43728c1b09fe42e481f8ea10986078c7518fab20c6398601f900c9c8b17a42f58c9b18162d0c5ca8c030df21bcc722830517f21b947308c1a99371bcc37d85eb0bd216545ca924316fa326c5b08c4f0616539c6384f89a1120a848144c9baac6326a730c4ff21e9391637986fb213d326e37c86f30df6166c2f485950b322e549218b7d1936316c5b9830b212e422437d8df98822425264dc6af208a1abc5ac8b6b078a42e484384ff05fe2ddc3728b4c98c70cb4197927110ee0bc25becb950bd217ac37d86f918c631f45be80830622518c2828c9a972b1be437d8df9212e2e5437986fb0bd6166c2ca8e4520be423cab08505153137e65ca86f30df617ac2cd85951c8a417c84795611bf2140c1848a9f0dca29ba6fcc6f90bd6166c722903f03de55b25cac6f90de61bec2f5859b0b2a391482f908f010255b42f586f30df6166c2ca8e4520be023c84780811c9239bc37c8dcd0bd6170437986fb0b3616542cc8e4520be023c84780812ac2078c95886e527c6459c9bd93c324b21fec27a8013002a002424d818f018e047c12d8df928fe47ac7308f89042e2e52958c1e301024f8c8b388772562054c71952b187fe054c71a50d783c6393a847d561211e47ac8d98ba92a32)))) (q (q (q (ReplayFast.packedGroup 6 0x6fe33880270b1a0a6c01c87f907be06bc38d819d1b7a117c5ad8921079a110c3fb804110b206fc10886172662375205bc58d0b5e176c427915b1e6e1dac67740279b8a0a6c3fc83df035e1c7438d819d004e17942d280b70dbe12fc5ae892716b11b7e38e871b0e2e372c6e4863b0bc617b448d857e816f14bc292852b0b5e156c05b8dcb046e33c22f2c29b004e0f7c0d785e50ba610fc5ae84bf0986373a2f2c29b004e1fe41ef81af0dbe26bc2618b5d124e10fc2f28b94804f0a6c3fc81af1832009c36f89af09862d7449385e5172a374a2f2c71d0e361c5c0ce82370b4233d42bf85e50c751b7e08383350a4a0284230818316ce044455a40278ff2306414d85af185611840138b670cee130c6c98de70dbe3782615c29b0ff230642d781af135e130c5b3917b094228a260cc6ff1bba02dc6f2823719f92df62d7867922e126be6f0823719f10a6e14d8dc4828f08b40a3476b806a1daa14dcd2f16fa117c23089af05352e562cd8b9519ed26be025859b135e08dc5cac3cb1b1d26be67b933719cd0a6e230845f053626bc0478b9519ea329402c932909a52e5611b8d9f19a2053c90f8d48935f012c1ef8443135e527408f49af88c2012c043805102f23eec67a4857a48e33da14dc2bf07be06bc38b8857057216846f089af0536110a5becd2f0ff224840d78b5b00960f7c38e871b033a2dcc221859b0e712dce2978d37010d2d66a3e857e8f6b20048ad87b490df21bc2ed49af96c62d743578b3a8537010415c829a8b971c7438c825b0b9521be66d886b83da35ea3dacded1b6a1ed4697485780963c823d4c1e924651ce62f3857e835f06bc39c83fb0f511fe62978525090608dc24040938a5e14946658093090d1ce63fc83fb0e711fe63fc841308360fec8ff8cc88ff31ff43fc8ccf07f647fa3fec19d0b361e9a3fcc4151b791ac638d87190b9a1ac23dbc02f1e6d185638e871b077a552a2e7c85726861852177c4ef0e361c642e782ef0de11ed620090108f63052469446df8d021b7a3d4c5a70d5236ea3d3c71d0e360ef4a244775808e08b48ea476f881e01649054029805203ac042476b88ce0f3239cc5a71b691cb60a78d488dbf1c7438b822f28ed1ac627586f08d5336d42018cda8d2302543d846198b9236422eec3690e5d17062b384b88b6f0c64a1145498a922a8c3098a8e8a93182c3048a9089a7161c20091e8898316c42ee424786fa0d3c143839b048e1f92245c11128d250921f5c36f0a8a4ad215bc131233a0c0ca35420d86820cec17841fb83f63a8c0ac8e2e83f7056c0aa8faa839b4f8c0f481e31c91033606690cb214e104486840cd819a42e41fe90de819b0f7c20280cc835f0fec04740b9922a245c17f891280a7078c828404f8df61be484b81af009e014c7378d59211a101484a405387f6103484692710399013e0d786fb00d2013c73780432635013e37c86fb212e07340d786fb009e42342169270809f06bc37d86f3213e1be484b806922ce415402784c11f2e01341ee8457212a487c78280eb03f5013e37d916720aa013c961886a809f06bc37d86f3213e1be484b80690b820adc02788072391013e02c876f009e3d64838909501d2014c78280b90366407a05cc02d2691024e11683e280a703a40148053012a079480f83e31996084484d84630171013e037876f0f6a0eec1f581e520e2407c0ce83e3009e332c84a8211045a070484d8f050532162c23180eb00521adc05c8691012615fc10680e287d7055c9128f9705670b348b141af8df606bc838427d82ae3e5a0d7c6fb0df2425c1f58e6f035e07360a88fda836708b49be41af8df6425484486f9212e1bcc84f83eb1cde48a43fe876b0fe646bc01781af00d217040d984410bda0ef403b916720aa015c0e6909d09223d64074808503ca055c80f8f97033a012c07e81bf004a08b4111809e839b015c8449097213e48a43fc886f0fe61eb42c78ea11b4a191c2db81cd203e067413e82990d6e1a442bf81571f2e333402582bd05664e040df833926e909f684a90971d42422481594ad045e3c1406e909b08c219d464241b3a4e206cc84641cd83ca122c0e6821104f90fae0d786f30df61be484b8ea12112427c83890950b1e0fac2679021211a134c7ed916720aa1524400915b079248143ba845f00763e5c84d8ccd203d1526810942e87d7163c1f5908d0a920f243f991af07a241548b3806b1fb649340a68f968a93115c22f846121361edc78243eb886a023a1e8c5bd238d06ce8b391c920a906be37d90890df237e484b40cda1660ffc8654069aae600ce2cc86f9006642e437c80331d461be437d85eb019a00ccab59096806700cc06680690b3216542cd85810df61bcc0d7957103663ac47248e6f007612f415087a71dc906ce37d8599019a55c473f41af835e3ab420c90be835f55c430486071c923ac473f84bd035e00ec8ac4033819a16642cd85eb0df6170437c861900665594aba841907fe55dc72486e503c64f8c74580790ff500ce37c86f30b2a16642a4803321720ecc30c80690b3616042e0903f21ea43c40ca81e300760a8430385ff0c1241e483181b30bc24f6c3d187a921e61b948b9902107a2434435485b50e9900ce30c854900d216642cd85eb0b021bec37985c10d62182436f90c320523e240f1907320b21ecca4585e122ce) (ReplayFast.packedGroup 6 0x54c42068423083242922f2c3ff081639da2eec2b911e9176e20b8e848baf150c98642b98572173e2e783bd077e0f0406684d30aaa0ff46dc8dbb0a6503361de83bb0199173e1de83bb019a0abe1dd8555055d172e20d94088b6f4f9499e42e985d244a22d8d55726150f2e1e594188b5706640cd87cc8b070d8c2db455f8a8249e499e44d38aaa370c6e2913489531a9c9c943cf850e535a1e5c0ad23050f263c78827098d0ae615c850d05dd0be61bf839e85df0eec1de84410032004404342e9a28e4cf2172c6a7020e4e4a15cc36102da004400f82b9135222ec06380ad1ada1e54447933d07763c3422f8f1685c71c6489a42b98a860efc1dd930d090617f40508d3e855f36cc6da9134853700f49bf41bf85ca0b8a0d7c5630ada18fa0a3d4552475024e089810f156d023659f81111559021602c802d0f49017e2c485da80bb00ec1e740418a8a1772013c6e109e500160028d9901262112002c14700821db403c82b9028e1ff46c6819d028e010430a858124b2009c3fe800500f637140d786791b061edc8ad884f0ab235fc1748d950b5a175a020c1470ffa37746da81af000a009c6e286790f6e456c427931f1af5009e0a387fd077a00146e287f9035e1c7438d819d004e01046d78dd3005e118467b805d1bbe17242bf85a51bc2017c6bb85b103da015c6c787751a0e03a404282f910a64aea02fc041028e01746ef807910fa363a02ec0411b1e01040a3805d1aee1db4323829a80bb01046e280271b5e118467b81470ffa374c002802f0ff206bc0f682af1a0e1dd46c74041804e37143fc823709a601042308ce680831fe425440278ff2157c0a387fd0ff206fc002802f00f6051c3fe8dc5008211243fc81af0b0e469c8ad884f004e017430b85ab0ce2413202ec587004e06bc02e84c11aed01762c38027028e00140d7819d0c2a16946f08d5521f61bf4177872d1b3d009e0a380051b8a1fe40d7802703ea07b42698d9f1aee1bf403c887d21f6377c2d686770bad01060a387fd000a1fe40d7852f16b6009c2698dd303da35dc3b6807910fa096424b4027828e1ff4002819d1b1a363c0f685a10c2a35aa002c027000a1ff40204005804e0014020ccc500822dca002c7f9000a0f2402e8cd109a632f202ec06d079616ac42b83cb0b06017c2d58dcb033a1c6c38e83bd1bbe17242bf85a51bc212f42c3806d1b8a1fe40d78719006a1184898915b109e0234338866f1b1e1244122887d1a0e35dc02e8770811b06bc2eb85b1011a35da2d5c3bd0ff21c7438d819d0b42134c30c857e8b070ef438e871b033a36bc6d885a10b9215fa1e5c7f90796157e6d784a989a6360a1e5c1af0b56371433b85870bae213c8ad913100da1fe442b823709a6339a02fc06d0082017a1e4c0050ff206fe6e984d31b1900160df8004857321f414dc2592aa102363b686611909017e219808c800b0a6c2fe83bd1b8a1fe40d7871d0e3606746678cd31986160c33c85c90766117c2bf85a519aa12a465285cb1102213c426915b10da3cdc80883c9000a32b42e7855f079632e465e822d0c8a0a6415c86b3198207ac02f45cb999e16c42d68cb919ae01e443e922f1afe1a3c5b544a98cf2160c898915b109e175c2d88cb9079701e443e8cbc853737140d781bf199e330c2d58cbd05363294898915b109e220214dc6470ff21dd4aa841bf80823d1a0a3c0271b7502de90291512341017e02f8b27121a18043a6405f8c06184c48e874c804f37146da87f907be1c74297871b0e3206742ff80270b3616fc2bf80111006017c05b866f092a018c1308d8f067a1c6422f826713ad02de3418d9880bf1c7438b867f0c75009e6da805f08be11840138dd3046e33d2013c1470bfe36d402f845f08c2009c3fc83df035e14bc26980b71ba633dc6bb822d07961dd40f586450b4a341c6cf82b90f6a06fa02fc5ff1b6a1fe402f829b1b1a185c6e9858d035e172c6ba85e50eea1ce467a429b80be1fe41ef81af053631a422180411076179214dc5ff00be051c2e587f90c2e009c1ef852f0cf235dc0f68cd1053612520a3c6df0bfd017e2ff87f900be051c11b84d319ea1dac2548cde8dbf0f7c29784950953018c6b5802703da12a20a3c05f0bfe009c3fc83df0a5e1a3c05b86df0ed6051c3ba8ce303da0a6c65241479a02337c0f6814719511dae1ef852f26991b7e1ef852f19ea011c11691d50929017e33885ff1b6a0f7c0d7852f0dbe02dc02f8dd31aea163439cc7f50ed5017e29783df0bfe02dc6da805f2262456c4278db50b0e16bc0d78d0b053621ba36fc7f909a63662254c29b1979017e02f80e70951185e38e871729b917fe1ef91e48bcb0f7c297849489a71c7438b85a1045e190a14dc041107506fe02f9276816f018c24a40279b6a1fe40d7871d0e36067401380b70b36371422f8b5b12421ce205bc027053600e43fc81af0e2e02dc2d281bf0b5e134c6e084c316ea2d9c303917a89a73cdc8a88b7c837f36f46eb845f09862d9a05bc0270b1a0a6c01c87f9076a06bc38e871b0e2e1c640ce80b7037e36f422f8b6d124224745b783cd16d617fc2bf87f30cea16a43d68dd50e9a47042e38d751bb21b3c91241bf816e009c3fc81bf08be19e45b541bf804e16340d78d87079633bc3b5915b109e134a05bc0270bfa0a6c01c81af0ce206fc05b83cb0d1d)) (q (ReplayFast.packedGroup 6 0x22aa0a2c0051ace16240f7802d081e47a40ad884f1ba245bc23e4071800a359c0eb8ddd0b12073c0388da7011e336c0f78def0b5a1ea42778dbb081e47a40a78155109a354469791af01fa05141f447a983ae37bc3848ddd1b4e00146b3808f19b607bc6bd87a910721ebc20d916f1b6a468c354cf411a5d075e6d3808f19b6075c0ad8dd083af075c37c8dee83af073c0388da7000a359c0478cdb03de00b437f8ded1dca1e8c3d687a91af617143fd41cf839e075c6dd84ef8ba2023c66d8da7029e056c6a895591ba1075e00881cf033e1c7438d81d71bba1714277857e83af369c0478cdb03ae22aa23ec8810361075e2d780051ace16240478cdb081e01c46d381ef23d205544268d2f235e03f41f484cf0281073e1668da7000a359c0478cdb03de00b419e83431af60bcc178927103ad01c66d380051ace023c66d81ef005a0cf41a181cf059a11f40388d7b05e201dc0ebcdbb244a1ebc8b78ee502b637b46e886f31102525c6ee4071839e369c0028d67011e336c0f7802d0e3a1c6c038807903ae074c6858dbb1a6a13bc6ee840f0b5e496c59944ef9b4e00146b3808f19b607bc19a83430b2e1664a978ded0d520a8459d447d867a0d0c179807505e9073e6d3808f19b6073c03a88aa839f004402880171b4e1c7429783490a4a35ec23e8def09de36ec03b86b1236a35446e880690e1e168c1688ddd039e36d2277cd7b0b7a11f46f78da7000a359c0478cdb03de00b438d871902b6374437a8ded1dca1e8c3d690191d8e354403784ef1a161bc412585c71bd111f66bd80511b4e00146b3808f19b607bc01682d3239a1ebc8b78ee51bda22ec03b8dbb114611f245dcda7011e336c455c14f1aa1228e89086a8910300146b382a10dea37b243fd2571a5d21be008819f0e3a1c6c20583ff1bba36d42e285990afd20e619e83430d960bcc8d54835802200146b3871d0e3636640478cdb03e607946ee8d7b0f66067c2e288391a1615fc2cc8db51bca14bc2928dc5090203a420a845f15010d1e6da8de5000a359c1a3852f066a149467e82410912085c72147a5a71605d23b8c30d11e91cb608881708e4745f48888f7a867f0cfc19882c08127069c10e408d812602322eec00d23ed175e2eb85dd1e22117c78445dd88c6119c85445d7a1ba3c6423090b6832b06542c9803b0c55173e1bf946e85f30d4c17c43bd871a0ef22bbc31322fd134e1c7827322910efe1ae9424877b0c4c27443bb87163682177c07d1b6d0b8e9df81e503e6419215cc87f1102078c75d42af8bda1c32131c71507165192066c347124d008e20384211ce100460089334803f397481a4011803e063c008801f0a8e059c89a80cd077a0eec6da8dbb1b8a0ff4286898a8023004400f82e3019a173c28689be8023004400f8547019a191c26982af04c61a9c011886f1105008e1aa87230e4a17f422f85390bae271200cc539095e044c41a4011803e1dc406685090a1a27bc4dd801f0a8e059c1de8023003200441dd913502820224099872c84c70ae4177401f803e150c13185d70c620eec1df948f090515a603e8df0803f22ec00f85dd13a1007e45188bb0322033413185770ad200441dd801f0aaa031c460864319d244d43d280b511551e961dd87a519ee117c67548a39176064406682630022007c2aa80c71146233c460c2791181233e48285770ad20eec32188dd19d2184c0578cf7226923066cb9135066a0d1c0028238917703342aa82630e2e44d41998d970d024572440d04703ce41b23d2c0cd19da33bc49047399d8a11847b5464586c61e922b8c0d12405098e440826284cb0df4a3742638c8a15c42bb866f0ad20ef41df85430bae1254132826304c2365c89a87170c7a2434133873890df443422a472d8d5234ea322c0cd1236191400c80110a1a0224396886f136e26a425084d290df21bc24f84a313991cb645d88cf1182127443746458ae215a432283fb0bdd191628686450e59249e002823a9243155489a491da6024bfa48dc5710aee19bc1df83bd092a1c5c1308d970a8a44d2314c35d0c511ce639c89fe921b0efc1dd854b0186120a485c37d299123ee0aa8f6e91eb55548888daa90370d8c40d48f180fa38f2443d4e90fcd22061de8019077e007c8dd849290df0ef41dd886f2606100443ec40f1ce521be1de83bb2142172c863486da84a044481c485986e6457242bc1e71ec5214e1c3955c90370c641d847fd8f2e4e5a3fcc62d25711fd61b992088993529492584c88fe705943c387e9073d1edeaaa813328d51ed637f87031cd9060e1ba81828f4b0c4c40d4775a81e103c20d907e8ee31c5c0b3854d22691dae1aa932a8e9b0a3418984c3871a0bc21e0c07d1c0d0ae6011801107760f0489a8167066636cc397811f1a5a130c4f082b911f50f0606683bb1b6a001419a8343004600443b584c3078234bc09182c3000a359c1de8dbb077636d42b88019062a1c146ee87fb0e9a221a3b5c0cd000a359c19a83430ae200641e0896905860c543828ddd124e1fec3a6c1e71af50f060028d670046004414c82a5024634ba177c3bf078237ac6f68532819b0bbc2ab80cd0c891ce615c890a8e5b26a44db85770ad20efc1e089bb0c76181c6f18de50a650b8e0b3854705c51b7e13991568c8b15142a389bb057223c230cc28724e9185e2a285568bff) (ReplayFast.packedGroup 6 0x22ee0108017067604fc0078167121a0474472895b021e346c686815302663494284897c86770cec0cf80170042068c45d490d801e00840d1819d27ed241606b894491bb154c3ff48cf8726067c0d094ba918352ec3f246ef8dde463245dc2f12a060bca455c971061a2672451c9630d5e2702446c39304e1220648780ab11b121fe17f95068bf7186c3a4832d0672457429185fa90df02bc0568ad28a93152451c8a3f0c0e290242ac8551c6e3f540aa8f6c90ab2154713814f1f1d21560a581491cd1213e2f28e70909b0ae448740138026002406348399a0a062241ac7130a721f3a28ec53f02221cb41e287910f1e2054413846b0a3a131a3c6c37b0f191ffe1be9387272d1fc630987648fa31e5c8869239268e115429480d10f5f191c24b47ad82261ea63578668851f0a3c37d47a381ae4e3237bd3c5093204a432391f0851f29b42a3818f1852059c27e85090a1a310461e8c33095e01fcaaa855102661e643cd88850f0e54fc0af82fd061a041c37b8bf9188e0db438985390f9e112c14782c50d4e1c923b7c3c5093e42ca3b3c647232d1d961aa912707411d6e2a6863901864a2a334d2f90cd2368206fc3ed09e902ee36e86bb046a1d0a04fc2070176037c04f47378aa64e1c0c447118a9a4ae4955861d2a3d1bde1f586f717f11bee2a385568def044c61e41218a8a1d1c09087488ddb49f4a1244c98a76045c26446c782665032334c8270f3508d63348663039d00a620a8028844f089c11a834a85ab0b54168904e85a73f341698fc28d7f003c00b808684bf097c14083910cdd1aa620384a51b4649da32bc56d062a0a342b785630591187e1f1952d01b918761b994e326e6457431181ce8243171c8ae85f5024118562fa85c9039d0e9607683a502e9174628685ed0e0d16061aa93ec8aff154c279455b8f16220c289cd8b267a028427dc5fd25f513ce1c58797221a4d1c9d0873c89df0d0c38b8335000a0b0436444d7809211fc1ee85a30e650046008901a84130044104411980220462093c011024d135600894fa89a30044a3944c180223be225dc0110cad12d6008923489030044998447d802235c2227c011089d117600886ec88b3004477843e980224ed21ecc0111ac10f460089194868f004430f42c980224d2a15dc011267d0ace008930e854700443634229802218720ecc0110d7d075e00885128243004409041cf802215fa012c011004906e607487fe83630c548bf405f8b7a0194804932900bd051602183d681f71fc417a81d8816f0c1ca414071800a01c46ad8d630546344a038cd2b05420a9468e405d8b8a4f6a014cee10ece00a2027c0051ad6355c0f28cbc806720d405b8ddd009e36ec038852b00661bec382805d09e6374407d840d07fe336c1598db481f735446f7833d068621bc6bd82fb05b62d2a019c0b71bba013c6dd80710066017637d87051bde13446e84033809e47940088b5f016e37740278dbb00e200146b3871d0e361c5c29585bf12322d8c380857f1bda16042cc8db50eb634bc02e880107a235ec9118e61006613ea02ec03b22b645bc02e86af036102de0278dbb011e336c20780051ace02dc2c4876f23d102de0028d6703e6073a027c83500e202dc6e8804f0e0a3772027c0fb009e371421092af19b5013e0028d670b1203ec05b8dd1009e37bc038852f0a4a05146a881d7037234bc15a859f0ea2121c908924502f2336c048802d201d075e3d1916f0f5a213c42a8d551af637b40cf85a30c2906e60028d67006e1c0c6f64145816e374407d804f1bde01c40028d672ab2158c38182b51bda34bc6aa9177006d03ee6cc8dc5011e336c0a28db5016e37440278def0e3a1c4438b871903ae33f45b18b6503722d6c22e845f08b2379411993170c8615943b28b252ab216743408ddd0e6235446f68de9111a1a4c6aa87370fa2213407d84bb09ae12d20dcc145011e336c0eb8cfd000a359c6da85930076013c6f7871d0a5e149438b845709023bbc119876522b6377442785ad1da6355433881b91bd9075e6e28db50a5e149405080eb08c2120c54041459b6a05146ee841b039d05166da814519b610546e241459b6a02dc6e880051ace0cd41a1806d24ae1bfc69782c91a8637b205bc04f1bde0cf41a1852b09fa05146da80b71aa213dc26a88771af60bec16d8c31082e10646ee902119b502de0a28db5016e10640e7c08f19b502de008804f1bde051405b8ddd0b861c7438d81cf123215fa0e7cdb50b2e37b425e8b5c816f00146b38db5007601c438d87170b5a105c05b855b234237b4697884f057603f4114804529e20d1a0a2c04f028a170c6ee81cf03ae108c66d82b3808646a20ebc04f028a17442e181cf00ee35ec15981d719b5073e27e8d51029a1aa4383414589fa013c6f780051ace14ac0a28ddd0b12073c990884d0f5a0f646a884f710aa21dc6bd43d9809e05140e7807100ee075c66d82b3231235ea159c0051ace37bc6ee8589264221343d685ad00ae055c93d82b31a5d075e03b9264839f05140e78ddc828b004427e871d0e3616646e683d8809f01c417e8145009e37720a2c0710dfa37440a281cf883a37120a2c071028a336c9468d7b000a359c0f3806d0b121304427916f0dee37b401b887e828b49c46a880710dfa05446e840719b4e023c66d81d71bba01c40a28dbb24e2))) (q (q (ReplayFast.packedGroup 6 0x256e117953a929f0d7c99c43e9862a0fa20ddc0050375251e1c193ce889f0e54227494586ea44f431c80c30dd20afc9a0426f872209ba49ec20726c124ee0cf950c926b06840d1871907220d2a499c0c324d5248638b94de923701fc24f8e9892330df4a7093589227447496e490585fe0a1c154490185fe487247bc3591ad90c1648d895d060a256a471c131128d236e3cb8920919f035c76148c3810e508245bc37f06f6255a446c0d70c97128432593a291030fac027484d833e068444646ed81ae44ea356c3530a7e05ca355c6ad0d561582264c1a3033a0dac16044c3a5be155a23dc94d01ae22f21b3d4db26a90d5e0d1819d24c10b9625784c885ab068c0ce82c305ca0b0215cc1e719710a761a986ec83073a8c7f981491f5505be2bf87e481c702ac0b740538a9a060a00fc01f071a038c19681a3033a0c6416182c105aa1b0c029838f07220ddc0cf829d0de60ae4426892f122224b40ff85530e2a0d7c098919d114a3f2406b847a85ab005c8b142d3838e04c47e1429d853a0b541698fc885ab0b6c16a9046853b41bc16a8fcc80a7038c00f838d122a0c640cf819d202a014c83840e3853a007c1c8838f071a261400b8021027e04c44ab8017003a038c90988d4853b007c1b38021003e0e3400b813f071e0074071800f053a021c2618881114a035c1ab4881833e06740e38d4b2002035c0d388ae8987003c00b8087033e229c9ff890e86af04c4794429d803e0e3c00b801d01c60e340078021033a24d44ad88b103fe0d5c06b82631e72048c14e8f2286cf0e341c78947128a005c010813f02620e341c7894706060e9c7e442a18252130a00fcd990342068c00f83691155007e150801f12820d9c46d83631266531449e484d833e0674426401f85420d9c00f88811dfa067410b90149103003caa246bf838e3f12150c1a1034622aa00fcd972282007c1b38363113e23444578541293e4cf200fcd9722820d9c007801d018a0d8c0cf819d0d7e0eac00f8edf1de63bdc0f188d9122624b41508e52803f067c0ce8881003e03ac72c8e4103c6392a455cd97069518664c0893526be25e2289c2ff07450b463f3829f8efe2214289407182da0642027c8b70ad6003c0d080210afa068c168818f023a1b2402783af075a0ea414f834b0e3201c44b9896512e2238c1c58553118648b409481310986256a027c021001e0b440c7811d033e005c0ce861912ca22bc461804f1226021c03e8e211c36078c70e404f801e005c1d383ab1226021c0274619801e0b440c788b7002e22ac17e83a707560c5c04388cf009e24b449186191229013e0cf81a1034606744ee804f0695233e0078017010e15ac2be86c90042047447b889f1202236446186af12c122ae2b5857d116e1b24010800f023a22ac47b88d91186233a455c10f119e24b4491810f001e005c04388ab0d5e54542868f9502b63ea2467c30f1f0922ae0078017010e2294491891900fe54523b5c5412ab9130e0cf81a309850b4616886dd8a123ba2254c10f09510b460108017028222dc45586dd115e25744b581332aaa1e5c3cf87e511320b443b591d312e51dae4ae92cd0ed6256a168c95d06aa1b2c4678973259a1d1c4ad839705a22412467c355033e068c39186d11b5625144ad82fd23c51fbe36883ce8dbb1b743f789908dbb22dc455835b0fde233c39a87710db9233e45b88ab06b6233c3b888c8919f0df445b88ab127653fc3f2872311560d6c3cb830d119d24ee1ad877113e1233eaaa894f2906233c4be48ab92e222ac4ce89eb069e23d23f7c19112d2003c01081230ad615f445b86c9002e1fbc49d899d11661abc043891712c301f4716493b802e008418688a311a224ec4fd92cd027e26040988d0f048e45844a9493b8aa60df4186834f033e0684a7f94830ffe1f944c08953072652ea19dc37f0675228e1be833b86764a9a3f7c969001e0084091856b0afa22dc36488af12ba25c41be8539127625cc2a9872312c225144b787ef1f6224cca2688a30fc925a60078021024622dc4618113115e25744b8837d0a7224ec4b985530e4625144b0896f0fde24cca2687e526ba228e9af84f311451fbe1aa819f04ea0dc4a9a82670bfa0e4c39387ef12b52586aad935d0eca24cc30386e9114524ee4ae88b712e20d541be81670e324b344ad813105a224141cb865f228225bc1b8955b126524161be890527351b764ec8017004214242ab852113c64b3436e8d029187044408988e2916f185c286800f002e022446185730a120fe42b583db0042048c0cf819d116e25844b1811111c64aac38186ff1c7e244a45bc50d001e005c04485730a120fe42b583db033e06740898963116e25a47128e231c363874713803b0b2640244d9925d1276069c48c49698a1a14242b5800f07b6005c2b983f90112044c4b188b700fa24624b1c96312d23e8420a8f9892d3100c2048f9a92c7389471183fd1c4d230e30b85090a1a276400b857307f200840998141135615ac00783db002e0224461807f1c6638d41fe8e36924f01fc9e949218252523248dc301061625da472cda7228122ee1ac94c08677223c3b194fe85a30c0c183895c853f003c00b802102ce243408e833b027e22ec14f88e3026234340888964853f008400b833b027e36940cf819d11ca0a7c69882d11aa5239668a82d11a19) (ReplayFast.packedGroup 6 0x5f6098816f838e3f1a09bc34f1231031697f891d21ca106c74c40b98a7a1d92054ce07042e3ab2010c2e3277e402c0f69040803b067c0d080c5004209dc13a81cd0172198405488b3126e268400e844d092e034412e9347240e52ec3cf86cb0f1622649aa88e9026e265c8d6893b12ed0076062802104ee09d405489371166073444085790ad6003c00e86430192263430992e2815302e406280210cc20df412f81cd06aa09d444083a10fca1f9c3cb877f015205bc4a19355120e04dc4f8855126b2062c4c280d1109904de010844d018a1984109817c81530d541be83a10fca067c00781a1003a032409b94bb072602a430c413792864d7c4e940a9a21a1e5c1be83550e2619c4122856b033e003c0c99347291a474c22a82d901aa034c16d81370b661b3c3ed85f30caa216c3a9935f113a1d3c42189c107ba02a41e38ef482fb152c0b3844d0ae615ac007857d03464ff4019845902fa0f6c8b5416f839a05bca26425f8042031433080b9039a09d40cf81a111aa229ca2687e50fce221439888bd089a52ec109c25d092d07360629161110227ec062802104ee22044ce837f04ea54a44a0819f034251bc3f294bb016e0e4c4c04021804202e68b080c4804322041098021134227ec4fb837d06aa0e843f287e70f2e2214aaa92d713e2274c027c5091b99008610980c505aa0cf40e680b9004206746b285790ae615ac22e804e8043220410980c50af215cc2b5819d04be0e4c12e80211336267491f863b131a181c8214021833e0674805800f002e0084043813f062239247e0901f03da41043828151207d07360628881042615e42b9892d122e11ec1bf82a104be097491f853d123d02e610980c505aa067c00780170346067442b835720aa07347de924d23c6132405c4357833e003c00b819d010e0b8c72b87010e0a013c18a835720c6458c0a88fc690af0b54109819f001e005c0ce81e303ca215c04382e30e0a3ba242bc0171cde4934264804e867b0314440819f001e005c19e89611af611ec0f289b688f7067c0d0892d1182245a16ac213050503160628213875e0eb40c78212818b031414042cfa1fe04c49c642a1a4d61d9423d935c849704c4183939a818b031413c824b122e252445982a10af215cc2b5857d033a3d0c06b82cf038e25dc1ca87491e961a0c42b42cf833e3d3a125c2a10e320314440926b02ce0dc48a08377072a0b3c1aa83a10fca1e5c12588b126b24bc4464424b818a0a8493583710e32059c8a083950afa15ac2bc85731e86003c00b8021010e04fc16a824b122a04c406b8f34849701f40cf819d277e395c70b868304963aba16ac017004204fc48888e311e10b3e2be856b0af215cc7a1819f11a2254c496898101ae071c7a742a1818a09e444082a11342255c4fd88b722fa1f9c442926b059e274c29e935d0eca1a9c2fe899102f20d5c4b942a1818a09e41508917129222cc2bc85730ad6003c00b857d1e86035c043807d1c2d0a8644088b705420b54496895301ae0c44a5542d5818a22dc150926b059e0b5429e93850eca11ee35385fd132205e41ab804e85ab1c8c4a642cf818618c44c842a1910222b4468917d0fca44343cb85790ae615ac0cf857d1e864d1ca4684550afe11ec09981310c8e14f446488b11dda1d9491c898b0e0a17f43434213921a013a062c8810af215cc2b5819f0afa3d0c46e83af07520eb449888df11a2229c456871306be0e1c062893511ca450446a8d7b059e092c45882a123e1031638988a7001e067400e81671aca3694062889f19f60b5410988ae91bf23741d683a9075e003c00e89b3137645040b380c511be33ea4ddc19f1af625846d381e3122126ce2be856b0af215cc7a188dd07520eb406b89319a12342c8a048dd84fe15f42b585790ae63d0c44088dd11a2229c45988ad22fa1f943f388850e6222f44d7857f11a9237644088dd126e250449889bf1285237613f8881138a26cc4a480d7070e26ec2a3857d0ad615e42b98f4313424d1c3e588dc938b22044dd85472a5226fc1be83a10fca1e5c3e389c501ae254c4ab935f0afe25324e2c57d0ad615e42b98f4311ba4d1c4ab48dd8af215ac007801d03fe0944323923f0c86032446e49bf910209fc4d9c57d0ad615e42b98f43002e26bc32189b291bb26fc4ce89fb2a5223724dfd2e5137e1c8c94589d2937f48fc4c649bb8afa15ac2bc85731e86003c00e80c524d622cc49b894911d2035c0558ec2936f021c66d497392e64a9c4f149b38cba36a404e91ed230e1a1a4d7c65d247d24c63918930931744343cb855313160622472c3a9075a2392460c8c1289926ae09494369353181c29e837f0ec926460d0819d06e209024c5d28323a50bb692a92e70e850bae009808680b70bb4175834a800f016c04a80068aeb15d431f41b9881206e24bec85f107e13d24bcc275227d25c61ba954092df16fc2cd926e8ee33e440a48e6a89a30c5426844ef8e3613ba113c005044d1cb61a787708bcb14ec39645cb881a1792182c4130b9502e618280b892d703441f249698cfe453201fc03f1f7915de1b2941c866b0e342bb428f851e2bd2066c335019925960028cb492c300146b34213842e084a167c24b059d0b5e1c082d68fbf0e049b34323864651b218ec31d0fbd0b261c982c889a30e4c268495d86f64bda104c4810411)) (q (ReplayFast.packedGroup 6 0x17cc72689f5119a23fc1e5c3b3076e0f2a405c3271b9a269c45f807f118221323bdc14d22511bde05f8327117e228437b87a70abe234a2f9c5f3120614fc4e7448187720ed424046158afe156a268c9ed0a0626e21e4d19309b502fe1e488a709fa02fc28484d1139102fe4538509114e13f430a83990d6e204445788a70c2a13f42a18399064e064430c877b0bfa4bec0cb80bf07b617a4343866109a227cc39189508ef70df426889db0a721d9230cc65d135e3614976927e8c2b22c430a83c9064e373445e461589fa0c9c30a84d10a1226c230ac8b109fa1dec251807f084a1854404880f101602843cb878110ca03c4068861925f648fc2fe93628c330f24284837d0c3122f64d388bd118314144e148bd87920c9c4d3807f109b0ecc1da884c916f48fc459d1530c8122c61e488bf0a86155c27e8509115f1344465477b915e13f4284877a915f0f246e689ca915b035c81380f087930f24453c5570a8e49aa452c5011361227e282850313b522763a890052abd220632e91ed1b52155ca9185cd25d9216e05a8f3e90af14fc45d484d9d4642e495790d0907f01fc7464427893e22821e4c4fd0792142421384d113e5109e213865f0a1213f419392cd06fa13444d8895112fe232c24f842501ae04c4a058808884b0ecc1da807f0849204626889ec884f142427e84270ef713444f4474f87ae0f5400495488c2b01fc1d983b501e61094405877a8793142427e84d10aa60dfc38a83b307720edc4ed853707921f7428f88fd0fca208c09894ff098a131c4bf896d0d4e041c1b683152541109e3a7837d0aa6185442688110a6e0c9c1d983b50f4e26b4462807f107e1fac40684270baa249241fd4ff07d6259a408c3b30e9e1c541db83b90aa61f74408883f08d217f43f28615109a15141be83a1069a457230ac3b9076e1852426c3271372127419389b90766234c03f884d011e39fa426c8d3064e26e403f83b521964abc74c474f907e1d3c42689fd259a260c1be8131060e45844aa83a30fca1e5c0c280d711a5213641f926b06ea0c9c1d992ab1fde42ca3a7c3b3076e1d3a41fc3270f4d13462a884d12326555241ac50511f11e9e24e84a11171157e1d983b70abd1e961f5897482430e5c090474f86aa14f43a743c987660ee429d81110792509a3a7c60724f24b5a240c4811056136a388c77f28311c062868dcc8def22d403088d68ddb0dd409046578aa60e2c32b46b7a74a0dd40c846579b42140435b46199b422722193c3270a8a13d62868556864f13d430c850d064e1bec32b89f313b623f48db878b0f2e45844a892cd070e25fc098818501ae232a32bc71307720edc2a881330c3a279447c85410fba147c3c58383259a1bb230ec55107720edc28088350cad186627a850d064e1c4c1dc83b70aa6186409989db0a721f743c591b70df623f230cc5530716143419387130c3a147a27ac50d064e1c4c2ab85210a6a0fb427a81290c320e2c2a9851e8c33143430c855707da217c068852109ea04a48f78547064e279448491b70dca1e2c4c3879707060612376c8e7236e25ea28fc3b9076e147c3d08188864f143419389ed0aae150c2a389df139e240c46981110a6a148c29083b3076e02b4a0d8791102a11ac25089f507da4ff48f7866109ea217c372883e864f14342ab85510a6a277c28084d1064e20aa2bcc57901a2062c903879f0d962264a0b83ed0d9f49049fe46b78f361d7426846579056134231dc8a1272e4584470461d8a6a155a30cc3ed0aae45848cf852112f9185629e8607251d17de1dc83b70a3e1e843ca818b01ce05d22f9c5410a7a23ca2bec6072679157e303855e8af30fb437b45738222131a2b5c55109a220c43d0837502420ddc6d045118aa2134441887a107750c9e2a884d110621e8424083271b4113561ca812089a30ee41da813309b51336353804082cb01f4187816489970d8c8e244c98996144426644c1840e0cbc149823b12f2011c00f44bb815a1bb49cb44b587024b221e7d1fb27ce0f3a240c3b707721f3a23ec34f021e4eda192c07310d1051e0228146842b0c9410a87a488f70d54389837d060e0b5c8e840b98c0e02e222ec45d021e044c57f445d95ce0444603444f804a18fc31d86bb25010fa62ce85f700490f662c286b6801f003c30a4235801e08d21e8c00f0c390f1e00787108177003c05d4121801e04821abc00f0cad00460078010868f003c3d34209801e082219ec00f26d504660078118824f003c09342e3801e135216ac00f09a10b2600784c08577003c25d42b3801e12d2151c00f09010a86007847c84bf003c227425d801e0fa211ec00f07b108a600783d08427003c1a341d9801e0b220ebc00f0575073e00782b2839b003c151419f801e08a20cec00f03b1018600781d6804b003c0e7401f801e009200ec061244d005e91b872e801f007c00e819f001e005c0ce88c283430e2488d401f91020734496801f122e0d541be801d0342067445283a10fca1e5caaa8929047a243c10983710a7a08e4499891e847b0df41aa83a10fca4d7c48f857f125e248c29c955b25e224aa0e6c01f24d6245a00fc92d003a06840ce801f039a0d94050823b0bfa063c69f88d884270d5400e819d0eca0e842fe87e72a6a08f41b888d8839b00740d0819d24a2007a0d1c7632899064e8ce911121fd) (ReplayFast.packedGroup 6 0x1cf496e80f901a2036c06c85b30d32191c3288a9d049e0aac54f854d06ea06b491f915d151a17f44ae821b016606ac31541ad817e231c14587bb0eaa20cc0d6821b04321844050939115190aaea3787e7110a0cc2127ca130f1a0aaa04bc093149628f40ff8aa107160bec54e92dd0c9e225444b91f10f9204a412781c5012e292c5508a3d0e2a0e343a68a5b29e60a1418b82f085f7063c17d8a9f2a162a340498a4b147a07fc550838b0e2a284c065835d016a4c2c77e878b075e0ea43ed82d9050a40bc53542fb947a0bec05842d987161c543cb910d05b21f6a17dc35f0126292c0ff8aa10aa60e2c38a85b1151a156c3cb910d0fb6523439d82d9268e1cf414281290d9629ac0688647071a12643b682fa822b0d8c14691cb084d042ea5380b1831e284a04bc13114d5024e55080b10216045453c846b153e0dd42a6871714b6059c04987f5153a0c3404b4093a5724aac2ce85530716296c1a783a10fca443439e86470f2e4d1c06887e70f7e024c2bf849b8c7e114c24b448187f2005425c4093a57218b45468a3d0bfa0dd452d8187145640ec0d38093206a1184814446b94b629e42a9838b069e0e843f2910d0e7a191c3cb93470fce221423583710afe2a3496b853d153a1d9413a85fd295e1a22235c64701a228f4198c731055748fc5464115831e042e05f80b114b60914550838b118e284c1ac82ab14f20e843f287e70f2e1dfca4693470afe2a3429f86ad2a6e042c08a8006812b02fc1ac83a10fce1dfc2a0935d0eca362c89485f1012a52c435542ab942602c452d8aa106622a7c2a2846b055628f2235d2b3071e081c139863922d22a343c5951a8663154c4488a3d0b622a342358541071e154c1c58277021e47ec916878b026245a4535833129790aae1b4835925c21cbc54a85fd14561a9c08b94a5034e1e443c787c30faa0aac10d43b9a94a2a52058caa1016208542a9818f14f251341aa80b70fca29ac1c9828d077240ba058caa1142602c410ac3eb153d02c60588a3d0532154c46385b1151a085453c858308d72a7440b84f31105085605f854106ba154c1c5871528de1d949ae87e50c1e180c10a8797221a1f6ca46873b0e7a03e416c86950b661ef21dcc315063229ac0c98a78816302fc122838b118e076c53c835307421f943f387970efe52349a383b90afe2a3435680b101ee001a1dcd5370a762a520edc273063251d204bc9131496081c2a9871506fa0844a558193074629ac3f2912f07261e5c8868a5b0696523439e834f050a04bc32487db012e0ee20b7d2cd14d6050c0988a2b22c2361452581db02dd109e3cc889523a6523436581290779109613c94bc87970d4c99543b98ea61dca1dbc6e507790ed631a8732831b0dec9d5402787ea009c27c818d09350c76a37831d0fc90ece110849681930fb439e873b0c8e1b2c36740bb86ea0ed47f783b300a5006e2a6871702ce049c95592b91b0a0f4435d86c107d202ec29984b90036003408080c900a50ed60268f41253625c21d9c47f12e10c7614187e085bf0c7416f432783fe12d20c3c3750a9a135c029804d1aba0f742cf8970824b1c0c39740bf824a061c05f818f07960c9c1d988fd0cae2422193c187024a0c9c44f88a487670ed40c3853b084a0ecc1dc83b70e2a1f744118572876b10941e5812513e604cc1da4425879604942a9855113e50f2e05f818f07950ed60c3853b017e0ecc1dc83b509b612044158713104a27f426684c4817f061c09280bf13320c9c4c484ff07660ee421288eb0a760444263882310521e5c3ca817306363682212c187024a02fc4cc8327131213fc32b861d134615ac4cf4187817e264c2138125064e0ee41da818f079627cc4de88d70aa204cc28184db105e20c440687a1084a061c9b2849f094603444ac89d5290227e21e5d4d90d960184092832707720f2c4f684d10266371c1c3916112a90f2e8cb8125064e11ac4d888fd1196150403f8e4d0cda27a44a884a301ae157c1e5884927e225fc4e4893f0142097c31b92fa88d7536436585510e260ee41da83b70266138c41588310f9e1e842a0863a884f049419389db135a227c28841258a1202fc092842708d6268c28f89928abf0e0409888ac8a3f02fc1938989116a01fc282842522c2203c4a587812781109e09280bf084e37344c74427824a02fc1938427131111ae05f8327024a26246e6898f084e049405f88b5024a02fc6e6898f0e2a0c9c4c483b9076e154c235842510121f7429b899288d702fc19389890a0a264a213c49f116904960c7880b064e109c2af85f30bee0ee41db853f024a1c4c1e588d70aa60e2c3ee851f0f161dec86f41258a7e0ee41db812511ae234c4668715256649742a985fd10b622a2092c53f07660ee41db80ad08d6206440a87951ada049430b855313f9157e213880b0f4e14fc2af87a508ae0ecc1dc83b711a61bdc95987150aa617f479e47a58a7e0ecc1dc83b7015a11ac40c88150f2a35b447b812504de154c3d289fc8f4f0c9c2fbc8ef114201fc41a884c884f202c19387a7084e14fc408849f136a39342ab85450bed2046405853f064e1e9c1d983b9117223342ab8e4d0a42231446b81110a0a48e441184c68bef127c4dc89bd2596154c1c583610bed109e21388ee8be70c9c2f988111c9a2332408c49f1c9a26d22f9c06108ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd942124215842a31145f983831af908fe5c48f7b177908b63039404825f024c155812f045a45840be422d817e0d84389889107160b4c3c58795220a1e5c886888f2792474c22a9123267a16cc2f8858b0d261b4c43a88430332066c195412f81260aac28f812f1ef64f643cc8711191104be09782aa82fb327ca518c8c825f024c097809329b20b2c966817d0196157c6449353175d04be09780ad191905f6049851f0722536496680db059601a4176851d0a1a08b461c817d16d108b604994a30abe2ddc11f829b045a0bac9fc451d8126147c06b808f0a3a50ac2af8c8918721304633455fa94602b462081311db5147e5f794a317c1147679a8e1700fe4ada288c10f02223052271c5390d5e53b225ac66129021a34192927e83434bec0d0916c81833734286854304f218c497d868f032e03042f483da85570aac25a8e4d1b9a2c6427182770cc25204346927f08620c92271c553071611342a1809315be3dec3cf88990e7a135e323923f24fe35a4005916d19e63eca268c0331e4912d604982ab161212d456f82770cc2024c9bb8b01011e246a25ace4d1632154c1c5853d1ef6035c97287990f3a1e7c56688850f92226413c873d0c8e1a2c2fe8727063e0d6c574864515e612d455c42ab962a134404984d7163215fc44182ab159a0d7c30487270a722c42155d3d915be15fc44181db0555135e049916115be4b343808af309822c02268cb1501262c2430384e309ae134458c44e39612024c566856501964b8a26bd3d915be0e3c139820722d2220c96b835b03b62ba2268d19722c2191c56f84cd81ae131630384a1109619ec18f831b223112fe0ff894e89631af436282a288e302b424f85050a39113e03f94f8884f0e0c09883ef822248b2131c0730321090e03f943e80e7063c039412f993e32342508c9f17e6323429e860701dd046689d934680e7090c09780730cbe3184a4080d1268e1e644428119040314347744119a902198493f83250cc21a1c2fe811880e7090c039812e8343002c94d4073817e2f44a928b9f03fe024c1af80d708ae19c44ca854702ce080403983fb043a1294630881d0aa615fc13192070342220c34c86530ca2210c30787270a723162039cbd12a4a2e7c0ff844d0a8e059c019853301262f4406b861918c2154c0d08647247e49fca8880732a550876226871923da26bc29986a12a2212e2100c09317a2035c6e68f610a1a4fcc1008c4c825f090c0978426840301fc74c412f817e024c32f8c610aa6315429e87130cc20fbc5cf87310c2602bc441888b0f2e44343e18815291a4d1c22a91d3025604bc06880d30b66125c22584710fba0874423869704020652213c09317a231549728b9f07df0dc462a80931dd231642868c4d07af22743b74243884e090c62e83d722c231842bf888302310f5e2fe8609278e2e7a08ccc590a724a9c3938c0106be4c245cf80c30dd24f1c04f916d02324a6c07083f10c81090e62c809318ba109c1eb850d22c2318462a86070942090c5cf85650e6202bc86e888311161e5c3be948d02a203ca121c24300fa2d5a121c09f18ba4584630838b18aa181c2a984a110c2191c1eb850d1b6e034406980d50932125c1f783f10896114c121842f1d22167c2274243817e0e2c30385530942218432686490a7a1c4c25f8c0106b64a9c43188831116174c88687dd102a11248e98697096211a41218195206912fe0b3825d0232050c61381311fd23f7425f8f6c87af315430384a1189a01fc6268c5518b20f14859900307ae010c74844c180fe128c2af446b8942157c03f84f51899109e62e809317a24f646308547084e155c251850d189903be06b80ef0eee1de43cb881323b64e5a213d2cd0286309c0988ff0877309d449e4331a2fa51345f942fb86220c345a042ef86f62fca16cd3b304a10b4e9aa9419175d0aae57492a716210a8613c881a85170c1c9b8424f977a2e243918b9e84930a348e541158626045211fcbef18820b4c5bb421b8c62466a10cc0d7070e0bba10acf7b27922f2a104c143292a310a0d6cbf127b232720d5c38b0e2a3dec06b81ff240e1b2ca284175877a554c19a416f84261302085d4f5233903e600684b881b71d1c36a82a081b30dfc88592a281670c9434340b18a8a025e6c283d0812705bc0494095a3da197436a8d85042608242f4868681272a841c580931496025454e92dd11361d8c04b8a9f0162063c53c83a1069e0fac52d40b194262a840498a4b012a2a7496e88950efe02c41dc8a5a8163085404bc8c7012e084404a8a9d1542024c525864f23e24b7444a877f110a22643cf934701b603640588a1311361d8c8be818f14f102c605f83610a8244a40ba92d701ee00c43a54095812e025492e8a9e812b02fc04b8aa10126292c2a9838b0e2a231c0588a79289a486c1aa87e50fce1e5c886948d268e1cec39e80db0b66092432882d90f9a03e434c809514265494546853d29fa1c942c5884310ea1b4a04ac0bf22464cf404a858b0f7902c6058809704f20d940498a4b1542154c1c5836101661e5c88693470e7a0924a5e82d914d502ce04b827906ca1e2c4418d8b2252042c891933d0142041c52d86a70bfa0c649ce823e812f02fc55080931496154c1c58715118e28f40ff809714f20d44a3787e50fce1e5c88687db05b21efca4693470e76) (ReplayFast.packedGroup 6 0x1c0463c417d835a01c45f8809302fa0e6405f819103be32842a987ff2a4a0d445dd41df82fa0e6405f819102ce06b42a1821c835b01c464e8bf1012602fc0d681df194105f60388c5f00e22fc405f8543012605f46508f7b0f3e22642268dcd09ae11520bec071072205f40388bf1012602fc0efc701259a31e42608c4281e703cc0c286cb0f3a1e5c3a187c90fca191c16c40f386fa0c1c09881850f3a1e6c3cb87c90fb21f9416f40bf80e202fc62f837d0126322c0fb9161194203cc5dd80af28de1fac3be844f040231e2079c0710126154c0c98c4307260df49d58b1702ce0dc41038b7900fa0c441d194ab0fca1fac068916929761df413a825b03a6327425080f30142557c24c9551249a077c73441f797e2035c0fb8ca1295607e61888b7883ef035c0b892cd188505c61be82ce817f01c464580bf1942024c0fb838f031e2c5c0568171193a09dc6cb8d991dfa032c1b282070aee099c0df820882e301c46458093017e32840fb818f162e14fc0568671094205c45dd80cb0aca182c78e4171823203441c7820704e611cc8b486470eee1e2c8f880f3029205c20fbcbf11ef61e643bf818f162e02b42f28c96817f01c40498391031e2c5c05f916117e102fe05680d7017e366c0bed3a7193902fe06b87770ef24f843bf831f1ad902ce0478e3e80e7154c1be80b90a7a0d543b2935d0742183430087e5221a4aa422a85b30d26092a038c07300e202fc0be916103f20df4a3787e7110a1f941cc825104d202cc12785fd03ed09a62bf8c9e816752043308201016649fa128c37d28de1f94aad8539049f15fc64c41f9977a51341d887e483ef14e4a7e417d812601cc05f807122c205f40fb837f06aa0e641d087e50f2e44340fc8661268e474ca4680d10d9604a424c9143040221da125c65510ba0e520fcc37f06aa024c1d087e7110a0e642b2828f25ae2ebc304936c83ef0d540fb935f016e30e20fbc0b7173505f6646935f177902fe0398071017e45840be926a83531c6c8c0417d86fa0d541d087e50fce1e5c8868885278e05f42fe864729fa143c29c873d193105f69e3923f0bfa0344a7e850f031502fe039807122c2024c05f827506fa024c1cc866104021a2c04785fd1cc61d9403f853d18cd02fe0fb837d06aa02fc0d483a1049615040be88bb06820ccc3f380b71822472c18a8c3883ef0df40b381a9840e0d541d087e50fce1fac3cb910d110a1ee412589c71912323422a80b7268e5234323864d0c9230e406880d301aa04ac1c9825d04e230445b481c5061a01f40fc81f70ce606a48d883d70849092e1aa83a10fce22143f2910d0a7a4b5c3b2935d13ce327c300860d08aa474c05b85b30d261b4c41b824e817f2c2458a89a9163101c6039807104d202fc128837d0a860d541d087e50fce15fc14f8bf304962b7a128c3310a8645f43f283b103fe024c8be87e50f8e11341bd847b1ad2191c06b825088f70dec1aa928b0bfa11ec3b243318a860e640c8824b82ce087205fc26900e201cc1be80bf17de2e24aad853917d102fe049917d096a02fc3f28331076102fe049839904fe02fc12544b5812645f43f287c70f2e11341be8bb903fe035c9cb82510a1e191c3b28d6909f50cc630483308497092c38092cd20ee050c25192b71f9d03e607c83da84d301c4039839904d111ee28787fe84d31c040c8826901860caa05fc2d122f9001e05f8006884b02fc3554195817e06521ebc0bf0eb10e5605f882085db02fc2b0424f817e20ca0c6c0bf0ea901c6039818d00e2024c1278be1175e07fc39180d708f60e54646424f849e4d7c5c4424f86fa0e64176935f17364f2c127426d893e0f148ee844e80e30e64038826c872b4e9c1ca8c3884db024c1368be10e460254646426d81260e6404a820104da2b7c5f48bd706e20f5a136d17d04da1c8c06b8c7b00fe4f320c6c18d00e50cc61aa80d727290a3e644935f177106361478093066232240c68bee8663024c28f94a322fa0aae3f3877f284e320a147c0930556092e1aa8bef070e035c3918c9f259a092c14742ab86aa0aac19887e7110a4b5c5f0872319190aae96682ab17c230e41bd82eda2fa04c43d142ab86aa098e29e8607241a1d9432383770e9104be13b82ed0969036e05092fa818302b4077407380e6098c09780db018209dc15582ed8cc2373493f84310d190aae06d80c104ee12d40974243a52e0502060c12f01b61c04060421b84f2086a060c44d018209a419582ed1ad1036e09782ab0486036a1d8c57f1779090e04991611b9a143414f855b0f0a15fc64f8c7b19324d4c0888927177a0bf42bb40db8556036c097421580fe4fa206dc0db01260d842a08dcd0a1a09a419580a11b161e2c3c887970efa08545f7824317ad0cae97d929b22d909a6004800b116d036e38094d9232e0e442a18dcd01b61be437e8cf30142362c3c8877d04d20bb6a2182ebaa9a22ca134d2cd0722024c1b283b105da023c4ad8e3f16ee090c5af421581ae3dec5bd807d074904be09782ab042a09dc049823f019619849bb868d0d16023c2f483e50c860c9487e423f84ee0e3c103829b0cc21a342f18268842b024c10a8be101ae393464693470f321dfc8db8c82842b024ca0c878b0f221e543cb87c3111e393410a8317053608fc95e86a7097e0b4c5eb847117d10b4e28694448537)) (q (ReplayFast.packedGroup 6 0x9cca3a42fb87260d5a123c2ff048d0be61be883885df0c243ef42df826a1fba16cc1cf078d0b5e087922c833b0dbc0ce872e800f03dc00341c3860e0be2025c37b28dd011e0e1804b008e014a167d1df001d05be103816e8577541451741d383a640d215bc04307b90ab637594d280d701ac8c242ab8bea16fc33f866e85533ce47a981e71e99074e82581e720e9063606a80d3031905be0e9816f11550876139820706ca087214ac06f22c905be14a81d502dd04fe8fc8013027d087636f821d04750a7e2e285ee851f09f4387413fa99a04fa13ec43f04fa111a0f7d03503de39a40f2905283df07bc86b427d80863e020fdc1fb1cde09f484b4097812e3f6a144c35b15d509fe139820706ca492436f42718ac63ee2136c1690f5501a6223844100d20f72134d1d700de0fdc27c426783a604f4929425b850e043ca7542518846105c739424fa8ae11da120c43f0086111a11ec68d0d16178c10941b586d606d2115c6c50bd21c3a10fd1f9019d087602391ce8407283454194a514a907de1b986c10769077e6888a11021e29620dec5a7253609020cac6e90a96030c22681948347068c44d41ad8c6e18940124195890635e42434171a0f250047c5412b800a4faa091d303060a21f485041198bce17ac01240f187ea1b8427c40ef896e13da062c70b0e1a165c2f740c1802a002409140bf831e015204bc1491f2d02260a58ff280ab01c42a2805524ba022431687f90e564d3c945823d288e065a044c0890321017e24f903c807700ec2c9805e8113024c038805524ba02241f5854509ea07341be81cf0bc6196c04b80ef0aa60dd42ab812525561bd495c8627037a0bec04790370fca1e5c9a38189233a0344094849910ee0bdc71f8b4a812f2edc5c880971749022602a80710126315492e8b9f015e4ae42fe854518b213d41368c4c80ab064405f805502ce01c42a28717089a14cc3ad83eb255613d495c8dcd0d4e1aec37f80bb0bfa12e48b6800d002a028404480c518de30241158ba4817f064402a807101260dd462e85450e2e0fac95586bb180231640b3844d09ea14cc6268fef0972128c8b6807f0226005408092451c4d015602a80710182024c644854509ea31dc05f8b1508e2325205fc3eb18364aac3538c95078a1414089830d09924f744934055812601c4060805501e245842a284f5023232341bf80be82330fac08c837f27562ba458080971621046658c8c1d0a7e4de2079c1d3228503c62a284f506fa0fac0788c111906025c63340f186ea04841f5837d0a8a13d4077855325561b0435d82c9257217f40c384a101e20d3c18694ff222620e43f287eb01a204a4886875f04a21cec33e83d10d9603cca5c92b681e7025c2ea8b7081e3305460483c5216503be60e8c9918f6025e1a7830d02260e6c3c4892680ab0304038809300aa32245f7837b012e4eac58a40a381ae0dec09880f2812f0dec1f5801b18364ec464f40558182015404b80a2817f0fac6088b09117614ec64140a396120d4c5f0837b05560e8204bc05517c2024c060807106ea087426a80d702e230e202ac09300e2030402a84a10a8a0fac10f809706fe028c9d583a106e62b7c3f5915d0c9e219a04bc0930182015404b8b19111a2fca04bc0c106fa01c41f5809300aa1514966809704fe032c05f8ce501de2b7c5e18b8912022f2a077c21f01ae192c5748acd03ee2bca051c27f0359015604980c100e201541bf854506ea1cbc353915d0bfa12841f581870aa64f644308bc317d21934324834f061a53fc089911310721f9c06a80d302561f4c15482ad05120654859405580e20304049854506ea1cbc353915d0bfa12841f5801b03be2fcc60e8c99069e14dc06b80ef014202bc0518053177a041c1e885a9061a0e6c3f287e70fd61e5c3e387d310261df49cb818504060aa415680f10a3201540958289032a11a2060c0c10126317462a84a100e2093c5cf80af0c16046457d853f261621243c880d1102a1d7c237844b0f5e19ea08ccc5518ba024c03880c1049e2e7c30580af09420dd40908c610716154c08c80d110c2191c95c92ab0b3a126a128d2ab25721b0435d81af07d20b2424b424f98ba31542508373024231842a283eb07a24574600866b18b217f429b824f15f602b447b81190f22034440a846f0896125a127c16706e631642a283d10cd60fac600915d29c60484630855307161c5c0898251056e309c1c981d5049e4524119805284a313f42ab424f840e0d2c80b81d516ae09c403e80d11b6d03060498c5d18aa1284038854517a2093c57d853f0c5203045cf85fd10b1093e62e824f27b23182127c54518ba31541ba84d508d6309a11ec44d234a0aea0e6c65d274e47b46c285fb065a1b5411e81cd2a11092e9b9823c8457044c18687c0843f0d4c1a78ae8843b32349ec8be082c3044c0b04215815e182c10f416380fa0c3c0b142098c6a188c01241f9864a548a0fbc1ff01ae0dec17f82d72969077e1bf82ee835b024c06580bf1df905f6111822b069504bea189418817f02fc05780ad159902fe5d780ab161101c6038812f18be02fc0be8ca10aa613cc3f281f9074505f68b0817c825f05f405f812f00e2024c05f817d193a4584650855309e61e2c0d680d1247e191c8f881311886063c18b8b170aee2eec1df8c96835b154c2798777042a) (ReplayFast.packedGroup 6 0x65a1a0c38701ae135c9b2425984b216cc0ad81591c3109667188fd702ae3da20b5c35701562c3a070d2b30a91007e00f8d96811734f4690401f84e609dc93184d504e60ccc1a080e1089e0964139827709aa0e3c13084f101160fbc0b483330a4e0d040b5801f0282524c8f186f30d36465c2e986f107d61bd427a856d0b9a18f46e68de322ea126c5b092b71a890fbe199834107de0024a49844f0de632da045c5cb0a620ccc0b38527068245fc3a2857d011617f41f78009089e32cc1f194b70912152403e8cbf19460c2423e43ef90760fba2bec169289615f42e5c33302ce0d0435c457d8afa33ec2e5860d015628846a680928c1b059c5578d4d1571172e5908d4d165115f60b38b2f14622af46708b4e89e3135412c81690a5a0e3c278917f2896142427b44f1a52613ac130932489ab09dc139826104b214c40b48341071e135493182f105e601bc0a084f10925135613b827324c613540b3809102d2512c2e544d58a4e13d21f7ccb3100632da174cf3b075e3ce202bc303050e1abc8a5402980ae07940144289845a1f8ca63418b850e043ca65400786c215f41748d3f110600c43cb81990312001c0c541218aa204cc1f740c5818a04840c840c594ba048457580c518421c6403094d9232e307c2e382890a8245843318bc501ae2d0c03e85ff074a304c0508543089a4bec67985fd01160cf211dc0d7070e4c149c791e6818b04845758c17022208ec3c58797077652349e48c1b02522fe428486e501e24cb418b80c4847744a4a0d8c1f182635cc5c980e386ba038a090c1210a121bea090cc1b0242063c6014121824230841c58da10f2e1f949a88b428243063c601823b06ea048426a8bc517f22974051c307014508ee52e818f18064b345fc83070262307c1aa837d0476306c9778bc501ae4e6a11dcc17031e300c9668bf9060e307c1aa837d04761b1c8808bc48c1715946f14603811e3a622bcc5530af118063a8804d065517fe29f80ad074917ee2ca92948be71c6c38e80248b2350d41848a628a3b0d541888daa87a315141e84485865a121227fc06d07f112362468f72896b13fc17243b38c8e03441d9417d8a3a05f42c884b5082a42d22c8c4212a790c761bf831c812b0e6404a437b86b61c4c143945d0b2108ee1bd8d0526c906a634e84b8833f29dc54c8061153505be3cb83ba813f0dc40b3809f0cc209d41038393035217cc0ea816f042608ea04ac09522c2067a2fbc13300a9067e32e91ed1b0a510436a819e88fb11f418545f384ea4522180cabb15ee071e1808387038d12ee5688aed034e2aea0e5d46704bd00b601681ca88d7128425d42518a76507a0bec4fd04a10016002817c88d314e423540278dc2009a0c6c79707164d1c0c687da884b542c23483d48617109457842a786160a9a2f8c0b5146917ae09482f8857b3bb415e8f48840b0d5c549418d831a081219fc33f151511f6056847c8bcf524402941cb80ae07949b781ca84cf0a341b182668bb71774a3c45cb811e025a24dd533093617fc2e585da84db09b408f45618812433204bc0970ac1174e2b385630de116ce47d8e388b63002496c45938e3249a22c5c7e526a115ce18a94be8ad705640a9922c81f703ec3a64097812e05540a78f708ac338f4737814b1c5d157e50a855ba36e2a5a2a6cad3235a2b0a0e3c287038e4d6409c947a8a531ecca1d451f9cd239b42098e648a3b1474128c51f04a212d228fc411083a107c73b440b9d1e42642058e808a3b41ac746451b80ee0502288c1491f4d142e2ce92f489f703f48e144778b8e00921e0c54f08ed0b7e1ae83c082c30b7c09a850102c113e69e494a1120913ce09991f089af1f2c8f3448b8a02122a265c7e50a36549a262c30d226e53fa023c3750a9a4b1c023439789f24b7c007915c84970e5c97587470cca092a0cdc3610d5e52948a3945e833306640cd87da89830c9424b445b84ea198411e436988b64d62064c50701910ac636c828d0d7a1a94950949328ad0a5e801918b0d1d06762a2819c84ff19646af413b8da221fa00bc041256616741b485450e2e0e3c13982070aee365c4908017031e0ac4164813b052e0034a67827e896f141c9d644b5a156436c20c8e8e893754cc2ff884e8907191c262436fa7720dba23eca6701562e62124c315049111ee1b0861303fe0f0223bc1350da244ca239c13306121afa1b7c36f0d86367418a828d270505863c1816088d71abca7b445b8f3e226439f4417a6a22cb21a4c3131db90cfe508930b14750b562888ae902262c42111c223067d0a9e1a781a729320ca41534267877a0cd42ee807523c251e2105c45b098d04ee23984d3043a0754104412b84ba0d24887411b8dca0e4c0b3836d062a0bec1469411082e099c915802502760b54a33811b003e0b0c105812a85170df4145416186060582234c59f0b465582227d24d290d109650480af158505be002816e882f0c5441643e982620e0c16b43c786260bfa1e0d30b016a514a1cdc50b07350ed67268be68763023c1e0439b8dca0c5c157439587da0e52144c361051102162c4840f01090e568868797260e52348e9852913550e162f28b8686af21bc50c80b5148508b629e822c859f0c3423e42bda41e0b3a12dc35904b504ae15e812a86a30e3426540198a02006216fc38505bd0cc621792ae85ff))) (q (q (ReplayFast.packedGroup 6 0x14246184127824e068e0d18c36824f07341cf8a6501ae006c093847287671b04921439fa2c22f220d1c37f073e0c345fb83eb186a0d540d192b70e6d068e1868bf707d630d41aa837f0346474c36583b302521cda0d1c30d17ee0fac0d18c3487671424261439f8aa60dfc29b8bf707d630d41aa853111ea0e7c0e5884118621f9436585090f2e0ecc9a3453786fe0d3c47a94ff18621f9c1b68885186a4a9c61745318aa617aa296c033040914760b6845d22523032289c087011e01b421f40f581ea07ac3b440fb851a0e3407d434986c60d22190d4a5228e138a18ec3990ce20c72105c53f104a1dfca1281110a0212bc190820b0f9d13562a9819288171fe406085e6860b02ac0ff879284b7455412d41238246102c18284d51d0511662f9845889f3150413342058a8649a20b5c21102d608120b8c21102e24ccc0558afc84fb09f42e844f79df63b240a68ed4873b0314087839c82e302b49994159a0f23f3c0b8815124ae398a044c4f70112054c0ac8f70811302247d544f7a12e3e5c0a68fda817b0dc405e44f1875e3882056c0ad015e0202275d3a3060e49f2239cc33185a2bbc3258a64800f0d84239800689af4eec6d040078aa61c5400344d58816101c74d44cba06a4184a548e4e8817048c182841d080a3a12182c421083e158216cc6070b6d0b2e1aa82d88247102c84c8423081a431a011c2cb02460c1401144a989d610ac9a244738aa64512222ce231c4e104c71543f3a10a424c2308f02879f3dcca9543b7876e0c441848c24876f2d4c1838b4885b3221c2c042cb82460b2c20a83fd1d090b2e73b84092149016e02d92d28233061c64882cb18760b64647811918ae154c0c78b0b084e3212165c11918ae0b6464782cb030e324408a83b685b30fac165c2cb0266322416c836d191d0b66165811918ae04a40998c89026230ec38f82218a120c5c372870d25be13dc110870b0b2e14b4a7242cb818a061c648811918ae063c585948d06b21e643bf94251909061e08c8c57031e2c2ca6c86cb00c2323c0c380c5294e1e2c3eb8947259a30ea0c3c18722c22f8a0c3c11918ae53641c88245063209bc96682cb191230ec5b593df08e5046608c8c892aaa1e5c3f2935116d504f62a8828a8233321408c8c8f06aa49b4585810b027a324419d8723016e0f3a09ec10b259a4bbc61d80a317c50466642926d16160dd40c383eb25d20314089813d1762188c08c80b1192104f61f580c5061a044c9368b0b06fa151c08590370fd213d43c3892718d104661f580c524da2c2c95586a709f230ec2a9830d06fa1aec28483750a8e042c16c811918d201fc9cc80f0823304641f9924f088a04f4a3842cf81560b3a1e7c0c517c6046c61d43b7831e2c2a1cec0c502262c4a0e5c37f0739042e0e583cf0126042c3968a7a82170f3c049855103960edc55294d90d96042c9668a6c876f0f3c04983b71546072c1c5818f0ed628521e7c4cb14f6135c2548a6d02620e0c2658a7b076e2a8c0e58541021e0f3c91686cb0aa6536455244a9899629ec1db8aa3039614243728317031e1c2c2548a1489970edc55181cb11462a5a1dbc3b708a30db404943b7876e29ec39681ca876f072c1b6809300821a9c54b8501031e0b9450a436d8a12185a0e5c0c503960c541db81290266024c28486e5249e494c416876c839729b40e58a2d0322072c53d83eb15460db43cb87e50a390ede0e5845114f5072e26581cb154a0e2c2a983b709aa135e0c78a1489ab0fac551922d02222a5a1dbc131026629b41db8092899704a40e58aa5291a1e643bf83eb1546063c2af4451a59a2a94a4687970fca0faca268aa28397063c50a806115460d8c8b08a4d070e1144536919f051a0c4c0498551026648b408381ca88a3063c50a8061154611443cc877f0ab50db69ac809306da151c28484f51b9a2a1444e8a972ace2a3a228d35904de024a20bd07d2a2e41ea0f4ce83211607a482d40078c0e001a1cdc39b07d62eec1dd87970fca105a1cdc39900aa51340b787e48433140410c42678716557209cc5fd00ad020609c8ad30102280c1338ac71596141403f85092ad9099e284838b0af102060408a0282c7154c1c5845103110206566813302722b4c2a9838b24d62b140408acf03121e643cd879f110a1e1c44c839b15a215348e983170d962aa40b182671581058e0b194c709fa3734564439b87d62b2c560850109e104e69358ac504de04e456642478262144c265824684330c3408987b682734b345618551233a1e6c3ae813929b21b2c8998aca810306445658081159a086426a8abe843314c426b4081810209bc2848abf15a637342a98a031592155c2908aa90432127c56385ed07360fb406f93d1088d14c65018f7b0f361d743c3838b099e04cc28086c707821b2c56184e9158213c60b18aa889d30e3418b8363051a05d42ed84e889af393456944d59596020456684d5159214dc32f8ad3071609dc2c18ac10226058456195010f522b4226ac65f15a60e2c0408acd1596542c56885390b061eb45604081809e09dc56584d515a2160c2848ac10122280c2ab81130d5e148c33093fd0d162aa40478ac70a16020471644d5959609dc56485451406155c2838297158e01fc1e2849f1ce647cc94c449b831e510a244c18f15b511f62a192c4889f158c70743ef8a86) (ReplayFast.packedGroup 6 0x11e30b850d008e02ec2128190808f017c338836d0286185c286808f24ba0fac0ac871702c201540eb819102ce0dd49558047039e1bfc2d4827f0d1a09ec02980ff04ae02cc0e5813b03fa01fc81a8e4f0a3e3a3c71b858901e9014e13d804706ea059c047871700a62154aa1900704ae02cc0e581fd027701745a88b6502762cea0fec49f00fe0edc28f41cb9452287c10c8a2282c3017c30b850d06da49741f5806125660104a8592cf0dfe063c0a1808f019602440fe802310ee02cc0e58b6f167a2d9c5b48161169107f604880cb02864adc22e81371d89075ea8586b6839702340b881c5826604c45a541718e723db202fc5450aae05c4316862f00be0564313861b03ae0dbc0e785e3038a014caa1840b2556063c28487030282072a0e2c36f02e218bc02f86270c36073c2f1840b031e075c0ac81c50e1a14248f081cb8d1a0bdc0ea827a838b017c0ced2ab0a8a040e381855680bf0dbc04881710c4e186c0e2862d0c5e075c1b7819d2632032c386850d0a12400c047805f2a020ea40818023026e117476841038eda0bdc1798077020605020cec19d04ee06420e2c1710c3618bc316935b033b54040c8405f80aa400c38486a70e1a13f404885fd259e023c02f81df1c5e067400c8a5505ca2a0a0cec0830339017e04780cb0122017c0e2808d1d96388403f8136838b032c03e80b30f6a37ec43b8775026d017e02f8311061e2fec5728bfd08e22ffa02fc05f167a2ab459f84711675017e1868b5115622c8c5a9805f16a905c60ac81710d0d06765008a29096a287a0b8c54524861bfc2ab415982b24aac020819082b31aec36082a2826f05c498940f387d60e6406280e598e208641b68054817303941be80b901e6320409b916117b503ce1be80b907324f6426a93ab17b6017400c8127181a1cb402a850901e5049e0b3811b062a097418e812681e7059c26a805d27b22f6c01985530ce20e641a7830d05f2072c420911302521b2c32380d1228603cc5b1808f02b201f414182551cde0dc481240e586fa4eac00c801b06fa4eac00c92b90bfa4aac353819d07d612841cc8c0f18ea0d3c18694ff0e5a044c26287e50fce1fa402a83290f2e1efc40987870a1208540728bab025203c41e8419d86fa4eac00c8671004e0c3418883eb1675009e26a805d0aa60df41cc83a30fca1e5c8868da1291a115402a81290c8e4aac28492b90d76493c013820907ee0a0c0ac40e58312061428c850f08de0284072941500a504f628480bf259a0d5409e805c82cb059428480bf259a0174183816901474b3402e8379150e31cc05186c722022f6a0b4c35511e90596966805d06f2006c0b28dcd22c22f6c5ec80b917a505960978dcd026f4b3402e837901462a1c05c8a80825f4b3402e80a3021500660978b07259a017400c8b0500c22be41f58ae7048e04dc56c92ef160104be00c8b0507d62b9c22e8a0d025e1e6c3c3816909fa059455941698032185c582412f80322c141dd836d160100660978af9033a2c0400c805d27de2c1ca6c86cb07061b1c57f4019833a2c042a88033025e2be41c692cd062e2c1c1c583bb0f3a1e7c3e488990e761b2c506823b297a05a4146801882d30bcc17a81c500ea05040b4834b04ae07f456c80d7049908ee0978af9033a2c041b1801995ce006457f419d8a1206720e6c5a72091068e12993a6833b1c7c0d18b03039a0204304819d019615940b88f1c833b068c58181cd0102182438f92db033a2c1c2bf88830e4e14e457f41cd833a2c1c0d18b031b9a28349ec8ad9025e2be41c78273040e45a44418afd298e076c57341a3825e2be46e68afd033a2c1c0d180810e621f4444141a3941a09e411f8ad901ae480c90386470d9636a413493f329a106766e6812f15f20e448cb8647274e2c0c5068afd22c2133456c412f83462b640ce8b0701b628348cf812e8347067458392ef01b50676506872311da513403987e50afe2bf2097c0a300b9049e966839b1755036e1cc805506fa0d549c4405d824e308c53280db186a018461b812f15de068c5cb819d1866542c61680cb26161e2c3cb8f7b268e2f2406882770cc225ac346805d04d506760978aef03462e5c1ae8a65024e308c06d8c3500c230dc0e6819d28c22f220cecdcd09fa4acc3108061186e154c1c580410a8a1c5c0ce923f24fe034400f83df1e4a12349a384ad18624adc1e4419d9b9a13f457786a70c8e19ac0ce8c2f08ba14ec9569424839b049c6118a6503462e5c0978aef01b630d433892b300821674616863f0a7e128431485f508a617e44248bc901a20e3ca1441a3824e308c06d8c3500c230dc2a9812f15de299492e8d73186630b400b846b179104be093818f1845036e0938c2301b6063c57740db824e308c532854103462f2406d8b9726aa1e2c3cb8f7b04761d9c61b40db83462f2453281cd1ef604bc9ec8799185a30cc3bf863101b6362a0e6c1271846068c5e48c3729b22d34a6c86cb070e0e7a0d1c127184629940d18b9704e64f545a341a3834630cc9a98a648347049c611865f0b0630dc5fb94a70f161e5c0d18b97039a30b49a380d12901073688b8c2e8347049c11f8c22824f049c61a835514ca068c0e68c2d08e6098c61944738346197c89292f123da30c4365839f8d8e30ba0e6c37d024e30d41aa83a106fa1f943cb8dcd1b42)) (q (ReplayFast.packedGroup 6 0x63c008801b189e3124023801b004e2e742a38c510a7a184c00d8c510cbe314c1c585530cc229cc38a85570dba312c27e8b5100e201f409983bb0d8e46f425781630f321b2c3688bfb0f9e0bf402e844b105a0becaa78492804f006c32f8c5324ba027c02e93c90f361d7436e8c4b078201c2008c01b031e312400885fd0c0e4ae462840118022006c0c7802718a62d441b681fc804f006c01340118036063c5398c4918a200445e793d901ae314c12984830e91004600d818f002245846294011831e006c6288a731892059c0198011015e2e741b88207009601741c9825d17f62d4404794c7061e01f44418e6f037e52ea025c18f0a8e4fbc6c480548023063c00d8a7318921284628854700e6017402593c927de04c40bc879900aa47c476d86671026191c8fc9163002208b422592f280e7006c5398c4900e605e41d88b5080e7006c5398c5102ce01cc03883bb0f322214a63873117f609745ce4073803631440b3811b18962fec14481130d5e112c7d78fb1234a53c2025c53d003601749e493ef0f32015440988850a1211b43908c4b097a1572013c2530dd9006e013804b24d6006c039867102c9006e1cc801b032101ce053839900e64b3402e9125014600641a98095060e02dc2848055039e2a0c9d48c64816f01cc05b92f1110102de04a80a300320d4c0538073259a449402e8a8509d6061a04ac0a300320d4c03992cd00ba0e6404a8dcd0a1231c40e78054814702dc0398547073204bc978801b0aae015409e80a2816f01cc2a380a717b2011c2ab813d17b5029e8b08073804e012e06d83990db9009e01380b90e46029c0258939289a01cc3f2857f1741012e1cc837f28de1f943cb83bb0dba0152013c0b9014e28dc0ac8a810afe18543f280190096291c053802722721cd40618a55016e017408d80f2818702e419d8a828173009c5b183990dba075a053c027014e030c63e80b90aa6035489687ff17b609d40698c0d073204ac02e93ef00aa504422d40d58732034c39a86dd01e5030e06a801901ca030c07b9309065503de06a801901ca0d5406980b9014e302c1dc85530ffe2f02072c35501a602e4072895f180a154c3ff807281cb0d5411d944d0fca035400c8167006602e4897835506fe1c542a987ff033201cc5e940d581aa01740e1854101721f9c3bf82d103a9035606a835501a6009c1bf83a10fce1dfc28e40d586d60d541bf8249273d034e9368019069e02e401380a701a631f42a987ff05162f6c04f805c81a749b400c88a3069e02e405385530ffe0a2c5ea805d013e31c205cc027150e02e44518a8281730e6436e8a5506d6009c543839900aa0dfc39a8da1033a03cc00c4027804e02e400c871f014e0dfc0238d7307d607e410a8c0a8173029c1cc87f901ca0862058c47d25160bac91f40a7814e09342bf858a814f0dfc38a8251017200641a993ab074226940fb87e50fce154c9ec8797221a0584442873d0e76444c0c49107016254dc0b9864d0c9203540698c6b014e03dc0c6933d07ae1a6430282ec8173094405c93d909aa2f4c02e8c65004e049c635833b180902e605c825195020b2c0138a86849b289412680b916b5093633883990afe1f944858265289a0064592894516c5092e3f28580847702dc02e41f78efe1f9c013944d18d507561bf835302da075405883a083ab4e8c63591b718c9058600c853b18c902c63f3877f00324e8ca9b8137004e02c4636402784760e6410c830d008e009a062c01907d6117404880c51896301c632804100c20d6429f86a718ea05cc12d838b0f160174aae87972a02058413980f4818b00640ea80c5032252943c788270f161e5c29d80472566010403085fd0d4e53dc228816118fe2f742328c6c82c311447bd836d17ad03161f580470e3e03145fd8c0517820184607855308d605820eac3eb0e3e07545fd8017026e032c0b08b3b011e15a20eac0190a761514a52878b0f1e1e5c41380f5250207dc1b983d129c6005c12586a718a6096ca7b9347291a017462680d102521b8c0ea8509072e450a123cc05294a319211dc01906fe0e6410c8857061a0a74632421987d6011c38f80c517f608ec5c785cf0fca15fc10c423b8e3e35cc10cc1610172301210ac2cf021507f61f581d70716154c0fe807d042a31345fd8133061e1d040b1421580fa023c1f58209042a02fc6048091061e13c470f42159b4204cc3cd878728b6057c1878501180d08260c7845c83fb075c1c5809314e6368402087990d4e2a0c412818f04a200620ebc3110732075c02a40f38732036c1c580551b421e5c3f2944d03ae0c1c02e831102c203cc9ec8b3b024e0fac5ed40f396c6011c07941f9974e011c5d441d78716135a0b0ca8707d6295206dcc7b03ae006463a8161190207e406d8c5283f3075c0c7801882c30fac607821902c1075e63d81d719020fac607810f06b231d4280942505ca1e443c786a70f861f5402092812486314c5d585fd054e2d920ebcc7b06c204cc5b28a8900fa31d42808111287a50920e7c135060e122a0cec7990f2e09243f283cb00b905860c78c5282b30df429e87f08277155c0fc8da882072b841808aec80bf0f5480183b2808f1514023805f0206010202fc05f032103fe22280ff1f3610847ce40ff883610547d240f5819604dc768405f833a011a029c5911445) (ReplayFast.packedGroup 6 0x2f9c6498b0f00fa526a04ac09517ea2b8c5f68b8d0c26394c06286a705a5025604a8081157a2c6c06b84bf00fa1f143b080ec812b07945bf8095177d07966c587910efa1f0c25f9439165d075e5498a431432294423d8aa683ab04fc03841cdaa1609dc0e68fcb26162f7a0e6c27904ee0e1209fc3bb0f321dfc13c8277027e07345c581d5225107363cc877f1f96073209fc27704f2063c1dd87990efe1e6c3ae882502660e2c5708add0a0250b41e084690d962b5c274813e83ab0eec0888b87039b1e643bf935517d506de59b8aab26aa2c7209fcad5178e4d545c0413b84f209dc24d400f863209e440d8337036e0d940c781b5027615540e6813f03aa075c34681e50d7a003c047802283cb0c641b281cd0a12063c1628709011e48642e381dd87f2008a0ebc6ff0df2178c16294930426515c35241d5866e121434781470dfe0b1209fc631032d04ee14d831904f2206c19b81b706720d940c781b5011e04ec2428dcd027d04ee047863103aa04ec15f813f047104ee387870b0cfe0b8c09d41d5858a029c35e81d5028504fe09f8147014d07561719413042506d69bb850d05a6466c2fa81b5055d073e077805d10d9070e2e4954e837b0d841af8080836b1a6c23b41ad87f6129a0d4c3fb0955068e1fd83cc833b0fec1f3419987f615620cac3fb094900462148010831b1064008418b8baa00420c4c41b0021061e24f8010830b128c008417f882a00420bec413002105d620f801082df140c008416b881e00420b2c40d0021058e204801082c3101c0084159880a00420a9c403002105362008010827b0ffc008413787fa0042097c3e1002104ae2118010824f10840084123883a004208ec3150561034e1ab80d28003101c00040fb862603ea070c5fd01c1046e1c1837a8077101c01d408583e6021207fc67f0bf500ee0f3803a81fb17cc19e40f58a121bec07a40f78822004207ac26f032103cea97912a81df141400840e58dae03ba06fc59b0fd900fe01f818f01be1b942ee80ce81bf063c10f403f807e0c6406dc18f012100fe38080db0a1a1c2c6ae803f096d036e2ee80da81bb384470581e31c19036e07e8143031e05d408e40698a1237341f684f50a42036c06f91ef0dca47e403440c58022023c24f8505107d01fe03f8010814f0314053825881b747bc06f86e527a103560bf80ca81a705ac5da40639eaa018ca198ebc818b09643b8814d02a23882061c17d0892004205fc53f04b502e6792848d035102de24e8010815f0af41648eec814f052c0a9814f1c51028e88f801c813f004407f886912c5000625286a9103a000465d409581ae0d7403e85fe81070df43f940738a1a17b413e406381d2039c6fd405d81060042025c44702460042013c3f31dfe117c78040238886008c008401b878a004200cc4e10a2e137a008c0190022064200cc019004e006c00882028033012c013801b00220064104941b01c6091c6b98ba3294a2e3a025c0270036004400c851d0036004400c94a7294a31ca013c3eb0036004400c80271b16028418c804b236e2a0ca0c935518ca2e8c17f8bd527b231c415082790c621212025c3190022006400d80271b160284894810706c646dc63a8a8329b20e448cc86db28324d5440d8c651746088c0d681b5037a0372013c01b002200645438c73284a04441df85e50636506c5d480a118d6012c64094d9232e1b2c2e386c718f21b9c013404b8036004400c9425063e0efc5d485e501420444a0d8c6b009601749e4879b0eba0f040278c7880970f1c5ed85430c8a09e463e92d5190233cc12f4027835a4bea00dc02700c2006c3c587970096303c1dd836d1811012e1f580278f161e5c01384cf0095009e00d8791102a1e2c3cb801100e21424137802700ba4f241c1919d026232045448c0f030a146406b8bdd1b9a160c0ed8c6d18fe0d5c11640278a120c5c372870d0e16165c0138645066a0ef42e281dd04ee17ba013c26f00361e2c3cb8073181d006e3c587970036009c038804ba6b20eec02e92cd01b5009e00d878b0f2e018406d83bb03fa2d7a00dc01b00ba09bc3c787d5002200641ac818b0606043c14387870f161f5c3cb813107064f2416e815d03ca2d9200dc0270a12373428483170dca1c343858597071a0a6414f85090dca1c343858597055a004400d80c50d91009e0318027259a036c025871f00e205bc3c54063853200440488209004e0a6c18b804f0a1204dc0658ecf1d96023c0ad8df08097009c14c878b0f2e012c0318c79233e3204039d48d02520882031c02700961e2c3cb92cd07763202025c29900220244104925d2a1603d2013c78b0fae1e5c02e8027008e012c9e48c80804f004400c805d050e0c0c93a8026809753643658946804f39343c58797279231d2008c18f003629cc008854b02ce37340138c5322c2094c2c98195179e1d243a38b9d0c8e139c1a080be804f00440b3852d003600446e6844d0a96059c29580270c8e13cc626857125f9009e29584ad0aa613f4226854b02ce49fc24b83df1ee6034405f934702660f22008c18f003629cc0138bcf0022313c62485470096314c38a914f008e155c2848c51189613f405f853d095e153c7bd81330d8e1e643cd86cb0da220943e7875d00ba11a422584db17f60f7c18a8493092a018ca88931d05ed012e00d81a2804f)))) (q (q (q (ReplayFast.packedGroup 6 0x49c74e8e791d0e14243a7406b8c26018e02e8ea48077032c5278a33140a292430980b51e363c540be81271e1605147024027811e017474986811d21000e0358063000603440c780270a8609e413b85570c820ebc219803a80d7018c00180d701a2009ca8582771c9a078c0ea8b3880c7000c06b818f004e542c13c827700c606dc726878b0afe2ce2031c3af011e000c068818f004e09e413b803b889a00ec91f80ab2a9a1a0c06240038006009c2a185570a0e01fc00180270a86155c283808f031e11340568ca900d5016e2a98426807748fc34092fa8007009ca858071031e04cc988879d0efa016c0a183ad075e0ea400180a1027603b467f8f2b02aa3c7c022822504d9000e13b80272a1601c4099805b028609e46e680631e623ad40758e090c3e023c0019369086610e421e8f271e5e3cb401d8f3280c7063c056405b804e542c03893110f3a1df43cc877f031e018c13c827700b6034c050954d01da03ec03e80e281a7016c013950b00e24c443cd87870f321dfc099818f00c609e41d78dcd015a13f47988eb51e5603ac0af8e09020e187c0478003069210f407181f11e65016e013950b00e24c443cc877f031e018c13c82770bba034c1d683af107a3ef466e81030a5e083c1a8805b2a3a038c03e80dc8207009c1d7818f00c6150ca8582790156121c8af868509f638541a480e3955a2c7c9aa8b4481a71774aa68242818b21e471f40ad804e150c2ab827904ee04ec04a847d22d61a04215927e81570f8c95f823722bd0256a2181a080d7329c97e4063831e09dc013950b00c601ac0278071012a04fc5e692cd17e9025613b8279004e542c031804f00e20a64a8e81332a42035c3cc879b0efe1e1c0558081157612ec04a830f107a0ba2055c10f01c62cb403e830f02b901ae013804f00c6542c13c8277059a01c40358299031e040a035c303026a043c2a8838300d6516c03e8b3680d70e040878359050e071c4298b2d0a2a0c12031c063015607fc013804f00d6050ca85807104f20a64a8e80d706ce046c0998095031e2aba055c027009e01ac0a18063004e542c038855104f20a64a8e82770266025459883e9031e2aaa04ac1a7061e0ebc7da406b80c64b340c7806b012a1504982878f104e009ca85804f00e209dc09f846917d90256013950b009e01c413b813f15c501ae18b838d00c60d6c38980272a16013c038827703fe0e1c06b8da106821e643ce94510c8e53cc3e482290d0e0c8c2f6883d011e01fc70b4063804e542c027807104f209dc03192cd031e0204035854110a501ae27c8b8c80c7009ca85804f00e209e413b806b17061544031406b804e542c027807104f201aa031c3e900c501ae2a8838702660b5c031c18f0101009e13c80ab031e02b40658095004e034c726808f119e0312013c09500d609e4055818f015a032c13b814102b63c5c0c380e9004e0f8c75b800b2a220732013c3af004e018c0059511023e06aa0adc141012a01ac13c80ab031e02b406582770d0a056c81a8f1307c64b64783800b00c606220adc0ad0196061c031800b2a224b640e6414180d609e4055818f015a032c6fa8dff07c6061c6fe845f075e38146fd868525b23334061800d001237c42838141029637ca04ac2790156063c05680cb00fa02541f1815b04ee0ebc6fd8dfd1bfe117c70286851c06008c0f5876d1bed056e13c80952046169404783af05a5025603e806b04f202ac0c780ad019637d406980951f7d034e13b93f4812b01ac13c80ab031e02b4065807d1bea09e4065808f0006141c90b8fb71dcd01ae726809504f202ac0c780ad019601ac0c3807f1bfd01ae03581a504f202ac0c780ad019609dc0698063075e37ec0f1815b1be202340a58349028637ca0adc0912432056a0f1c50707da3df20add1e11be603ec0e24063875e018c0a7815502b607940748eb51d66078c75f41e59d9a3b647af81e3a432141c8f040d380d6069413c80ab031e02b406582770016544406981cd875a0ebc08f81ab1d9602340a482c106920a5476b41ab829e05540ad8ec51d9e141c41e40d384ee5444005806b034a09e4055818f015a032c1d683af023e37ec6f8808d02960b041a482951be5025613b93f500d6023c04a80d7018b09dc59c81e308660fb430b81d4812b09e40c780ab015a09e40658ec280d709e4055818f015a032c03e80c51c9a02ac13b8279031e032c056807d00d606ac0e686812566034c9fa81e308660fb41d781d50129078e2868f7c839b09dc0e680d3875e034a0e6d3f5093210cc6d441ab80fa09e4055818f015a032c13b8683018a381c9fa8f7681a737ec0f88e02818b023c0c38dfe80d709dc055818f04f2032c056807d075e01ac6fd81f103c6380c6fb86830a5101ae05693f501ae3af40f881e31d8201ac75c40ab818a09dc2448277076a09e40b680cb04ee2e140558b3500fa034c3c5879707762f841ca8bdf011e03bc2848e0081a709e413b8b85015607346c58be4818b063c72680d3018a2c3a069c18f1c9a09e406280d316de2ed403e835d01ae03b41d287770a1e1ff2062c047031e09e41d783a9018a020455a8b0d01ae3dec1af807d0f3a1df43e480ed064e06ac18540c5818a2ecc5b680ab01ae51647bd40c5837a150406280ab1ef61e643bf8bad02e50316a188d8a812b034c0eb809516de) (ReplayFast.packedGroup 6 0x20c0ef801900a229a45298a6f01de006c35784c910521e54a5340518032000c0b681df01220e3418b829b297a0cbc028805b0d1e032c8c580830bae018c0778a2880b7142414b805b0d1d0146001816d03be020c29f94bd069a05cc3c78787065e0a6c0658317071a006404880470022400c285805109fa1424049805b0e12318c011807b29dd016e37c808f05ea0bcc03a809e80a3000ca5e829b062e1c3c385808f24be1b9463180a70126027c097916702de014403780dc8033000c02380110a1a17b48cd85fd00320c5c14d850b0e1d00665348a53064229ba008c0110032016c023816d15362a641c181312792154c916879903be1dfc007833e80b7042c00c8011010614fc54d8383000e2a649e483eb0f32535452c403f94c2066c5534019802205b4041801907d6044401f800f03b6042c02d8381012a2a9c518836102420c240e78069012502561c0800705de28ba01fc2cd02a60c240988319010600fc8ba801b012900fe1f5831900ca03842b28fd9007e3e4a04acf8d043e3f42032c0030632143411581b480b7294402d8a4e8033004404a8065003202fc041409582da024468880830a8a13d402f809480cb297c02d8a6080331abc15d8aa68023006407a809307060044041853f2aba296200cc0f501260e0c090801101ea024c030919114bd004607a809329b21b2c39a8399010600440cf83830d8d00461c8881b0006042c18c836301ea024ca6c86cb06c21c4c09a8299070615449ac8121245a1e643ce879b020e0434084877f110a16ac40687d90eba362ca2f80a50d4e0b14142927305c215ac0aa84dd003212cc03285bd07ae201c439819d07b2499c05b80108107020c54980c90aa203d404940c9819229d40418a9300c22a440c78a0f259a044c53340838106295c1f58a9101b2299c0648a750aa6063c5078113884e2a2a06cc08314ae032453a818f022a283a064c37d073203243cb8da10dba024a064c08314ae0fac1258a908107056c548808315160184549818f141e00d4228408382b62a44023810b14ea0d3c08980c91526154c06c82f91b5629243f2910d0105032653a92cd01ea299c064809282b7056c53a88a31515056e0c78a0f298a2a2a089ca75061a0fac52b40c98aa2064a041c13114ce1cb4049837d061a1bbc54980c9151603bc0898a2700ba020a0a9ca211436280451386b5146105062f88a08816b2a4450b80b5148104fe9188564806b140429d8111095e153c099838b0776557436386690f321e6c366877f104a1e1c3ae85e5098e057c26d820b0b1e00d40a981a30eae1aca09ec463023102ae43b80aa80a750d4029413b830a061c08c40a9815242ca01dc5bb0075031628880c4825f04bc8548e7302ca4282097c12f031a054c862412f9d0204f4746411f8232061c085411b8922008a087d32f1a4d040e8598e990312439207dce2b02c23892076c0fb01da05fc0be8e6c81f742047348189212103b673281272105038e7f5817f1fbd037e02e818b1d1d037606e812f02c6384c7288e9f03a2380206ecf0f1eba416c0f48691219d035e06b813702c639fa06bce8b02fe429a069c17d03123a52068c111078252240bb40c5a1ba4324aac8fec818743bc09390de816702cc85c90df02fe3a8a059c0b3216605d473f40b381ee063474c40ad8dca06c2055c74d24e20cd2054ce9902a6432a016c2a5005902862cf82b6813b38c43828e38812b006c7cf4087903e06b2040c6790d5101f68d3806b8bbe065201dc01d05b621ea013cda30359000e013850d00d61a0c13b85570006217c9fa804a800709dc13c800300d61a04959803b031e39340eb85570a6a0ebc341802701960fb4049807d001a1774040833126ae0b4c35384b103be04cc1c5866902e22a2a040c0c3009a029a03ec02707e20ebc03586830076021c0618f8105a501ae013806b0bda1a1a035c03b004e09dc035859f07ba002404e800b085636a2035c68504ee01ac6d480c30016144a035c50d004d00ee013818f04f209dc6e6844d00761a0493f8d69085645b201dc54308fa065c2158640804f063c13c8277004e150c01d8681009e02c201dc095247d009e001818f04f2032c01386850076023c02e806b00c6283c51c80a91516044471780df1c91018e02e808f00c601f473984631cf101f623084671d21018e02e808f00c637fc22f8dfc80d7462c0134063811e0174702403ba566032c50d8a01144e28bc05a902c804f09e4001818f0196009c50d8a01144e02d401d92b3205a28ba01dc003144e063c5008279143609dc50e81ff0bfa0b7a013c27904ee009c343808f008e4c9c98b83af00c61db401d80b325b2168400582b280c702740118009202500ee3b683f90b6202ca013c08f0d024acc0138003152209e4520818f142e02d40658a990036044402e807c804f09dc13c8003031e1a04959803b019639340318a931472283c1c4808f00d6009c545811100ba02041e183e30c0201f410b8e1a8103030c2848121012501ae13c8003031e018c0478a0f0cb6032c54580ef0222017474d8e2b0a12180490c81dc80c7023c13c818f00d61a04065808100c6017474784631c05020613c8003031e020406580271476006c088805d00fa118c71386011ce501f66fe87511be101ae3408613011e01ac013c6810c8e009c091816102fa)) (q (ReplayFast.packedGroup 6 0x29e029850d012f3fc40be8ff680a7006c7f0404187d64aac0484007803614340848006804f0edc0c380528037143400d8027028a462c3a880cd01b1009e00d850d004e0104064407f81ba38d2021c0f11fca049c7f140418086029a013c50d0026006c91088930092064405d86e924fe25a497d401b80361424286874f004e002494d803301dd009e284850d0e9e150c1fc91530ade158c91f80f909a1006e99d80138a1a142407d81090026000c03f887701c6036c2d3874f0036063c05c80410e120b1c04b84a9020a1ac4004929b004e343407740b98e9e150c89092010b46454c00684ef247e02e400f800a81b7038c08480fb0a1a036c05b401b8a1a169c00d40e380fe004c001810901f6142428686f9064a21a4a6c80e3031e4862071c18f10aa044400840db821203ec286802700820fac37f80ed0296053c06d80b190aa02ae711817d1c55009e2848026812f1434284807f10ee004c001810901f60e340c780ab05ee0bc4106809106860a4c42a92c101c501fe084850d000e042407d807f2442025a03fc50d0b4e042407d80d900373d040c7809123860d8c9de4013821203ec286818f0026006c06c802301223d042d391b28037004c2aa818f02121434284801b0e9e01fc3848f41224248042d18d9722a6003427780b9247d01fe3a784a9002a0024960929b00fe02c200dc1090026143428488771cbe063c07d80b701da053c0a5801b0b9a0fe490c8e1e803702dc17b81c48027063c08485090a1a1be4a6c810b10ee0c9443480091126044400983e5000a020c5088a010036396a088c00911260cac91f83ef2a9a15dc155410b8dfe0104084850d000e224c8c586410092002c97d844d092615dc33091d8821314340474107873a06140ef40fb8a12143494f8509019a14340a1838d01f6001a082c08d073a077c0c281ee819b14242ee850d112600b203fd4c3019a105c085807f19b10336066820481b302a406c8855029205540b18fd281cb136406ece3b02c238da06cc0a901ca21540a58e3b02c238d2054c0d901523e8c0b18fa481a70c5416340a981b2034c0938fa0813f11d4801402d805a4a1c06484ed00ef553c0e1874f0ac648fc1ed800d2639016e06e80a8805b463c011857b020a13b4aa7856310ee34e403b81c3020e050c2ee91e119561c0c16683170382027c02a855503224aac02d802d0212072c03f8e98805b11348b582051ad209140868d6f199240d46de8dc10b1200b2086c10d199e05f4661410d824e043202dc4cb0212081402d886b021b05fc6d6410980221a343439317046608c4aaf410781da008c2bd810509da553c2b6856324e234e403b81c30286146c8f087090526027c277888903b20814196838d03220554aaf9543020e08f40088e98820f3d9414040fb8a36050c149888881c7081400840b7816e038c0c481271fb903ce001868c81e3058c0b58fea819303cc06480f102c63aaa079d0e5219605ac74c402180423aac74c887701e3058406440e59cd2399c0b08e6c818b136474040a588c20292049cead012605fc87340939bc6031407280f301e24bec1f7804901ea224c04940f587de11342a18f7301dd03ce6e98daf0b320d1a078d0bf0e9e039406283f501e255643a8918b1f5a05247fa40f1a316024e04990e081cb031473c8ea50b320f542cc953925f50316756812701ca03cc062874f1bc603c2062c12702560f7c6f184e5018a36fc10240c58ea20f542b180c481e704ac87840f19b7e03be97d820500920f6c2b385630901039609390ac81c3010c7c140dd81ba05840be8f9881bb3e8c09b8f9c81b303ec71340d7a1ee43640b090ea81a705ac0b08e268193434c0938e8a80771a4c01d40bf9f3a049c71140a981523e9205bce371c6605f471d40ad9d4e034c73d40a99f4205347cd40a7a5121902007c12f001e04bc0538e75026e3a0a053c12f02c605fc85140a581ce020a04ac04d10e1024e0ba90ec810f16d400c406f80de021c74b817d1d51021e0c4817f21c501d61e7820480df42ec73e81272161018e944803d066245b2030c18300c23d4471e406182ae05447b8401182760044041405b92ca0ae46674051810e1fda01fd4f10e0d00d688181e126d2012a013c13300e10066013819c802302dc08f400f82ea056407b8e70800f035c0544005801e042c00880830a7e00140038a6914a60d6408b817303361e2c537879700c229c41dd948d012604a400c8017146a072451040198a12291431480f107a228d2003c00502da077c18b92cd001e042c041853f000e1c7c02086a70032024c01a8a9b04ce296201ac501006a0b9453040198106003c0858005062e05b40ef836d000f4b3429f8051007e00641c58093000e14243728a5f0e161c347ab85970d921e2c46d80e480a32a6c54c838b000d006601f838b000e00d2002c00f021605b4041836306320fac00c92cd297a04740288093000a2a6401a8aa680a30d8c146838d07d60c6428486e5015a15cc07983bd0b8a01d48c281db08b203843054005871a0d8c08a860706c20a3429f8a9b236e1e5444787290d4e4a8416181a5264600140968a4280330fac007810b0022020c53482d914dd003e008816d0106011c00180190632003c032881b0c8a032c0a0917506ee29a4537812101de006c04985091e110066023801102da) (ReplayFast.packedGroup 6 0x7c07580e91db647d479a4021809a3fc46a78d51004203ac76d8179049d008622b842b1fce016421b80199fee16bc00c8ff0803f21141ee8fc10b3e3dd433c8ff8801701146a78d5102f2002c0a3401b9a9e07cc0fa81ed1f823f6c7e38fcf00f206ea00bc0390345004e04c818f0026032ca8980c723ea50ac00d801704e6012410e82710042134c2bb82e7003e336c6a881491a31007e00f820706ca06fc9bd402181fe046a007c441001d006e0c780cb047e50aa00ac10128ae470c022916c8017515c102400587d60242001c0031c9a0802001c0050016000c18b919b05a616740da400b803a0642002c00b002a013c1a285350a8e0644023800300ca00148cd81df140e285c5048a110bfa0d6c02b4015802a002c2f68047000e01c400d86fb1b9a155c29a802114c629fc53e8a0b14ee0d84068402181e6001432380231431006e023807100421b2c005801b004e011c00581690035009e595830714e100862e886a7002a002c0108047000e01c477485ed008e063c00180f32336191c2fe80231ca60da4537402386d22822010c0150016011c0108071154e29c453f9359031e1e649fd8a188043001c2f6870d05fa002c023807102d22a9a00ac015003b001c37d401b954e4fbc5374015802a002c02381910006086c00280652336286450b8a09140e4f242fe8799110a138c50840158016004c0238083016a06440a0853d037a000c00280652336281c50881df0271004e0038dcc801717b400384f51b9a004c005870d222a0a3c2e683ed0de1004e2a3866101e60642005c0071b9a13d42a385270a4a17b40238201000601a41d383ab01e6206c8cd8143006a024400580730ba200fc248869f0a160d2c113809b002602340e984f701ce0aa2009c007002613da005c4f50a8e08041d38003103602442f680f30cb6001c01a804700d201c40a1919b0756373429385250de2174c351932700160d2c113809b02663d9c04681d309ee039c79440139f0e039c791400b800e37342f6950f09220adc9d740098c2e001e00387030dfa1c142868509001619c4004801310ee023c0378015003a01b405b8021024e062482b81ed003500860498e98803b161c2c280ad024e42ba00dc5ad0bb246fc00e40158012001c38290bd000e1c14286808f002a001c38290e48013001c2868705011e0324010801b0a1a001c382808f0e061bf4284874f00ee008c3a78027024e00b40878008805b1ec46a3402790ee009c3a78cd90011009e66a8cb1197232b44b28cd7014600da010c50d000e1c1404785090b4e017401040098a8603bc0c0929b013e003400483ce8047150c2868509009a0ad494d856300460fe200dc50d000e1c14005808f0a12006c3a8804d0a864a6c343806722a6008e908928a8037001c382850d0a12006c0548d231a4215543a7805301dd006e0058047000e1bf4382850d0a12006c038806d005a008c3a78027006603d200dc06d005a006c0458cc6805b33240a48d408037143494d806d001200348019179013e001c37e87050a12006c01682d500ea008a016c50d25360024006900322f2027c00386fd0e0a14240c7806d00aa06041e7802381ae010c0a480c48037143494d8009001a400c8bc859f013e169c00387030dfa1c1428480d3005a060407c83cf0ade035c02187fb0292393c74a8e8101ca132c01d400b800e1c0c382850d00161c5c2a2812507d6490c02092ab0666006c02f859f2372014c1ce802301be0232029d29b001200342cf91b9013e02a41e781808047001c38192ab07d61434083401b800e1c0c00592ab0082490c94083eb0e0a1434284801b0046014c083805a80a713fc03181ae8047008c08380aa804701ec0bf8107017d006e003800b0e060104382850d003601ec029806d016d006e28686028017008c009801b000e1424286800b253601fc38281028037143428480230026002c94d807f000e1c1404e817f0035027604e850d0a12008c009807f000e1c14755409d8a1a1424011801300164a6c03f80070e0a024e0be801a80ff13fc031827080db001c382850d0059002e286850910ee00241fc91530ac615b42278271247e347c2a1916b0c0202f40c884d30015019e28680070e0a0322021c04300fd014e0a48fa503123e6a019cd171a72022a013c74f1992331c0774023800e1c1428685090066004c084802321ca370c74c8189216603bc3a740238066005400d874f01de33640938dda802b05fc00a401b9cfe049c85e4013800e1434382808f0191001e00980230dfe001c9558190800f008c003801b07de1424286802722da004c6c08968804f1134260927e8047001c00d80130a1a1424029802301da00b405b814b004e053c058933b22da081490881012a55018e036915300c648fa029c00700a601b4033864080a71434922801b22da001a00ac17d1d55001e2848007002a004c2fb402781da04340a78cc8800f1434003880500590056003850d0a12014c053902110d21554013801502ce32bc90c817f10a9009e6a0817f19610056053850d0a12001c43b86f905ee4084029801309fa005442a817f004e027200ac509014e14340038869002a170c19290210df21bfc029804124324844060817b012612e42998453004a17a40088ff081270a4435282c31dda25bc07f83e50126020c22f84671db1))) (q (q (ReplayFast.packedGroup 5 0x343388061009a002c00d8edb01d60664428881f0352155c23188711ff1004600780011fc200447fb812702c2048c71e8fe701c23fca008c00f000200647f0400f80023f8400880130b32003c7f3815902c63fcc8dc8e3c801f004c0008fe10022356471e8175001d004e00880011fc23fdc09381611c7a4abc7f3401180023f840068dcc8003000407b800f800e3fca000c00f0a86115c00083c31a9e35440088e3d005e004c2188fe7002a3fec2df83ef089a08142ca9285004a03f434e8fff1ffa16e42c78ee3242a068a00ac059001e115c00085b5010e3b8c07588011f9e3b6c8ad81b3290a3f02009cdcd001d00460078001087a3732007c001003e004421e84350026003c2ab81190a8a548c22f80ff1ff1004e0018011811e007a000cff700263f3c00a8f35014a3b6c00086710cf23fe433b823300223fea00ac013003e025c00a84331fee0f0ca8785571ff6151c33b95131db611840359130802b025c1e192d080270f0c8b68015012e3fdc00086710cf219dc7fc8fcf1ff608cc6e680170c82004ca594017892210cc79a80e91c79005600b80150001005e1e1916c802b3fdc7e786771ff619e47fc86710b0e025c6a78d510466004422b8021040a06b400a881d1ee2456c00b40219fee19e47fc86710cee3fec7e782330022025c22b8021289e3f04028948480433fdc33c8ff90ce219dc7fd8fcf0466004423c8d4f1aa24aac3198543040a063c8d294b3046a02ba000c0971fee008422b80011c7a00bc03e40018042373401084571fee025c21980011fcd0086003801f007a025c1e18f47087d007e71e801f1db600840748f3523ea001c0304021800e38f42ab808308be3fe400f8edb01aa08cc7e7401f81d611840414019800e007a008c13f0195003e3388fcf002200647fc800f001a10c421e8fe11fce38f422f858d005e020c80480e91f8e1ecc79a400f801e3f8400fc43b0b320f740268060801f155c2a386711f9e004400c8ff90cea3fec1e1845f0b1a020c00784350bc23f9c7be92171f8e544c7b8900900623b6a007ce3d001e03a42488f348033004400385570a46151407f8565253a124c119822f0f6610b421a8edb1f823f1c7f080291c79003621c8e3d08563f9c02c8ff1086e3fdc0068457003203ac76d847f01023fe200cc00d085610e421b84571c7a3f9c02c8018801b10e471e80211ee200ac2aa842b1fce016421b8ff70b5e3fc42838d4f1aa221147e081f30b1206e47a28f351ff6123c2998023003e3dd4042800d07a619c433c8211097215d47fc40239c7a03ac76d9403009209841ee95110b8100867f8842b1fce10dc7fb804d0042) (ReplayFast.packedGroup 2 0x3609581231d31002e059800301863a8a001c5570a86462a000cff100023f8400780190022000c0008fe100220034005824100963fdc00785571efa02842a391cf0029002e00880011fc210bc0068ff700c200440008fe1001a004c2ab800f0016025400acedb1ff219e409e4013802200047f0842f1c7a)) (q (ReplayFast.packedGroup 1 0x16034800b000e00040c78004800f002c003808880173de400381fb0bba063c067400180e204cc0004003811e001c05980030016003487281751d55) (ReplayFast.packedGroup 0 0x740c880050006002418b8007000201a40014005800a000a003c0690285))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28362 : (runProg 6 (evenMask 217) (s28362,get4 s28362 0) p28362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h104 h106 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z7489 u24 24),(R u1 Z3 1)⟩,⟨(R u29 Z1051 29),(R (R Z4752 u72 72) u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨Z2742,Z6724,Z2742,Z2742⟩⟩,⟨⟨Z160,Z3868,(R Z7689 u104 104),Z160⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4859 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z1971 u104 104),Z5788,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2870,(R Z6848 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z4182,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1415,Z5151,Z1415,Z1415⟩,⟨(R u12 Z2246 12),Z6120,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3093 124),(R Z6984 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z714,Z4506,Z714,Z714⟩,⟨(R u29 Z1564 29),Z5418,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z6454 u24 24),Z2522,Z2522⟩,⟨Z3399,Z7213,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7522,(R u65 Z31 65)⟩,⟨(R Z1121 u24 24),(R (R Z4787 u72 72) u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1837,Z5649,Z1837,Z1837⟩,⟨Z2768,Z6753,Z2768,Z2768⟩⟩,⟨⟨Z247,(R Z3979 u72 72),(R Z7733 u104 104),Z247⟩,⟨Z1322,(R Z4893 u72 72),Z1322,Z1322⟩,⟨Z2046,Z5862,Z2046,Z2046⟩,⟨(R u113 Z2933 113),Z6866,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4280 u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),(R Z5315 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R Z6202 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),Z7039,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4550,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5464,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R Z7257 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R (R Z7556 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1146,(R Z4811 u72 72),Z1146,Z1146⟩,⟨(R Z1866 u104 104),Z5694,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2784,(R Z6794 u24 24),Z2784,Z2784⟩⟩,⟨⟨Z292,(R Z4016 u72 72),(R (R Z7765 u64 64) u128 128),Z292⟩,⟨Z1354,Z5089,Z1354,Z1354⟩,⟨Z2152,Z5988,Z2152,Z2152⟩,⟨(R u124 Z2983 124),Z6895,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4362,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1494 93),(R Z5346 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),(R Z6264 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3255,Z7088,Z3255,Z3255⟩⟩,⟨⟨(R Z933 u84 84),(R Z4594 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6620 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3530,(R (R Z7319 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R Z7606 u104 104),(R u1 Z102 1)⟩,⟨Z1184,(R Z4837 u72 72),Z1184,Z1184⟩,⟨Z1937,Z5742,Z1937,Z1937⟩,⟨(R u103 Z2823 103),(R Z6824 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4135,(R Z7803 u104 104),(R u103 Z345 103)⟩,⟨Z1386,Z5113,Z1386,Z1386⟩,⟨Z2214,Z6038,Z2214,Z2214⟩,⟨(R u124 Z3033 124),Z6948,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4430,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1510 29),(R Z5378 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z988,(R Z4668 u106 106),Z988,Z988⟩,⟨Z1773,Z5553,Z1773,Z1773⟩,⟨(R Z2654 u60 60),Z6680,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3596,(R (R Z7361 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,Z7494,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z4756 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨Z2749,Z6732,Z2749,Z2749⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3876,(R (R Z7696 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1261 29),(R Z4867 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,Z5803,Z1975,Z1975⟩,⟨(R Z2888 u128 128),Z6853,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),Z4187,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1421 12),Z5159,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z6166 u64 64) u128 128),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6994,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4515,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1568 29),Z5425,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6466 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3437,(R Z7235 u24 24),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R (R Z7530 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1131,(R (R (R Z4792 u72 72) u84 84) u106 106),Z1131,Z1131⟩,⟨Z1844,Z5659,Z1844,Z1844⟩,⟨Z2772,Z6757,Z2772,Z2772⟩⟩,⟨⟨Z259,(R Z3991 u72 72),(R Z7741 u104 104),Z259⟩,⟨Z1330,(R Z5073 u84 84),Z1330,Z1330⟩,⟨(R Z2053 u39 39),Z5960,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2952,Z6872,Z2952,Z2952⟩⟩,⟨⟨Z512,(R Z4290 u84 84),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z5321 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6212,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z7056 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z897,Z4556,Z897,Z897⟩,⟨(R u80 Z1640 80),Z5471,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2575,Z6534,Z2575,Z2575⟩,⟨Z3495,Z7275,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7568 u24 24),(R u65 Z68 65)⟩,⟨Z1164,(R Z4817 u72 72),Z1164,Z1164⟩,⟨(R Z1870 u104 104),Z5708,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2789,(R (R Z6805 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z296 u72 72),(R Z4026 u72 72),(R Z7771 u104 104),(R Z296 u72 72)⟩,⟨Z1358,Z5093,Z1358,Z1358⟩,⟨Z2159,(R Z6000 u104 104),Z2159,Z2159⟩,⟨(R Z2997 u106 106),(R Z6905 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z567 12),Z4378,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1498 93),(R Z5354 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6276,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7093,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z945,Z4599,Z945,Z945⟩,⟨Z1733,Z5522,Z1733,Z1733⟩,⟨(R u113 Z2613 113),Z6632,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3540,(R Z7332 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R (R Z7631 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1196,(R (R Z4842 u72 72) u106 106),Z1196,Z1196⟩,⟨Z1945,Z5757,Z1945,Z1945⟩,⟨(R u103 Z2830 103),(R Z6831 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z360,Z4146,(R (R (R Z7816 u64 64) u104 104) u128 128),Z360⟩,⟨Z1395,Z5121,Z1395,Z1395⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨Z3038,Z6953,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4444 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5384 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),(R Z6402 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,Z7177,Z3357,Z3357⟩⟩,⟨⟨Z997,Z4679,Z997,Z997⟩,⟨Z1789,(R Z5566 u106 106),Z1789,Z1789⟩,⟨(R u124 Z2665 124),(R (R Z6700 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3616,(R Z7370 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7505 u24 24),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z4761 u72 72) u106 106),Z1095,Z1095⟩,⟨Z1829,Z5619,Z1829,Z1829⟩,⟨Z2753,Z6737,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3880,(R Z7706 u104 104),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),(R Z4874 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),Z5813,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2893,(R Z6858 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z472 12),(R Z4258 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1430 12),(R Z5172 u106 106),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2298 45),Z6178,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,(R Z7009 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4526 u106 106),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1583 93),Z5437,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R Z6480 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,Z7241,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,Z7536,(R u1 Z40 1)⟩,⟨Z1136,(R (R Z4798 u72 72) u84 84),Z1136,Z1136⟩,⟨Z1852,Z5666,Z1852,Z1852⟩,⟨Z2776,Z6768,Z2776,Z2776⟩⟩,⟨⟨Z265,(R Z4002 u72 72),(R Z7746 u104 104),Z265⟩,⟨Z1337,(R Z5077 u84 84),Z1337,Z1337⟩,⟨(R u45 Z2090 45),Z5968,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2967 u60 60),(R (R Z6882 u64 64) u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4314,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1486 93),(R Z5328 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),(R Z7060 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z907,Z4567,Z907,Z907⟩,⟨(R Z1654 u128 128),Z5477,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2579 49),Z6556,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3501,(R (R Z7291 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3795,(R (R (R Z7577 u24 24) u64 64) u128 128),Z88⟩,⟨(R Z1172 u24 24),(R Z4825 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),Z5715,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,Z6811,Z2802,Z2802⟩⟩,⟨⟨Z300,(R Z4042 u72 72),(R (R Z7781 u64 64) u128 128),Z300⟩,⟨Z1368,Z5100,Z1368,Z1368⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨Z3018,(R (R Z6916 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z574 12),Z4399,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),(R Z5363 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6292 u64 64) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3320,(R (R Z7110 u24 24) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z962,Z4616,Z962,Z962⟩,⟨Z1737,Z5536,Z1737,Z1737⟩,⟨(R u113 Z2617 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3561,Z7343,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1200,(R Z4848 u72 72),Z1200,Z1200⟩,⟨Z1949,(R Z5770 u106 106),Z1949,Z1949⟩,⟨Z2840,Z6839,Z2840,Z2840⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4152,(R (R Z7826 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1407,Z5129,Z1407,Z1407⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨Z3051,(R (R Z6958 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4462,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5397 u84 84) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6422,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,(R (R Z7187 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z1004,Z4690,Z1004,Z1004⟩,⟨(R u103 Z1798 103),Z5575,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2682 49),Z6714,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,(R (R (R Z7376 u64 64) u104 104) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,Z7513,(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),(R Z4767 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1833,(R Z5636 u106 106),Z1833,Z1833⟩,⟨Z2759,Z6748,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R (R Z7722 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z4887 u72 72) u106 106),Z1307,Z1307⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z5842 u106 106),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u49 Z2908 49),(R (R (R Z6862 u64 64) u104 104) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z491,(R Z4274 u84 84),Z491,Z491⟩,⟨(R u124 Z1452 124),Z5182,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),(R Z6188 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7017,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4531,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5445,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,Z7248,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7547,(R u1 Z44 1)⟩,⟨Z1142,(R Z4804 u72 72),Z1142,Z1142⟩,⟨Z1859,Z5674,Z1859,Z1859⟩,⟨Z2780,Z6772,Z2780,Z2780⟩⟩,⟨⟨Z270,(R Z4011 u72 72),(R (R Z7753 u64 64) u128 128),Z270⟩,⟨Z1347,(R Z5082 u84 84),Z1347,Z1347⟩,⟨(R Z2133 u106 106),Z5980,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2972 u60 60),Z6888,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u15 Z531 15),Z4329,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1490 93),(R Z5339 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6254,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3233 u64 64),(R Z7083 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z929,Z4583,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3512,Z7311,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R (R Z7596 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1180,(R (R Z4831 u72 72) u106 106),Z1180,Z1180⟩,⟨Z1925,(R Z5732 u106 106),Z1925,Z1925⟩,⟨Z2818,(R Z6818 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R u15 Z314 15),(R Z4126 u84 84),(R (R Z7796 u64 64) u128 128),(R u15 Z314 15)⟩,⟨Z1376,Z5105,Z1376,Z1376⟩,⟨Z2209,(R (R Z6026 u64 64) u128 128),Z2209,Z2209⟩,⟨(R u124 Z3029 124),(R Z6924 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4419,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1506 29),(R Z5369 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z6358,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R (R Z7127 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z983 u84 84),(R Z4650 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,Z5547,Z1761,Z1761⟩,⟨(R Z2650 u60 60),Z6668,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3575,Z7348,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1242,(R Z4853 u72 72),Z1242,Z1242⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨Z2852,Z6843,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z420 1),(R Z4163 u106 106),(R (R Z7847 u64 64) u128 128),(R u1 Z420 1)⟩,⟨Z1411,Z5138,Z1411,Z1411⟩,⟨(R Z2240 u111 111),Z6092,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3086 124),(R (R Z6974 u24 24) u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4478,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),(R Z5406 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3393,Z7206,Z3393,Z3393⟩⟩,⟨⟨(R Z1014 u24 24),Z4719,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1815,Z5594,Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R Z6719 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3637,(R (R Z7391 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7490,(R u1 Z4 1)⟩,⟨(R u29 Z1057 29),(R Z4753 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,Z5604,Z1822,Z1822⟩,⟨Z2743,Z6725,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z161 12),Z3873,Z7691,(R u12 Z161 12)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4861 u72 72) u106 106),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z1972 u104 104),(R Z5796 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2873,Z6849,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z4183,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1416 12),Z5153,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2251 12),(R Z6122 u24 24),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3094 124),Z6987,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z722,Z4507,Z722,Z722⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5419,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2523 49),(R Z6456 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3432,(R (R Z7214 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7524,(R u65 Z32 65)⟩,⟨Z1122,(R (R Z4788 u72 72) u84 84),Z1122,Z1122⟩,⟨Z1838,Z5653,Z1838,Z1838⟩,⟨Z2769,Z6754,Z2769,Z2769⟩⟩,⟨⟨Z251,(R Z3980 u72 72),Z7734,Z251⟩,⟨Z1323,(R Z4899 u72 72),Z1323,Z1323⟩,⟨Z2049,Z5954,Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4286 u84 84) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1473 29),(R Z5316 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6204 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),(R Z7041 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4551,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5466 u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6524,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,Z7259,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R (R Z7560 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1147,(R Z4812 u72 72),Z1147,Z1147⟩,⟨(R Z1867 u104 104),Z5696,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2785,Z6795,Z2785,Z2785⟩⟩,⟨⟨Z293,(R (R Z4022 u72 72) u106 106),(R (R Z7767 u64 64) u128 128),Z293⟩,⟨Z1355,Z5090,Z1355,Z1355⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R u124 Z2985 124),(R (R Z6900 u64 64) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4366,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),(R Z5348 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6266,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7089,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z934,(R Z4595 u106 106),Z934,Z934⟩,⟨Z1712,Z5515,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R (R Z6626 u64 64) u104 104) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,(R Z7320 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R (R Z7617 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1193,(R Z4838 u72 72),Z1193,Z1193⟩,⟨Z1940,Z5748,Z1940,Z1940⟩,⟨(R u103 Z2827 103),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4138,(R Z7806 u104 104),(R (R Z347 u72 72) u79 79)⟩,⟨Z1388,Z5114,Z1388,Z1388⟩,⟨Z2215,Z6052,Z2215,Z2215⟩,⟨(R u124 Z3034 124),Z6949,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4434,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5380 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6392,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R Z7162 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z991,(R Z4670 u106 106),Z991,Z991⟩,⟨(R Z1786 u39 39),Z5555,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2659 124),(R (R Z6686 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3613,(R Z7362 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R (R Z7500 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z4757 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z5613,Z1826,Z1826⟩,⟨Z2750,Z6734,Z2750,Z2750⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3877,Z7698,(R (R Z190 u72 72) u84 84)⟩,⟨Z1278,(R (R Z4869 u72 72) u106 106),Z1278,Z1278⟩,⟨(R Z1976 u104 104),Z5805,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z465,Z4188,Z465,Z465⟩,⟨Z1424,Z5161,Z1424,Z1424⟩,⟨(R u124 Z2276 124),(R (R Z6168 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6996,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4516,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5429,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2527 49),(R Z6470 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7532,(R u1 Z37 1)⟩,⟨Z1132,(R (R Z4793 u72 72) u84 84),Z1132,Z1132⟩,⟨Z1846,Z5661,Z1846,Z1846⟩,⟨Z2773,Z6758,Z2773,Z2773⟩⟩,⟨⟨Z261,(R Z3992 u72 72),(R Z7742 u104 104),Z261⟩,⟨Z1332,(R Z5074 u84 84),Z1332,Z1332⟩,⟨(R Z2056 u48 48),Z5962,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2953,(R (R Z6873 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4298 u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5323 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2323 109),Z6224,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u128 128),Z7057,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z901,(R Z4562 u106 106),Z901,Z901⟩,⟨(R u80 Z1644 80),Z5472,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2576 49),(R Z6538 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R (R Z7277 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R (R Z7570 u24 24) u104 104),(R u65 Z69 65)⟩,⟨Z1167,(R Z4820 u72 72),Z1167,Z1167⟩,⟨Z1871,(R Z5710 u106 106),Z1871,Z1871⟩,⟨Z2791,(R Z6806 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R Z297 u72 72),(R Z4027 u72 72),(R (R (R Z7775 u64 64) u104 104) u128 128),(R Z297 u72 72)⟩,⟨Z1359,(R Z5095 u106 106),Z1359,Z1359⟩,⟨Z2160,Z6002,Z2160,Z2160⟩,⟨Z2999,Z6906,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z568 12),Z4379,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1499 93),(R Z5357 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6278,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,(R (R Z7094 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z957,Z4607,Z957,Z957⟩,⟨Z1734,Z5526,Z1734,Z1734⟩,⟨(R u113 Z2614 113),Z6636,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3542,(R (R Z7335 u24 24) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R Z7633 u24 24),(R u65 Z117 65)⟩,⟨Z1197,(R Z4843 u72 72),Z1197,Z1197⟩,⟨Z1946,Z5759,Z1946,Z1946⟩,⟨(R u103 Z2832 103),Z6832,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z366,Z4147,(R (R (R Z7817 u64 64) u104 104) u128 128),Z366⟩,⟨Z1400,Z5123,Z1400,Z1400⟩,⟨Z2223,Z6064,Z2223,Z2223⟩,⟨Z3041,Z6954,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4446,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5386 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R Z6404 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,Z7178,Z3359,Z3359⟩⟩,⟨⟨Z998,Z4686,Z998,Z998⟩,⟨(R Z1791 u39 39),(R Z5570 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2668 124),(R (R Z6706 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3617,(R Z7371 u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7506 u24 24),(R u65 Z24 65)⟩,⟨Z1101,(R Z4762 u72 72),Z1101,Z1101⟩,⟨Z1830,Z5621,Z1830,Z1830⟩,⟨Z2754,Z6741,Z2754,Z2754⟩⟩,⟨⟨Z194,Z3881,(R Z7707 u104 104),Z194⟩,⟨(R u93 Z1292 93),(R Z4875 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5816,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u49 Z2895 49),(R Z6859 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4262 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1440,(R Z5174 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6180,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7010 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z830,(R Z4527 u106 106),Z830,Z830⟩,⟨(R u93 Z1590 93),Z5439,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6484 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,Z7243,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R (R Z7538 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1137,(R Z4799 u72 72),Z1137,Z1137⟩,⟨Z1853,Z5668,Z1853,Z1853⟩,⟨Z2777,Z6769,Z2777,Z2777⟩⟩,⟨⟨Z266,(R Z4006 u72 72),(R (R (R Z7747 u64 64) u104 104) u128 128),Z266⟩,⟨Z1341,(R Z5078 u84 84),Z1341,Z1341⟩,⟨(R u45 Z2095 45),Z5974,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2968 u60 60),Z6884,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4318,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1487 93),(R Z5330 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6242,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3209,Z7062,Z3209,Z3209⟩⟩,⟨⟨Z908,Z4574,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5479,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,Z7307,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R Z7580 u104 104),(R u1 Z89 1)⟩,⟨(R Z1173 u24 24),(R Z4826 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5716,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2805,Z6812,Z2805,Z2805⟩⟩,⟨⟨(R u15 Z302 15),(R Z4043 u72 72),(R (R Z7786 u64 64) u128 128),(R u15 Z302 15)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨Z2198,Z6016,Z2198,Z2198⟩,⟨(R Z3023 u60 60),Z6918,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z575 12),Z4414,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1503 29),(R Z5364 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6350,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3321,(R Z7112 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z979,Z4618,Z979,Z979⟩,⟨Z1754,Z5542,Z1754,Z1754⟩,⟨Z2628,Z6656,Z2628,Z2628⟩,⟨Z3564,Z7344,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1229,(R Z4849 u72 72),Z1229,Z1229⟩,⟨Z1950,(R Z5772 u106 106),Z1950,Z1950⟩,⟨Z2841,(R Z6840 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4155,(R (R Z7829 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1408,Z5132,Z1408,Z1408⟩,⟨(R Z2236 u111 111),Z6076,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3080 124),(R Z6959 u24 24),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4466,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5399 u84 84) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z6426,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3384,Z7202,Z3384,Z3384⟩⟩,⟨⟨Z1005,Z4691,Z1005,Z1005⟩,⟨Z1799,Z5576,Z1799,Z1799⟩,⟨(R u49 Z2694 49),Z6715,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3632,(R (R Z7382 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,Z7515,(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),(R (R Z4784 u72 72) u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨Z2762,Z6750,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R (R Z7726 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1309,(R (R Z4888 u72 72) u106 106),Z1309,Z1309⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5848 u106 106),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u113 Z2921 113),Z6863,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,(R Z4276 u84 84),Z502,Z502⟩,⟨(R u29 Z1468 29),Z5192,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z6190,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7022,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4538,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5448,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2552 113),Z6506,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R Z7249 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,Z7548,(R u1 Z45 1)⟩,⟨Z1143,(R (R Z4806 u72 72) u106 106),Z1143,Z1143⟩,⟨Z1860,Z5676,Z1860,Z1860⟩,⟨Z2781,Z6773,Z2781,Z2781⟩⟩,⟨⟨Z281,(R Z4012 u72 72),Z7757,Z281⟩,⟨Z1349,(R Z5086 u84 84),Z1349,Z1349⟩,⟨Z2144,(R Z5982 u24 24),Z2144,Z2144⟩,⟨(R u124 Z2973 124),(R Z6889 u24 24),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z554,Z4330,Z554,Z554⟩,⟨(R u93 Z1491 93),(R Z5342 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6260,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3234 u64 64),Z7084,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4584,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3519,Z7313,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,Z7598,(R u1 Z99 1)⟩,⟨Z1181,(R Z4832 u72 72),Z1181,Z1181⟩,⟨Z1931,(R Z5734 u106 106),Z1931,Z1931⟩,⟨(R u103 Z2819 103),(R Z6819 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u15 Z317 15),Z4130,(R Z7797 u104 104),(R u15 Z317 15)⟩,⟨Z1380,Z5106,Z1380,Z1380⟩,⟨Z2211,(R (R Z6028 u64 64) u128 128),Z2211,Z2211⟩,⟨(R u124 Z3030 124),(R (R Z6931 u64 64) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z585 12),Z4422,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1507 29),(R Z5373 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z6360,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,(R (R Z7136 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z984 u84 84),(R Z4651 u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1762 u106 106),Z5549,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2651,(R (R Z6670 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3589,(R (R Z7352 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3857,(R (R (R Z7677 u24 24) u64 64) u128 128),Z141⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4855 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,Z5778,Z1967,Z1967⟩,⟨(R (R Z2864 u24 24) u64 64),Z6845,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4164 u106 106),(R (R Z7848 u64 64) u128 128),(R u1 Z421 1)⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨(R Z2241 u111 111),(R (R Z6098 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3087 124),(R Z6975 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4487 u106 106),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),(R Z5407 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3394,Z7208,Z3394,Z3394⟩⟩,⟨⟨(R Z1015 u24 24),Z4730,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨Z2731,Z6720,Z2731,Z2731⟩,⟨Z3639,(R (R Z7394 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7491,(R u1 Z6 1)⟩,⟨Z1065,(R Z4754 u72 72),Z1065,Z1065⟩,⟨Z1823,Z5608,Z1823,Z1823⟩,⟨Z2745,Z6726,Z2745,Z2745⟩⟩,⟨⟨Z164,Z3874,Z7692,Z164⟩,⟨Z1254,(R Z4864 u72 72),Z1254,Z1254⟩,⟨(R Z1973 u104 104),(R Z5798 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2879,Z6850,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,Z5155,Z1418,Z1418⟩,⟨(R u12 Z2257 12),(R Z6138 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 Z3098 124),(R (R Z6991 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4510,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1566 29),Z5422,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6458 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,(R Z7227 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7525,(R u65 Z34 65)⟩,⟨Z1124,(R (R Z4789 u72 72) u84 84),Z1124,Z1124⟩,⟨Z1840,Z5654,Z1840,Z1840⟩,⟨Z2770,Z6755,Z2770,Z2770⟩⟩,⟨⟨Z256,(R (R Z3986 u72 72) u84 84),Z7735,Z256⟩,⟨Z1327,(R Z4900 u72 72),Z1327,Z1327⟩,⟨(R (R Z2051 u39 39) u48 48),Z5956,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨Z2942,Z6869,Z2942,Z2942⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4287 u84 84) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1474 29),(R Z5317 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6206,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),Z7054,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,Z4553,Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5467,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R Z7266 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R (R Z7565 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1148,(R Z4814 u72 72),Z1148,Z1148⟩,⟨Z1868,Z5697,Z1868,Z1868⟩,⟨Z2786,Z6799,Z2786,Z2786⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4023 u72 72) u106 106),(R Z7769 u104 104),(R Z294 u72 72)⟩,⟨Z1356,Z5091,Z1356,Z1356⟩,⟨Z2157,Z5996,Z2157,Z2157⟩,⟨(R u124 Z2987 124),Z6901,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4370,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5350 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6270,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨(R Z3259 u128 128),Z7091,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z936,(R Z4596 u106 106),Z936,Z936⟩,⟨Z1723,Z5517,Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,Z7321,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R (R Z7622 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1194,(R Z4839 u72 72),Z1194,Z1194⟩,⟨Z1942,(R Z5754 u106 106),Z1942,Z1942⟩,⟨Z2828,Z6829,Z2828,Z2828⟩⟩,⟨⟨Z354,Z4142,(R (R (R Z7807 u64 64) u104 104) u128 128),Z354⟩,⟨Z1391,Z5116,Z1391,Z1391⟩,⟨Z2217,(R Z6055 u24 24),Z2217,Z2217⟩,⟨(R u124 Z3035 124),Z6950,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4442 u106 106),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5381 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,Z7174,Z3351,Z3351⟩⟩,⟨⟨Z992,(R Z4671 u106 106),Z992,Z992⟩,⟨(R Z1787 u39 39),Z5557,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2660,(R (R Z6688 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3614,Z7364,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R Z7501 u24 24),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R Z4758 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨Z2751,Z6735,Z2751,Z2751⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R (R Z7704 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),(R Z4870 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z5806,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z6856 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4253 u84 84),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u12 Z1425 12),Z5163,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6170,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7000 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4518,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1580 93),Z5430,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R Z6472 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,Z7238,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z7533,(R u1 Z38 1)⟩,⟨Z1133,(R (R Z4795 u72 72) u84 84),Z1133,Z1133⟩,⟨Z1847,Z5663,Z1847,Z1847⟩,⟨Z2774,Z6761,Z2774,Z2774⟩⟩,⟨⟨Z262,(R Z3994 u72 72),(R Z7743 u104 104),Z262⟩,⟨Z1333,(R Z5075 u84 84),Z1333,Z1333⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨Z2964,(R (R Z6877 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z516 12),(R Z4306 u84 84),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1484 93),(R Z5325 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),Z7058,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z902,(R Z4563 u106 106),Z902,Z902⟩,⟨(R u80 Z1646 80),(R Z5474 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2577 49),Z6548,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3498,Z7278,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7572 u24 24),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),(R Z4822 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5711,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2792,Z6807,Z2792,Z2792⟩⟩,⟨⟨Z298,(R Z4035 u72 72),Z7776,Z298⟩,⟨Z1360,Z5096,Z1360,Z1360⟩,⟨Z2162,Z6006,Z2162,Z2162⟩,⟨Z3011,(R Z6909 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z569 12),Z4386,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1500,(R Z5359 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6286,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R Z7095 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z959,Z4608,Z959,Z959⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6638,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3559,(R Z7341 u24 24),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R Z7637 u24 24),(R u65 Z118 65)⟩,⟨Z1198,(R Z4845 u72 72),Z1198,Z1198⟩,⟨Z1947,Z5760,Z1947,Z1947⟩,⟨(R u103 Z2833 103),Z6833,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4149,Z7818,(R (R Z374 u16 16) u24 24)⟩,⟨Z1403,Z5125,Z1403,Z1403⟩,⟨Z2224,(R Z6070 u104 104),Z2224,Z2224⟩,⟨Z3043,Z6955,Z3043,Z3043⟩⟩,⟨⟨Z671,Z4447,Z671,Z671⟩,⟨(R u93 Z1532 93),(R Z5388 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R Z7180 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z999,Z4687,Z999,Z999⟩,⟨(R u103 Z1796 103),(R Z5571 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2671 124),(R (R Z6708 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3618,(R Z7372 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1105,(R Z4764 u72 72),Z1105,Z1105⟩,⟨Z1831,(R Z5632 u106 106),Z1831,Z1831⟩,⟨Z2755,Z6742,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R (R (R Z7711 u64 64) u104 104) u128 128),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R Z4883 u72 72) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5839 u106 106),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u49 Z2902 49),(R Z6860 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z476,(R Z4266 u84 84),Z476,Z476⟩,⟨(R u124 Z1443 124),Z5179,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2300 45),Z6182,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7011 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4529,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5441,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z6488 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,Z7245,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R (R (R Z7545 u64 64) u104 104) u128 128),(R u1 Z42 1)⟩,⟨Z1139,(R Z4801 u72 72),Z1139,Z1139⟩,⟨Z1854,Z5670,Z1854,Z1854⟩,⟨Z2778,Z6770,Z2778,Z2778⟩⟩,⟨⟨Z267,(R Z4007 u72 72),Z7748,Z267⟩,⟨Z1343,(R Z5079 u84 84),Z1343,Z1343⟩,⟨Z2107,Z5976,Z2107,Z2107⟩,⟨(R Z2969 u60 60),Z6885,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4322,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1488 93),(R Z5331 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z6246 u24 24),Z2329,Z2329⟩,⟨Z3211,(R (R Z7067 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z926,Z4575,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5480,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,Z7309,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R (R Z7587 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1175,(R Z4828 u72 72),Z1175,Z1175⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5719,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),Z6815,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4046 u72 72),(R (R Z7790 u64 64) u128 128),(R u15 Z305 15)⟩,⟨Z1370,Z5102,Z1370,Z1370⟩,⟨Z2199,Z6020,Z2199,Z2199⟩,⟨(R u124 Z3026 124),(R Z6920 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4415,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1504 29),(R (R Z5366 u84 84) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u112 (R u80 Z2474 80) 112),(R Z6354 u24 24),(R u112 (R u80 Z2474 80) 112),(R u112 (R u80 Z2474 80) 112)⟩,⟨Z3325,(R Z7120 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z980,Z4619,Z980,Z980⟩,⟨(R Z1759 u106 106),(R Z5544 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,Z6660,Z2647,Z2647⟩,⟨Z3566,(R Z7345 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3852,(R (R Z7661 u24 24) u104 104),(R u65 Z128 65)⟩,⟨Z1231,(R Z4850 u72 72),Z1231,Z1231⟩,⟨Z1956,(R Z5773 u106 106),Z1956,Z1956⟩,⟨Z2843,Z6841,Z2843,Z2843⟩⟩,⟨⟨Z406,Z4156,(R (R Z7831 u64 64) u128 128),Z406⟩,⟨Z1409,Z5134,Z1409,Z1409⟩,⟨(R Z2237 u111 111),Z6080,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3081 124),Z6961,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4467,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5401 u84 84) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,Z7204,Z3385,Z3385⟩⟩,⟨⟨Z1009,Z4715,Z1009,Z1009⟩,⟨(R u103 Z1808 103),Z5586,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),Z6717,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,Z7383,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,Z7516,(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),(R (R Z4785 u72 72) u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1835,Z5642,Z1835,Z1835⟩,⟨Z2763,Z6751,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),Z3939,(R (R Z7729 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1315,(R Z4890 u72 72),Z1315,Z1315⟩,⟨Z2042,Z5858,Z2042,Z2042⟩,⟨(R u113 Z2927 113),Z6864,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4277 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5313 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z6192,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5454,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z6510,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,Z7251,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7550,(R u65 Z62 65)⟩,⟨Z1144,(R Z4807 u72 72),Z1144,Z1144⟩,⟨Z1864,(R Z5689 u106 106),Z1864,Z1864⟩,⟨Z2782,(R (R Z6778 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z290,(R Z4014 u72 72),(R (R Z7758 u64 64) u128 128),Z290⟩,⟨Z1350,(R Z5087 u84 84),Z1350,Z1350⟩,⟨Z2150,(R Z5984 u24 24),Z2150,Z2150⟩,⟨(R u124 Z2976 124),Z6890,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z558,(R Z4342 u106 106),Z558,Z558⟩,⟨(R u93 Z1492 93),(R Z5343 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z6262 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u64 64),Z7085,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4587,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6608 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3524,Z7314,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,Z7602,(R u1 Z100 1)⟩,⟨Z1182,(R Z4834 u72 72),Z1182,Z1182⟩,⟨Z1935,Z5739,Z1935,Z1935⟩,⟨(R u103 Z2821 103),(R (R Z6821 u24 24) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4132,(R Z7798 u104 104),(R Z323 u39 39)⟩,⟨Z1381,(R Z5108 u106 106),Z1381,Z1381⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨(R u124 Z3031 124),Z6946,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4426,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5375 u84 84) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z6374,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z7138,Z3333,Z3333⟩⟩,⟨⟨(R Z985 u84 84),(R Z4652 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1763 u106 106),Z5550,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2652 u60 60),(R (R Z6672 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3591,(R Z7354 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3861,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u12 Z158 12)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4857 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1968,Z5784,Z1968,Z1968⟩,⟨(R (R Z2866 u24 24) u64 64),Z6846,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5148,Z1413,Z1413⟩,⟨Z2242,(R (R Z6100 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u124 Z3088 124),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4490,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5413 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2519 113),(R Z6450 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,Z7209,Z3395,Z3395⟩⟩,⟨⟨Z1042,Z4731,Z1042,Z1042⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨Z2734,Z6721,Z2734,Z2734⟩,⟨Z3641,(R (R Z7396 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7492,(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R Z4755 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z5610 u106 106),Z1824,Z1824⟩,⟨Z2748,(R (R Z6730 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3875,Z7694,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),(R Z4866 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1974 u104 104),(R Z5800 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6851,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z459,Z4186,Z459,Z459⟩,⟨(R u12 Z1419 12),Z5156,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u112 Z2273 112),Z6152,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6993 u104 104),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4511,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5424 u106 106),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2525 49),(R (R Z6464 u24 24) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3434,(R (R Z7230 u24 24) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7529,Z35⟩,⟨Z1128,(R (R Z4790 u72 72) u84 84),Z1128,Z1128⟩,⟨Z1841,Z5657,Z1841,Z1841⟩,⟨Z2771,(R Z6756 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z258,(R Z3990 u72 72),(R (R Z7740 u64 64) u128 128),Z258⟩,⟨Z1328,(R Z4903 u72 72),Z1328,Z1328⟩,⟨(R (R Z2052 u39 39) u48 48),Z5958,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2946,Z6871,Z2946,Z2946⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4288 u84 84) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1476 29),(R Z5318 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),Z7055,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,Z4555,Z894,Z894⟩,⟨(R u80 Z1638 80),Z5469,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3493,(R Z7267 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R Z7567 u24 24),(R u65 Z67 65)⟩,⟨Z1160,(R Z4816 u72 72),Z1160,Z1160⟩,⟨(R Z1869 u104 104),Z5703,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2787,Z6803,Z2787,Z2787⟩⟩,⟨⟨(R Z295 u72 72),(R Z4025 u72 72),(R Z7770 u104 104),(R Z295 u72 72)⟩,⟨Z1357,Z5092,Z1357,Z1357⟩,⟨Z2158,(R Z5998 u104 104),Z2158,Z2158⟩,⟨Z2990,Z6903,Z2990,Z2990⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4374,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),(R Z5353 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u112 (R u109 Z2359 109) 112),Z6272,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7092,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z941,Z4597,Z941,Z941⟩,⟨Z1732,Z5519,Z1732,Z1732⟩,⟨(R u113 Z2612 113),Z6630,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3536,(R (R Z7331 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R (R Z7626 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1195,(R Z4840 u72 72),Z1195,Z1195⟩,⟨Z1943,Z5755,Z1943,Z1943⟩,⟨(R u103 Z2829 103),Z6830,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z357,Z4143,(R (R (R Z7811 u64 64) u104 104) u128 128),Z357⟩,⟨Z1394,Z5117,Z1394,Z1394⟩,⟨Z2218,(R Z6056 u24 24),Z2218,Z2218⟩,⟨Z3037,Z6952,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4443 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5383 u84 84) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R Z7176 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z993,Z4677,Z993,Z993⟩,⟨(R Z1788 u39 39),Z5558,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2662 124),Z6692,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3615,(R (R Z7369 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R Z7503 u24 24),(R u65 Z22 65)⟩,⟨Z1091,(R Z4759 u72 72),Z1091,Z1091⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨Z2752,(R Z6736 u24 24),Z2752,Z2752⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3879,(R Z7705 u104 104),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R Z4872 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z5812,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z6857 u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4254 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1427 12),Z5164,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2297 45),Z6171,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7002,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4519,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6476 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R Z7240 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,Z7535,(R u1 Z39 1)⟩,⟨Z1134,(R (R Z4797 u72 72) u84 84),Z1134,Z1134⟩,⟨Z1848,(R Z5665 u106 106),Z1848,Z1848⟩,⟨Z2775,(R (R Z6763 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z263,(R Z3998 u72 72),(R Z7745 u104 104),Z263⟩,⟨Z1335,(R Z5076 u84 84),Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z5966,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R (R Z6880 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4310 u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1485 93),(R Z5326 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),Z7059,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z906,Z4565,Z906,Z906⟩,⟨(R u80 Z1649 80),Z5475,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2578 49),Z6552,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3500,(R (R Z7286 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R Z7576 u24 24),(R u65 Z71 65)⟩,⟨(R Z1170 u24 24),(R Z4824 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z5713,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,(R Z6810 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z299 u72 72),(R Z4036 u72 72),Z7778,(R Z299 u72 72)⟩,⟨Z1362,Z5098,Z1362,Z1362⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z3012,Z6910,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z573 12),Z4398,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1501 29),(R Z5362 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R (R Z6290 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R (R Z7106 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z960,Z4615,Z960,Z960⟩,⟨Z1736,Z5532,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6644,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3560,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R Z7641 u24 24),(R u65 Z125 65)⟩,⟨Z1199,(R Z4847 u72 72),Z1199,Z1199⟩,⟨Z1948,(R Z5768 u106 106),Z1948,Z1948⟩,⟨Z2835,(R (R Z6838 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4151,(R (R Z7822 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1406,Z5128,Z1406,Z1406⟩,⟨Z2225,(R Z6072 u104 104),Z2225,Z2225⟩,⟨Z3044,Z6956,Z3044,Z3044⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4454,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),(R Z5389 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z6420 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3380,Z7181,Z3380,Z3380⟩⟩,⟨⟨Z1003,Z4688,Z1003,Z1003⟩,⟨(R u103 Z1797 103),Z5573,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2677 u84 84),(R (R Z6712 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3619,(R Z7375 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,Z7512,(R u65 Z26 65)⟩,⟨Z1114,(R Z4766 u72 72),Z1114,Z1114⟩,⟨Z1832,(R Z5634 u106 106),Z1832,Z1832⟩,⟨Z2757,(R (R Z6747 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R (R Z7717 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1304,(R (R Z4885 u72 72) u106 106),Z1304,Z1304⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5841 u106 106),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u49 Z2907 49),(R Z6861 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z478,(R Z4270 u84 84),Z478,Z478⟩,⟨(R u124 Z1446 124),Z5181,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2302 45),(R Z6186 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7015 u64 64) u104 104) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z5444,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R Z7247 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,Z7546,(R u1 Z43 1)⟩,⟨Z1140,(R Z4803 u72 72),Z1140,Z1140⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨Z2779,(R Z6771 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z269,(R Z4010 u72 72),Z7749,Z269⟩,⟨Z1344,(R (R Z5081 u84 84) u106 106),Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),Z6887,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),Z4326,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1489 93),(R Z5338 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6250,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3228,Z7082,Z3228,Z3228⟩⟩,⟨⟨Z927,Z4576,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6574,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3510,Z7310,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R Z7589 u104 104),(R u1 Z91 1)⟩,⟨Z1179,(R Z4829 u72 72),Z1179,Z1179⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨(R u103 Z2816 103),(R (R Z6817 u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4047 u72 72),(R (R Z7795 u64 64) u128 128),(R u15 Z308 15)⟩,⟨Z1374,Z5103,Z1374,Z1374⟩,⟨Z2205,Z6024,Z2205,Z2205⟩,⟨(R u124 Z3028 124),Z6921,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4418,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1505 29),(R Z5367 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z6356 u24 24),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128)⟩,⟨Z3326,Z7122,Z3326,Z3326⟩⟩,⟨⟨Z982,Z4620,Z982,Z982⟩,⟨(R Z1760 u106 106),Z5545,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2649 u60 60),Z6664,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R (R (R (R Z7666 u24 24) u64 64) u104 104) u128 128),(R u65 Z129 65)⟩,⟨Z1236,(R (R Z4852 u72 72) u106 106),Z1236,Z1236⟩,⟨Z1957,Z5775,Z1957,Z1957⟩,⟨Z2846,Z6842,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z408 1),(R Z4162 u106 106),(R (R Z7842 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1410,Z5136,Z1410,Z1410⟩,⟨(R Z2238 u111 111),Z6084,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3082 124),(R Z6971 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4470,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1553,(R Z5404 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z6432,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,Z7205,Z3392,Z3392⟩⟩,⟨⟨(R Z1010 u24 24),Z4718,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1809 103),Z5588,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2713 113),Z6718,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3635,(R (R Z7387 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,(R (R Z7521 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),(R (R Z4786 u72 72) u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,Z5648,Z1836,Z1836⟩,⟨Z2764,(R Z6752 u24 24),Z2764,Z2764⟩⟩,⟨⟨Z244,(R Z3978 u72 72),(R (R Z7731 u64 64) u128 128),Z244⟩,⟨Z1321,(R Z4892 u72 72),Z1321,Z1321⟩,⟨Z2043,Z5859,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z6865,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4278 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1470 29),(R Z5314 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6198,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3158,Z7037,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5458,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6516,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R (R Z7256 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R Z7551 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1145,(R Z4809 u72 72),Z1145,Z1145⟩,⟨(R Z1865 u104 104),(R Z5691 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2783,Z6793,Z2783,Z2783⟩⟩,⟨⟨Z291,(R Z4015 u72 72),(R (R Z7762 u64 64) u128 128),Z291⟩,⟨Z1353,Z5088,Z1353,Z1353⟩,⟨Z2151,Z5986,Z2151,Z2151⟩,⟨Z2979,Z6894,Z2979,Z2979⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4347,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1493 93),(R (R Z5345 u84 84) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R Z6263 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,Z7086,Z3237,Z3237⟩⟩,⟨⟨(R Z932 u84 84),Z4588,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5508,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6612 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3528,Z7315,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R (R Z7604 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1183,(R Z4836 u72 72),Z1183,Z1183⟩,⟨Z1936,Z5741,Z1936,Z1936⟩,⟨Z2822,(R Z6823 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z342 103),Z4134,(R (R (R Z7802 u64 64) u104 104) u128 128),(R u103 Z342 103)⟩,⟨Z1383,Z5109,Z1383,Z1383⟩,⟨Z2213,Z6032,Z2213,Z2213⟩,⟨(R u124 Z3032 124),(R Z6947 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4429,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1509 29),(R Z5376 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2499 49),Z6378,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3335,(R Z7145 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z986 u84 84),(R Z4667 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R Z5552 u106 106),Z1765,Z1765⟩,⟨(R Z2653 u60 60),Z6676,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3595,Z7356,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3866,Z7688,(R u12 Z159 12)⟩,⟨(R Z1251 u72 72),(R Z4858 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1969,Z5785,Z1969,Z1969⟩,⟨Z2867,(R (R Z6847 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),Z4175,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z5150 u106 106),Z1414,Z1414⟩,⟨Z2244,Z6108,Z2244,Z2244⟩,⟨(R u124 Z3092 124),Z6982,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4491,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),(R Z5417 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),(R Z6452 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3397,Z7210,Z3397,Z3397⟩⟩,⟨⟨(R u29 Z1044 29),Z4732,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R Z5601 u106 106),Z1820,Z1820⟩,⟨Z2736,(R Z6723 u104 104),Z2736,Z2736⟩,⟨Z3642,(R (R Z7397 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28362 ok28362)
