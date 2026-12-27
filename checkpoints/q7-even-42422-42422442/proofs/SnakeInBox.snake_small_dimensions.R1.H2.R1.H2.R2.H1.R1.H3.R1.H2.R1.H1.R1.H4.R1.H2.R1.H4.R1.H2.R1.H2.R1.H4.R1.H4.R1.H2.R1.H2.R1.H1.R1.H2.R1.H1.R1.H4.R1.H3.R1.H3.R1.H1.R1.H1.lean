import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s28194 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 8264961085922410414108) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 5460866824533992112136) (lf 175926223028280) (lf 175926223028280)) (lf 15369543845)) (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 8265105202209998159902) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 114358605185036) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662515)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 7379562415175108132908) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 114360350015526) (lf 123159329734856) (lf 123159329734856)) (lf 2064608)) (node (node (lf 7896026205551489900690) (lf 7822203197156533583896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288604825) (lf 7896125296833490157620) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 9003056034351061729318) (lf 8389402717) (lf 8389402717)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 127552476479496) (lf 46734412161093) (lf 46734412161093)) (lf 16577781959)) (node (node (lf 13624270987) (lf 900814488306475052) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 7379508369780556333096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 130851414065166) (lf 59928820162573) (lf 59928820162573)) (lf 134706483601589)) (node (node (lf 83418980840616371454885892) (lf 954875284275494988) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424633159703) (lf 123156845821996) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 127556503011396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178761)) (node (node (lf 101715094446217) (lf 7822284261949826400280) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 105565330604086) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 9076843027138708570180) (lf 14832738461) (lf 14832738461)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 734173611149213724) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 6715398556030482104350) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 8707691939896383438856) (lf 1630279) (lf 1630279)) (lf 15906726059)) (node (node (lf 112711552966797) (lf 1135002774548742190) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 8265060171711282511912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 101165002326036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986667575)) (node (node (lf 117110136283269) (lf 1135024762163740739) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 9297978763947629002798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1949806) (lf 65426781003847) (lf 65426781003847)) (lf 3490073)) (node (node (lf 120958896808084) (lf 6420178592157042720796) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953559221) (lf 9298059838636526469184) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9003074085033454960744) (lf 1892581) (lf 1892581)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (node (lf 12416524425) (lf 9297969747952281223198) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 91268860657676) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930598572)) (node (node (lf 86871016292486) (lf 1135006073083625524) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 101165136543766) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 118207768879251) (lf 7379409281792660979736) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638497305) (lf 117659421818926) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108003719927611542) (lf 9002839860469435924516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309861)) (node (node (lf 352291) (lf 8264916049926136627228) (lf 352291) (lf 352291)) (node (lf 516151) (lf 123158724870216) (lf 516151) (lf 516151)) (lf 7315726437) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 105563585773596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 78074452492296) (lf 12953559225) (lf 12953559225)) (lf 7047274535)) (node (node (lf 110512261111941) (lf 1134993975838007326) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611234469) (lf 6641602578033813061672) (lf 11611234469) (lf 11611234469)) (node (lf 1044949476249731208) (lf 82472901722126) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1108019665060905138)) (node (node (lf 14161207443) (lf 918844288233209928) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 9298023798844391161900) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 135251071254566) (lf 14430150867) (lf 14430150867)) (lf 16913268928)) (node (node (lf 1253401) (lf 9297942723055982067736) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 7896161325630509187124) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241820701) (lf 114361557975096) (lf 6241820701) (lf 6241820701)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 774708756306296856) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 7527028273677414498334) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 6125057697579801018376) (lf 117111747322053) (lf 117111747322053)) (lf 1908841)) (node (node (lf 24740957888523) (lf 11543273516) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142328842320922066958) (lf 7379517376979811090472) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939107644646129676) (lf 101164599672846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 134705544077493)) (node (node (lf 99516339626131) (lf 13690830915) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 7379508373079091216430) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 1622086) (lf 134704470319253) (lf 134704470319253)) (lf 3408145)) (node (node (lf 101165338640520) (lf 109961363914776) (lf 101165338640520) (lf 101165338640520)) (node (lf 104466222563498) (lf 7896125297933001785398) (lf 104466222563498) (lf 104466222563498)) (node (lf 14967038111) (lf 134153707094086) (lf 14967038111) (lf 14967038111)) (lf 3539277))) (node (node (node (lf 1543577607) (lf 783715955829489692) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378424328) (lf 7895990176750040891422) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 118210990497927) (lf 108860778528776) (lf 118210990497927) (lf 118210990497927)) (lf 1941613)) (node (node (lf 918828892453707914) (lf 864790088998453300) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953428137) (lf 116559507521576) (lf 12953428137) (lf 12953428137)) (node (lf 8707854109071898083468) (lf 134150351650836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 135805928259766)) (node (node (lf 7822230218758660702340) (lf 16912769148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540278906820018198) (lf 130857453863016) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3473693)) (node (node (lf 34636696838159) (lf 7822131141761518780444) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 116561118134336) (lf 12685058221) (lf 12685058221)) (lf 1876131) (lf 3391835))) (node (node (node (lf 13356032135) (lf 774708756708950046) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 7822284265248361283614) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 1146892) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413527748780)) (node (node (lf 783713206178758790) (lf 954863182198366262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579237) (lf 7379508371979579588652) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 9076734915458884042774) (lf 6510223433) (lf 6510223433)) (lf 1711436585126035516)) (node (node (lf 100615582834823) (lf 7084306412609045069848) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543145) (lf 100067638165556) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 134151425392676) (lf 680011) (lf 680011)) (lf 3424553)) (node (node (lf 1400995) (lf 7527055294175667142684) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 116561923440716) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 7822338307344378200092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 82472499068936) (lf 581699) (lf 581699)) (lf 6912794663)) (node (node (lf 900812293645844612) (lf 918826693899681832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12684992677) (lf 8264916056523206393896) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 8559964868217642598414) (lf 15772262603) (lf 15772262603)) (lf 8389566565)) (node (node (lf 46732801122323) (lf 13422362659) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 8265060173910305767468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 127555697705016) (lf 14430134419) (lf 14430134419)) (lf 3260675)) (node (node (lf 10330428896601853558792) (lf 8264952076524132401176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499763) (lf 8265105214304626065460) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 134152767569976) (lf 15101305045) (lf 15101305045)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 954846689523949592) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 9297915704756752678942) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 6789149491433807593480) (lf 117111478853765) (lf 117111478853765)) (lf 128108474212521)) (node (node (lf 5167751181) (lf 810743601377476654) (lf 5167751181) (lf 5167751181)) (node (lf 11745452175) (lf 100066832859176) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 8781587005880947834894) (lf 112713566560397) (lf 112713566560397)) (lf 1103514964915290292)) (node (node (lf 99516339658901) (lf 1008922871206674499) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 98967723868206) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1704016) (lf 134704470204565) (lf 134704470204565)) (lf 3522833)) (node (node (lf 1279072873654419468) (lf 9298077831044803428376) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575901) (lf 9298113876334496874550) (lf 4362575901) (lf 4362575901)) (node (lf 193520556802128) (lf 130855843250256) (lf 193520556802128) (lf 193520556802128)) (lf 3490127))) (node (node (node (lf 2617368583) (lf 864776894858919964) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 6715425577628246376478) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 134149546344456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127639757)) (node (node (lf 2080497671) (lf 954862087988478004) (lf 2080497671) (lf 2080497671)) (node (lf 12886327464) (lf 123156577386536) (lf 12886327464) (lf 12886327464)) (node (lf 5436399631) (lf 9076843000750429503508) (lf 5436399631) (lf 5436399631)) (lf 7986913385)) (node (node (lf 30238650343447) (lf 7084252369413516525592) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 7822338317239982850094) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 135255903092846) (lf 118211661586583) (lf 118211661586583)) (lf 3408159)) (node (node (lf 1288063580368977934) (lf 6715371533333206204444) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16980091053) (lf 138551351017536) (lf 16980091053) (lf 16980091053)) (lf 1892515) (lf 3318163))) (node (node (node (lf 1677795333) (lf 810734798842003486) (lf 1677795333) (lf 1677795333)) (node (lf 11611234443) (lf 7822320294045380313118) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 135249326424076) (lf 110514274869385) (lf 110514274869385)) (lf 909359)) (node (node (lf 5435924489) (lf 13087719478) (lf 5435924489) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 8264952087519248678956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 101166076067876) (lf 5436448841) (lf 5436448841)) (lf 139104664527037)) (node (node (lf 118208171532435) (lf 6420241640352802766872) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 105565196386356) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 101166210285606) (lf 1810635) (lf 1810635)) (lf 3457327)) (node (node (lf 29140078338053) (lf 9297942725255005323292) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 138552156323916) (lf 12819292319) (lf 12819292319)) (lf 16443580645) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 9298077833243826683932) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 101164197019656) (lf 1630403) (lf 1630403)) (lf 15638257831)) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 15906349229) (lf 8264925063722461151272) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 108861181181966) (lf 1679437) (lf 1679437)) (lf 7852433461)) (node (node (lf 29139004465157) (lf 1135017068199903304) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 135252279214136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3482023)) (node (node (lf 1261038683667202056) (lf 7896026202248525037592) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 417835) (lf 138550545711156) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 114362363281476) (lf 14832804045) (lf 14832804045)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 7527046288075924013086) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 7305739390291907379208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108541313192)) (node (node (lf 112711552835723) (lf 954858784151855150) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040452263) (lf 9298023796645367906344) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 9003074035555431710734) (lf 130306155323533) (lf 130306155323533)) (lf 974951)) (node (node (lf 117110136316053) (lf 1135023665269669972) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 7822239238048180518958) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 134154378182736) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277079)) (node (node (lf 103914386137229) (lf 123155503644696) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 138550679928886) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 135255500439656) (lf 15101321425) (lf 15101321425)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 963856087936163868) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 7822230222052832739358) (lf 11342749833) (lf 11342749833)) (node (lf 57729259987013) (lf 6789068428839538032652) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590573)) (node (node (lf 3154370575) (lf 12080021539) (lf 3154370575) (lf 3154370575)) (node (lf 3557187603) (lf 7084333445201925619756) (lf 3557187603) (lf 3557187603)) (node (lf 1504262754050588742) (lf 101165136543766) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 206716105818216)) (node (node (lf 84023517546404981246148614) (lf 85772107743256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 8265096203806836424750) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 8560036937906308562980) (lf 135804116066455) (lf 135804116066455)) (lf 3522847)) (node (node (lf 122058542669966) (lf 92369446043676) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362592303) (lf 116561655005256) (lf 4362592303) (lf 4362592303)) (lf 1990851) (lf 3473761))) (node (node (node (lf 4899282953) (lf 918823944785068062) (lf 4899282953) (lf 4899282953)) (node (lf 8633859947400709554314) (lf 112160789856286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 101164465455116) (lf 128107132035269) (lf 128107132035269)) (lf 16040902830)) (node (node (lf 149538950201356) (lf 954868679756505152) (lf 149538950201356) (lf 149538950201356)) (node (lf 93091568025198314593222676) (lf 7822239236948668891180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734856) (lf 134151425392676) (lf 123159329734856) (lf 123159329734856)) (lf 25636552766)) (node (node (lf 118209782210711) (lf 94568200896536) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107875993) (lf 8265042163909842763828) (lf 101717107875993) (lf 101717107875993)) (node (lf 122060556353738) (lf 114360350015526) (lf 122060556353738) (lf 122060556353738)) (lf 3424565)) (node (node (lf 99517413531813) (lf 98966515908636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 138552693194836) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 100066027552796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223011896) (lf 76974940848136) (lf 175926223011896) (lf 175926223011896)) (lf 9003074085041038983332)) (node (node (lf 110512261111943) (lf 10603749406) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068316684945203691532) (lf 117658348077086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 127552744914956) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577880275)) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 7527136367765052981292) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 1359910) (lf 1728595) (lf 1728595)) (lf 2064576)) (node (node (lf 7896026202252887867526) (lf 7895990173451506008088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7084382990303170461848) (lf 8265060178308352278580) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510321693) (lf 9003074048749571244070) (lf 6510321693) (lf 6510321693)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 734172511369134104) (lf 4630585349) (lf 4630585349)) (node (lf 127005338427527) (lf 138548935098396) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734143692805) (lf 129751499767816) (lf 46734143692805) (lf 46734143692805)) (lf 16577781927)) (node (node (lf 13624500363) (lf 963864889196724268) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 134149948997646) (lf 59928551661581) (lf 59928551661581)) (lf 139104664461525)) (node (node (lf 86321931657363) (lf 1008918473160097859) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 129755526299716) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 105563317338136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 9298023804341949300790) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 114362497499206) (lf 16980353181) (lf 16980353181)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 711654507528044572) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 7084333437505344225310) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839069255) (lf 8781478916191355863048) (lf 5839069255) (lf 5839069255)) (lf 16040943819)) (node (node (lf 774704907278172292) (lf 1135002771931029550) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745468585) (lf 112161460944936) (lf 11745468585) (lf 11745468585)) (node (lf 8117504253868195217548) (lf 107762072190996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805995245751)) (node (node (lf 6641530511650192507012) (lf 15033172035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 7379562416274619760686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 1998964) (lf 65426781003799) (lf 65426781003799)) (lf 3375389)) (node (node (lf 120958896808076) (lf 6641539521041959993372) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953559213) (lf 7822338327135587500096) (lf 12953559213) (lf 12953559213)) (lf 1925349) (lf 3424599))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 15637881001) (lf 7896026205547059920926) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 101164465455116) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676)) (node (node (lf 95667109314694) (lf 1135006070465912884) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308953267) (lf 9297942734051098345516) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 107762206408726) (lf 5436448841) (lf 5436448841)) (lf 1711436585663037532)) (node (node (lf 87421443301511) (lf 86871619387416) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639465) (lf 123156980039726) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553853078) (lf 108862657576996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162407)) (node (node (lf 417827) (lf 94568469331996) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 9298167929425630068808) (lf 4228243487) (lf 4228243487)) (lf 7852597349) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 9298023790048298139676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581245) (lf 6789041405042750504968) (lf 1581245) (lf 1581245)) (lf 7449927719)) (node (node (lf 110512261243017) (lf 774711505823563816) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234445) (lf 6715389554328785485864) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 6789077437138304417806) (lf 1663051) (lf 1663051)) (lf 2007157)) (node (node (lf 945853788350218387) (lf 954873085252239432) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 109962706092076) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 108863999754296) (lf 16309199059) (lf 16309199059)) (lf 3187075)) (node (node (lf 13745439023113) (lf 6715425574329711493144) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495894168) (lf 8265096207105371308084) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8389369933) (lf 127555697705016) (lf 8389369933) (lf 8389369933)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 810737553325326360) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 7895963155152276619294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 6789140484234552836104) (lf 125907840344261) (lf 125907840344261)) (lf 7047028777)) (node (node (lf 3020005381) (lf 13087637548) (lf 3020005381) (lf 3020005381)) (node (lf 11142328850567594852366) (lf 7822239234749645635624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 9002839848374808018958) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513980628)) (node (node (lf 117108525670547) (lf 13691805772) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 7527082325669036064814) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 127556637229126) (lf 134705007206597) (lf 134705007206597)) (lf 3440913)) (node (node (lf 101165338624136) (lf 9298059816646293913624) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548349) (lf 8265060179407863906358) (lf 1548349) (lf 1548349)) (node (lf 123160269340830) (lf 135253218738246) (lf 123160269340830) (lf 123160269340830)) (lf 3359055))) (node (node (node (lf 2617319431) (lf 810737553593761820) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 8264925058224903012382) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575462789314) (lf 114358336749576) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68726792233005)) (node (node (lf 918828892453707908) (lf 900818892459933748) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105564794618024) (lf 9298113868637915480104) (lf 105564794618024) (lf 105564794618024)) (node (lf 5436432455) (lf 9076626827968315326484) (lf 5436432455) (lf 5436432455)) (lf 135805928128694)) (node (node (lf 7822230220957683957892) (lf 16912449603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 105564793733166) (lf 1515577) (lf 1515577)) (node (lf 1540295949585891350) (lf 134155988795496) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3490077)) (node (node (lf 157232243326990) (lf 7895918118056491204636) (lf 157232243326990) (lf 157232243326990)) (node (lf 12685058205) (lf 9298113881832055013440) (lf 12685058205) (lf 12685058205)) (lf 1925351) (lf 3473755))) (node (node (node (lf 7305658333200028598407) (lf 783715955963707422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 7896071241543333707806) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023240) (lf 129751768203276) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1957999)) (node (node (lf 1006739465) (lf 963877534855512118) (lf 1006739465) (lf 1006739465)) (node (lf 31339638464533) (lf 7527082324569524437036) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 127553416003606) (lf 663625) (lf 663625)) (lf 16980549869)) (node (node (lf 118207768879239) (lf 7379454317788934766616) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543129) (lf 7379562419573154644020) (lf 4362543129) (lf 4362543129)) (node (lf 190221686292554) (lf 9003056033251550101540) (lf 190221686292554) (lf 190221686292554)) (lf 3391789)) (node (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9298113888429124780108) (lf 12953575599) (lf 12953575599)) (lf 7852564517) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 7896125283639350624284) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 82472499068936) (lf 614467) (lf 614467)) (lf 16040927463)) (node (node (lf 900812294652502150) (lf 1008913530189774888) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 94569274638376) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 90169483231246) (lf 13758980235) (lf 13758980235)) (lf 8389566549)) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 112161729380396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 129754720993336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3416479)) (node (node (lf 1261021641035644936) (lf 98966247473176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 499755) (lf 117659824472116) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 135252279214136) (lf 15101305037) (lf 15101305037)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 1008913529116033048) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 6420241643651337650206) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 7674593206973476683784) (lf 125908377247941) (lf 125908377247941)) (lf 128108541542600)) (node (node (lf 42334217805837) (lf 819750793317302307) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 7379562412976084877352) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871693) (lf 127552879132686) (lf 130305886871693) (lf 130305886871693)) (lf 9298262528114529304756)) (node (node (lf 117108525703317) (lf 1008922877850550356) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 9297969756748374245422) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 127557308317776) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277077)) (node (node (lf 1279072875734867988) (lf 116558433779736) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8389140541) (lf 8265105215404137693238) (lf 8389140541) (lf 8389140541)) (node (lf 23623114844) (lf 134154378182736) (lf 23623114844) (lf 23623114844)) (lf 3539279))) (node (node (node (lf 2617434119) (lf 918820090991370268) (lf 2617434119) (lf 2617434119)) (node (lf 15637749927) (lf 7084360459103108497438) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 135249057988616) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104127639725)) (node (node (lf 3154370575) (lf 954862082686738484) (lf 3154370575) (lf 3154370575)) (node (lf 12886311080) (lf 138549740404776) (lf 12886311080) (lf 12886311080)) (node (lf 7449747471) (lf 9076897043945958047764) (lf 7449747471) (lf 7449747471)) (lf 7986913337)) (node (node (lf 47830836387863) (lf 7379400274593406222360) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 8265060175009817395246) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164759) (lf 135256305746036) (lf 135804116164759) (lf 135804116164759)) (lf 3440927)) (node (node (lf 104464276177038) (lf 7084306414808068325404) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980091037) (lf 7822338331533634011208) (lf 16980091037) (lf 16980091037)) (lf 1990891) (lf 3375457))) (node (node (node (lf 2751537157) (lf 864780749256523806) (lf 2751537157) (lf 2751537157)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 90169349013516) (lf 128107132035271) (lf 128107132035271)) (lf 16040935654)) (node (node (lf 149534520999944) (lf 1135007169977540662) (lf 149534520999944) (lf 149534520999944)) (node (lf 93091568025198314593337380) (lf 98967589650476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 114360215797796) (lf 6510223437) (lf 6510223437)) (lf 1139544861982818492)) (node (node (lf 118209782145171) (lf 6715389545532692463640) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 9298023803242437673012) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 8560118003799113007142) (lf 1827027) (lf 1827027)) (lf 3522863)) (node (node (lf 88255274378863047984037892) (lf 7084360458003596869660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 117661971955796) (lf 12819226783) (lf 12819226783)) (lf 15638241477) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 116558702215196) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 108860778528776) (lf 1663171) (lf 1663171)) (lf 16577847527)) (node (node (lf 11476770955) (lf 810742501865848876) (lf 11476770955) (lf 11476770955)) (node (lf 15906218125) (lf 95668786282536) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710789) (lf 114358739402766) (lf 59928551710789) (lf 59928551710789)) (lf 68727329169461)) (node (node (lf 46732801187861) (lf 1135017065582231619) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 9298113870836938735660) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200348022960848916) (lf 108864805060676) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3514795)) (node (node (lf 84122774184073) (lf 8264961083723387158552) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371881738282) (lf 7379562420672666271798) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980353237) (lf 127556503011396) (lf 16980353237) (lf 16980353237)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 7895981169550786134046) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 7674674271766769500168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108407095464)) (node (node (lf 95118293049477) (lf 11678277678) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 7527172394363048755240) (lf 16040583343) (lf 16040583343)) (node (lf 130306960629957) (lf 9003083042754686468110) (lf 130306960629957) (lf 130306960629957)) (lf 974935)) (node (node (lf 99516339626117) (lf 1135023662652096579) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 7896026214343152943150) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 135253889826896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375385)) (node (node (lf 121506572181645) (lf 138548666662936) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 7527172407557188288576) (lf 4094009373) (lf 4094009373)) (node (lf 15101305041) (lf 134156257230956) (lf 15101305041) (lf 15101305041)) (lf 3490133))) (node (node (node (lf 11208302727) (lf 1008892084880957468) (lf 11208302727) (lf 11208302727)) (node (lf 15637749925) (lf 7896017198347805163550) (lf 15637749925) (lf 15637749925)) (node (lf 40136939708425) (lf 81373255860236) (lf 40136939708425) (lf 40136939708425)) (lf 130307497500845)) (node (node (lf 96217938911371) (lf 12080930868) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 7379481350381815316524) (lf 12282405043) (lf 12282405043)) (node (lf 1504246260973486094) (lf 108861718052886) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 206716105818168)) (node (node (lf 84023517546408279781031942) (lf 9297861658262689251352) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825655833) (lf 116559910174766) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951430) (lf 9002758795676143108132) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178789)) (node (node (lf 999903581552427150) (lf 6420241642551826022428) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592287) (lf 9298113886230101524552) (lf 4362592287) (lf 4362592287)) (lf 1990819) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 918821190502998046) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 9298077834343338311710) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 9076626823570268815372) (lf 114912455598217) (lf 114912455598217)) (lf 131407344877742)) (node (node (lf 149538950201352) (lf 963875879145463872) (lf 149538950201352) (lf 149538950201352)) (node (lf 101716973740197) (lf 7896026213243641315372) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027423944) (lf 135250937036836) (lf 14027423944) (lf 14027423944)) (lf 25636487230)) (node (node (lf 118209782145159) (lf 9297933715856727310360) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703145) (lf 109963242962996) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 8560226090190170095654) (lf 1810525) (lf 1810525)) (lf 3522869)) (node (node (lf 99517145063557) (lf 9297969746852769595420) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 123159664394326) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676901) (lf 3424633))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 7527136358968959959068) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 6789032397843495747592) (lf 12953575609) (lf 12953575609)) (lf 7986815079)) (node (node (lf 92919001325701) (lf 13087522846) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865973856059428) (lf 123155906297886) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 129751768203276) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880243)) (node (node (lf 14161191059) (lf 1135012667535679552) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 7822284272944942678060) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 127554489745446) (lf 5839167571) (lf 5839167571)) (lf 16913268928)) (node (node (lf 7896026205551489900678) (lf 8264925054926368129048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 112162266251316) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820749) (lf 9076680890955053170744) (lf 6241820749) (lf 6241820749)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 711652308504789016) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 6420223629252828135454) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 134149546344456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959)) (node (node (lf 909820592747806859) (lf 1008900880973979692) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049777679) (lf 9297969753449839362088) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 135249460641806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664461493)) (node (node (lf 99516071190675) (lf 13690830883) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 6715425586424339398702) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 134153572876356) (lf 134704470319301) (lf 134704470319301)) (lf 3293449)) (node (node (lf 84122707067016) (lf 9298023787849274884120) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564843) (lf 7896107283534492270646) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 127556637229126) (lf 15101321431) (lf 15101321431)) (lf 3440973))) (node (node (node (lf 1105927) (lf 756694358065217564) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 7527055295275178770462) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 7674728314962298044424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15772246187)) (node (node (lf 918820095354028164) (lf 819754099167117364) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953444525) (lf 9298077839840896450600) (lf 12953444525) (lf 12953444525)) (node (lf 8707854109071898132620) (lf 1212436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805189939383)) (node (node (lf 7822122132367603810436) (lf 15033983072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 7527136368864564609070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 2015350) (lf 65426780905495) (lf 65426780905495)) (lf 3391773)) (node (node (lf 990895282651824268) (lf 7084261378811794538524) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559197) (lf 112163071557696) (lf 12953559197) (lf 12953559197)) (lf 1990885) (lf 3490135))) (node (node (node (lf 11208417415) (lf 1134992876326379548) (lf 11208417415) (lf 11208417415)) (node (lf 15637749897) (lf 100066161770526) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 107761535320076) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930401964)) (node (node (lf 95668115988618) (lf 864791188510081078) (lf 95668115988618) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 6715425585324827770924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 108861718052886) (lf 6510223437) (lf 6510223437)) (lf 1711436585663037500)) (node (node (lf 100615985504407) (lf 6641584554839210524696) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 138550143057966) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 127554355527716) (lf 761939) (lf 761939)) (lf 3211559)) (node (node (lf 1351843) (lf 6715398554930970476572) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 138551887888456) (lf 516143) (lf 516143)) (lf 7047258181) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 1581241) (lf 8559928836122088685576) (lf 1581241) (lf 1581241)) (lf 7986798663)) (node (node (lf 756688309476966532) (lf 810740302842593320) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218155) (lf 7379472340983537303592) (lf 15906218155) (lf 15906218155)) (node (lf 630859) (lf 7674521152677973508110) (lf 630859) (lf 630859)) (lf 8389566579)) (node (node (lf 1220629) (lf 963880277192015939) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 7822338316140471222316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 114361557975096) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 31337759301641) (lf 7084360455804573614104) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845361676440) (lf 116560312827956) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241755165) (lf 129754720993336) (lf 6241755165) (lf 6241755165)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 819744752580083736) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 8264898036627138740254) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 90169080578056) (lf 112713432342661) (lf 112713432342661)) (lf 13282128667113555558440)) (node (node (lf 3020136461) (lf 1135001675037114412) (lf 3020136461) (lf 3020136461)) (node (lf 11142328850567594819598) (lf 7896026211044618059816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724082829) (lf 108861181181966) (lf 114912724082829) (lf 114912724082829)) (lf 1135041812513980596)) (node (node (lf 117110136283283) (lf 1135019264605519939) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 7822230230848925761582) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 134153707094086) (lf 121510330671253) (lf 121510330671253)) (lf 3457297)) (node (node (lf 1286173) (lf 7896125281440327368728) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 112162400469046) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 9003074066341757288518) (lf 1843297) (lf 1843297)) (lf 3408207))) (node (node (node (lf 4764803079) (lf 878301993364799516) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 95668115193886) (lf 92919941079177) (lf 92919941079177)) (node (lf 963880284776317062) (lf 8560226073697495678984) (lf 963880284776317062) (lf 963880284776317062)) (lf 13429788191944845590604)) (node (node (lf 1171471) (lf 918833290969448500) (lf 1171471) (lf 1171471)) (node (lf 11678351528) (lf 8265105207707556298792) (lf 11678351528) (lf 11678351528)) (node (lf 7449747531) (lf 108861583835156) (lf 7449747531) (lf 7449747531)) (lf 1112522164304265398)) (node (node (lf 7822230220957885309060) (lf 5829873772398985314328) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 9298023799943902789678) (lf 35737953558581) (lf 35737953558581)) (node (lf 1540295949585793046) (lf 134156257230956) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3522845)) (node (node (lf 157234323775510) (lf 86871887822876) (lf 157234323775510) (lf 157234323775510)) (node (lf 16980091061) (lf 117660629778496) (lf 16980091061) (lf 16980091061)) (lf 1990887) (lf 3490139))) (node (node (node (lf 1122313) (lf 878297595452440606) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 105563719991326) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 130851279847436) (lf 114912455614661) (lf 114912455614661)) (lf 909419)) (node (node (lf 5435940877) (lf 12215148598) (lf 5435940877) (lf 5435940877)) (node (lf 64325255864357) (lf 7822230229749414133804) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 130851950936086) (lf 794705) (lf 794705)) (lf 16980549853)) (node (node (lf 118209782161559) (lf 8264898033328603856920) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825541145) (lf 7527136372163099492404) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 9076843009546522525732) (lf 1827037) (lf 1827037)) (lf 3457325)) (node (node (lf 1351717) (lf 7895990175650529263644) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 117661435084876) (lf 12953575583) (lf 12953575583)) (lf 6778560549) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 8265060165114212745244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 90169080578056) (lf 680003) (lf 680003)) (lf 16577798375)) (node (node (lf 900812294652502148) (lf 13087604776) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218149) (lf 7084333443002902364200) (lf 15906218149) (lf 15906218149)) (node (lf 15772246155) (lf 91268994875406) (lf 15772246155) (lf 15772246155)) (lf 8389566517)) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 9298077842039919706156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 130854232637496) (lf 1744981) (lf 1744981)) (lf 3449251)) (node (node (lf 1261038683667218452) (lf 7084369463003828371480) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 516147) (lf 123157382692916) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 9003056044246666379320) (lf 16980386013) (lf 16980386013)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 10200834072) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 6641602572536254922782) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 91268592222216) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542568)) (node (node (lf 95118293049483) (lf 864786796906020910) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226791) (lf 7527136365566029725736) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 134149948997646) (lf 130306155323589) (lf 130306155323589)) (lf 1135041811574325428)) (node (node (lf 99516071190661) (lf 14227767363) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 7084369475098456277038) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 129756331606096) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162391)) (node (node (lf 1279072875734867980) (lf 8265105198911463276568) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802128) (lf 135253889826896) (lf 193520556802128) (lf 193520556802128)) (lf 3375445))) (node (node (node (lf 4765048839) (lf 954848888547205148) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 7379508364282998194206) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 78074720927756) (lf 1646665) (lf 1646665)) (lf 130307900154029)) (node (node (lf 253967) (lf 1008905279020490804) (lf 253967) (lf 253967)) (node (lf 1466419) (lf 6641611587432091074604) (lf 1466419) (lf 1466419)) (node (lf 7449698375) (lf 90170020102166) (lf 7449698375) (lf 7449698375)) (lf 7986815033)) (node (node (lf 47832447000599) (lf 7822122132363240767512) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 112161863598126) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 6789149506826970382372) (lf 135804653068487) (lf 135804653068487)) (lf 3473695)) (node (node (lf 122056462221454) (lf 7822176177757792567324) (lf 122056462221454) (lf 122056462221454)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3408225))) (node (node (node (lf 2751668233) (lf 864777994370547742) (lf 2751668233) (lf 2751668233)) (node (lf 11745452171) (lf 9298059819944828796958) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 91268860657676) (lf 114912455614601) (lf 114912455614601)) (lf 131407344877742)) (node (node (lf 1225023080049508360) (lf 1135014320695902262) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 1343524) (lf 6510223433) (lf 6510223433)) (lf 25636552814)) (node (node (lf 100615985488007) (lf 7822194189957278826520) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719529) (lf 7822320306140008218676) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 9002839861568947552294) (lf 1827019) (lf 1827019)) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 7379508363183486566428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864796144030826654) (lf 123159530176596) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638241445) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 114358336749576) (lf 1728707) (lf 1728707)) (lf 16040911047)) (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 6715425583125804515368) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 1163278) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576213)) (node (node (lf 46732801122309) (lf 954875282128011340) (lf 46732801122309) (lf 46732801122309)) (node (lf 65424767508519) (lf 8265105209906579554348) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879316) (lf 114362363281476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3547567)) (node (node (lf 101715094462613) (lf 100065759117336) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 7527136373262611120182) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 134153572876356) (lf 14832803997) (lf 14832803997)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1134996726496591896) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 101164197019656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939)) (node (node (lf 112710479093893) (lf 11677491246) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452239) (lf 109962437656616) (lf 16040452239) (lf 16040452239)) (node (lf 121509793800333) (lf 90169885884436) (lf 121509793800333) (lf 121509793800333)) (lf 974903)) (node (node (lf 117108525670533) (lf 14362632278) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 8264961095818015064110) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1900648) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3408153)) (node (node (lf 103364630315148) (lf 6198817663272125448220) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107757) (lf 8265042170506912530496) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 135255903092846) (lf 123709958095056) (lf 123709958095056)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 10469269532) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 8264952079822667284510) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 8559955859918876213260) (lf 57729796874311) (lf 57729796874311)) (lf 139104127393965)) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 7822203208151649861676) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754050588686) (lf 1228822) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 206716105719864)) (node (node (lf 87421443301523) (lf 6198817661073102192664) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 9298113871936450363438) (lf 35737953542169) (lf 35737953542169)) (node (lf 999917328870719638) (lf 101166076067876) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173)) (node (node (lf 303139) (lf 6715389547731715719196) (lf 303139) (lf 303139)) (node (lf 532543) (lf 117661166649416) (lf 532543) (lf 532543)) (lf 8929278100447367282850) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 954849988058832926) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 116558836432926) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 107761535320076) (lf 128106595131529) (lf 128106595131529)) (lf 16577896691)) (node (node (lf 149538950184968) (lf 1008911876090257472) (lf 149538950184968) (lf 149538950184968)) (node (lf 101716973740181) (lf 8264961094718503436332) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097868) (lf 101166210285606) (lf 15034097868) (lf 15034097868)) (lf 210014640652350)) (node (node (lf 6715326495144419672198) (lf 6715398552731947221016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 9298059832039456702516) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 127554489745446) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 99517413499013) (lf 7084369465202851627036) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 138552827412566) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547845) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 7822284264148849655836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581247) (lf 5534662808028219293704) (lf 1581247) (lf 1581247)) (lf 7047274567)) (node (node (lf 110511187370117) (lf 1134996726899245086) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 138549069316126) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747592) (lf 9076842996352382992396) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16309182643)) (node (node (lf 12013723795) (lf 918844280247222339) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 105564659515436) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933395) (lf 134151559610406) (lf 5704933395) (lf 5704933395)) (lf 1835200)) (node (node (lf 7896026205551422750854) (lf 95667712540696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 9298077846437966217268) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369941) (lf 108863999754296) (lf 8389369941) (lf 8389369941)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 756694357796782104) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 6641584558137745408030) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 135249057988616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9076870068535266164902)) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 7084369471799921393704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 7674674275065304383502) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664330421)) (node (node (lf 117108257235091) (lf 13691543628) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 7084360467899201519662) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 114362497499206) (lf 117112149942421) (lf 117112149942421)) (lf 3375377)) (node (node (lf 101165338640532) (lf 7822320290746845429784) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 109963377180726) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 130855172161606) (lf 15101321375) (lf 15101321375)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 774708756574732316) (lf 1006706695) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 7822203200455068467230) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023060679) (lf 107761266884616) (lf 127008023060679) (lf 127008023060679)) (lf 1071986469458493610)) (node (node (lf 918828891447050372) (lf 864790095440904244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953444521) (lf 8265096200508301541416) (lf 12953444521) (lf 12953444521)) (node (lf 8707854107422429315212) (lf 127553281785876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805928259798)) (node (node (lf 7822230220957885309074) (lf 1135030259721961539) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540295949585891398) (lf 129757942218856) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3440925)) (node (node (lf 1302559) (lf 7526983236581629083676) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 9298077853035035983936) (lf 16980123837) (lf 16980123837)) (lf 1876163) (lf 3359067))) (node (node (node (lf 13355901063) (lf 1135014318951071772) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 7527136360068471586846) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 114358605185036) (lf 57729259970569) (lf 57729259970569)) (lf 9298226494919463764140)) (node (node (lf 95668115988614) (lf 954863187500105782) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (node (lf 663629) (lf 114359276273686) (lf 663629) (lf 663629)) (lf 1711436585662906428)) (node (node (lf 118208171548823) (lf 6715371531134182948888) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953443865) (lf 7084369478396991160372) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 130852890460196) (lf 761931) (lf 761931)) (lf 3309863)) (node (node (lf 1368227) (lf 7084333436405832597532) (lf 1368227) (lf 1368227)) (node (lf 516127) (lf 7896161338824648720460) (lf 516127) (lf 516127)) (lf 7047258149) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 109961632350236) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 81372987424776) (lf 565315) (lf 565315)) (lf 7986798631)) (node (node (lf 900803497552822404) (lf 864783498371137576) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125925) (lf 7822194198753371848744) (lf 130303739125925) (lf 130303739125925)) (node (lf 876619) (lf 82472901722126) (lf 876619) (lf 876619)) (lf 7852679221)) (node (node (lf 46731190509587) (lf 1008916280780783688) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 7896125292435443646508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1507384) (lf 16309215443) (lf 16309215443)) (lf 3219847)) (node (node (lf 31337759285257) (lf 7379508360984463310872) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 9298113875234985246772) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 130854232637496) (lf 8389369885) (lf 8389369885)) (lf 3506497))) (node (node (node (lf 78582687194285503361908741) (lf 864774695835664408) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8486322024707295297670) (lf 92369580261406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 8560027915313891016712) (lf 125908377215173) (lf 125908377215173)) (lf 128108608430249)) (node (node (lf 5167620109) (lf 1135001672419401772) (lf 5167620109) (lf 5167620109)) (node (lf 11745452199) (lf 8264961092519480180776) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 114358739402766) (lf 130305886871749) (lf 130305886871749)) (lf 1135041812513849524)) (node (node (lf 86321931657349) (lf 963886874261880899) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 8264952088618760306734) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 135253218738246) (lf 134705007206549) (lf 134705007206549)) (lf 3490065)) (node (node (lf 1279055281468375052) (lf 112160387203096) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 127557308317776) (lf 193520556802128) (lf 193520556802128)) (lf 3457359))) (node (node (node (lf 1543626759) (lf 864780749122306076) (lf 1543626759) (lf 1543626759)) (node (lf 12416524455) (lf 9297942726354516951070) (lf 12416524455) (lf 12416524455)) (node (lf 1035937878814244998) (lf 127552476479496) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13429720636300764741676)) (node (node (lf 2080497675) (lf 918841538447507508) (lf 2080497675) (lf 2080497675)) (node (lf 12886327468) (lf 117659019165736) (lf 12886327468) (lf 12886327468)) (node (lf 7449747527) (lf 134150351650836) (lf 7449747527) (lf 7449747527)) (lf 135805122822326)) (node (node (lf 1237015) (lf 6420169582758764707864) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 109962840309806) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 135255768875116) (lf 135804116164807) (lf 135804116164807)) (lf 3359007)) (node (node (lf 157234323775502) (lf 6420223628153316507676) (lf 157234323775502) (lf 157234323775502)) (node (lf 12684992669) (lf 123158187999296) (lf 12684992669) (lf 12684992669)) (lf 1892547) (lf 3539291))) (node (node (node (lf 1677795335) (lf 810737553727979550) (lf 1677795335) (lf 1677795335)) (node (lf 11745468587) (lf 9298023791147809767454) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 134149814779916) (lf 128106595147973) (lf 128106595147973)) (lf 909415)) (node (node (lf 5435940873) (lf 12214362166) (lf 5435940873) (lf 5435940873)) (node (lf 64324987297813) (lf 7896017206044386557996) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 91270471270436) (lf 53331750395977) (lf 53331750395977)) (lf 16980549821)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 7822284277342989189172) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 7674674288259443916838) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 29140078370853) (lf 95667980976156) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 123158993305676) (lf 12819292335) (lf 12819292335)) (lf 15906709733) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 112160655638556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (lf 15638257863)) (node (node (lf 1006739467) (lf 1134999476013858856) (lf 1006739467) (lf 1006739467)) (node (lf 12684992653) (lf 7379481348182792060968) (lf 12684992653) (lf 12684992653)) (node (lf 1053954476615417994) (lf 101164599672846) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852564533)) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 7896161321232462676012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 134152767569976) (lf 64327135043605) (lf 64327135043605)) (lf 3457285)) (node (node (lf 1261038683667218440) (lf 7379517368183718068248) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516139) (lf 9298167918430513791028) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 108864805060676) (lf 15101304989) (lf 15101304989)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 10939990040) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 6715389548831227346974) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 8560036922513145774088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1049465172316979368)) (node (node (lf 112710479093899) (lf 918829992434565166) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745419407) (lf 105564391079976) (lf 11745419407) (lf 11745419407)) (node (lf 114912724033677) (lf 135249460641806) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418967) (lf 7527091332868290822190) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 130855843250256) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211543)) (node (node (lf 10478164998020038557708) (lf 117657945423896) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 23623114832) (lf 134155988795496) (lf 23623114832) (lf 23623114832)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 963859940924637212) (lf 9597689991) (lf 9597689991)) (node (lf 12416524453) (lf 7527082316872943042590) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 6789041407241773760524) (lf 44535120453701) (lf 44535120453701)) (lf 139104127590605)) (node (node (lf 385039) (lf 1008913530995081268) (lf 385039) (lf 385039)) (node (lf 3691421747) (lf 6715398563727063498796) (lf 3691421747) (lf 3691421747)) (node (lf 7449665551) (lf 91269531746326) (lf 7449665551) (lf 7449665551)) (lf 7852597305)) (node (node (lf 47832447049751) (lf 7895909108658213191704) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772715033) (lf 9298077843139431333934) (lf 31339772715033) (lf 31339772715033)) (node (lf 122609976533143) (lf 91270471270436) (lf 122609976533143) (lf 122609976533143)) (lf 3490079)) (node (node (lf 122058542669974) (lf 8264898035527627112476) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592311) (lf 9298077857433082495048) (lf 4362592311) (lf 4362592311)) (lf 1925283) (lf 3440993))) (node (node (node (lf 4899151881) (lf 900806791725080606) (lf 4899151881) (lf 4899151881)) (node (lf 15772016811) (lf 7896125284738862252062) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 7674674273965792755724) (lf 128106595147913) (lf 128106595147913)) (lf 16040935598)) (node (node (lf 1225023080049508360) (lf 918839882200670272) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93091568025196665124454420) (lf 7084369473998944649260) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 127554355527716) (lf 123709085556937) (lf 123709085556937)) (lf 210014640652350)) (node (node (lf 118208171532423) (lf 7895981166252251250712) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 7896107282434980642868) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 9076626837863919976486) (lf 1728715) (lf 1728715)) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 7527082315773431414812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9298167936022699835476) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 3375481)))) (node (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1114120) (lf 1613893) (lf 1613893)) (lf 16040911015)) (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 7084360464600666636328) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 129751902421006) (lf 44535388872717) (lf 44535388872717)) (lf 139104664576181)) (node (node (lf 83418980840614172431630340) (lf 954875276826345539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 117659287601196) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308434414017740820) (lf 1605700) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707)) (node (node (lf 101715094462601) (lf 7379562404179991855128) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 7896071254737473241142) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 135253084520516) (lf 16980353229) (lf 16980353229)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 1134990677303123992) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 6641611579735509680158) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 8560117987306438590472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726091)) (node (node (lf 112711552835717) (lf 13087653934) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 9298059825442386935848) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 91269397528596) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575)) (node (node (lf 117110136348821) (lf 14362001475) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1933420) (lf 1761367) (lf 1761367)) (lf 3424537)) (node (node (lf 120956816359564) (lf 6346391615862070296604) (lf 120956816359564) (lf 120956816359564)) (node (lf 8389107741) (lf 109964048269376) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 135256305746036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 98966650126366) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 90169349013516) (lf 44535120453641) (lf 44535120453641)) (lf 1135037413930598604)) (node (node (lf 783713206178758790) (lf 13087703092) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 7895990184446622285868) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050555918) (lf 134150485868566) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 206715971502136)) (node (node (lf 100615582834835) (lf 6420178589958019465240) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 8265105211006091182126) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 8560118002699601379364) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260709)) (node (node (lf 319523) (lf 7084324429206577840156) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 9298122893429356281928) (lf 4228309023) (lf 4228309023)) (lf 1876069) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 963857187447791646) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403964965) (lf 9298113863140357341214) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 108861046964236) (lf 128107132035209) (lf 128107132035209)) (lf 16443662547)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 100067101294636) (lf 134702591025331) (lf 134702591025331)) (node (lf 15034097864) (lf 108862791794726) (lf 15034097864) (lf 15034097864)) (lf 16980385985)) (node (node (lf 7895918115861830975622) (lf 7379481339386699038744) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 7822338320538517733428) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 135251071254566) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 125906229502117) (lf 7896026204447548293148) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 138553498501216) (lf 175926223028284) (lf 175926223028284)) (lf 16443547813) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p28194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a229c7fd0e7d093e20c85590c42114a073c5f3086d0126024804b009a011c02280e71932336c67f82b703ce3ac46958c890c4634bc36a8d0b049e0cb41134c899d6234ac0f38eb3045e342c19e86d51a5d039e024804b008e011420c8eb51912335c15b862501ce114c73885a91d6f0fc40eb4eb58096011c0228d031d6e3ad464e4eb7856e3272759c1e71d653ad673886250832039c0bc84529d67093c196822c8a5711cc31c45258a4a14ac2bc4eb183ce1864129822a9d5f17c431a4ead85c60ea26bfc6d51afd3aae16d83409d530ecc1ff4ea79b1236bc36a8db49d4b32dc751ccb30daa32a2750c5090af13a7e2fc84bb086d3a762fc84bb087d3a6e300804308751e663e887988ebb20143ae4e998c2e3a3a74bc10307513a5615a82af07513a4e05780b113c53a4605080e0889b10642264e8f8832113a746c4191d1939fe18085ff0d021aca38ec7590b6a1c743ef474f9cfe1d3a6ffc4db0e321d523d7cdff0f5d3a36312844e9d17188c1164e89820e05f2743c10102f93a1627b85bc9d07165c6e74e81879e100a3d5c7ab1cff205c3e94e7d827a04ac00f4e7b824e04dc00f4e798ba61ab2201c59d080539de2cc85349ceb10642294e73883218942294e7183ce18941174e6f8b2613dc26147f5902e1eaa399c7f10e651fbe3fa87ee9cdb19f43554e6b97fe19745904e698b26130a3bdc71d0ef51e5e40287969ccf18941164e658fa61efe40b87be9cc71d143ea47198e321eba3b5c80b0ed539866f487d49cbf1efc40b88068f8b1f743e247c38e2a1f0a72ec5a11cb70f140e14dd18f321f443b047eb8b3e131a3f0c5a11ba11dc63bc87fd0e8d1c7e0b381a889bf168c26f448f8f2e20143f441ed89ee13840f68499091d137e1e981c2891f2d3c06b83e50ce21bec40a881d0e3e1c643c388070ee21ebc26f84dd0ace123c3f08bbf05560e4c1ff47e1922a244437f8be5055a0aac308839304da1b9c37486910d1a193c2df87e10fd5387e34a83b90dcd1c6e30a86328c77170436441ed8e3607b437f84f70b260b1c206840b058a18ec6878abd06da283c70f89a89cb334f436b8d0e8c7718ec6a18b7b0d2a2f9231dc6391cb21ab42ed82051a7a18ec6874e598c7217fc69e863b19e22af458581ef16f518ee67a8241157918e631c85c10c75380e1b181ef19e11c6e0f686ff1c0613dc2dc85930e35395e2e685d30ce539362e085c30ce5244e6e588108eaf186c364471b97ca0efc4898e4d14e60f9c0e7874f0eae1c7c38d8807103e384c71e86f916f61af4725836f174d244e1df858f03ae076406d8e351226204438d874b036a02b41628b0a92270efc48b89131c2638f4345869316f62f6472b801f0212040429b4e57828210d429e4e5586a23862729c6f91ca337644034e4f903239266f48e3d876e38f20f6c7031c0613dc2dc859309c207b45df8a0f07ba37441e981c31616029c1d78e489c2f0d243b1c3a705811c2e05e81c28bc707a40f583a883db13dc0f68bbe848f1c2c1fe41ed8b2616e427b8e030e06178c6a186ef0dd613841d88e4f05a62af41ee83ff0f0e1e2c3c6871f0e2a1c643a788150e7e1da439686fb0df219ac35e8ba70ec60da413780a7054207b470b824701f6083406682c09c2f029c0758e17039e29ca727c4e105862c2c1d880ad07ba39261ff878d0e321cb43b1c0f9019a0764726470b9ba61bea2f1c3b105461a2c7218e451c92178c36b84011a1e0b4c3c7824f04c2095c38d8d03183e33d40ef86090096008410a87630e161d6c0f981f5015a0bbc3a581ae9c93392469e4e4d81aa29ca724c68b1c860b4c12982631c96351430a86330b8617142f786730de60e7c1d08e490581392e3698d0e9c931b1c364833f02f205ec2a980e11c8f124c2bc4e4584620b4a721c3d10cba1bca720c6d11a7938fe02b8091000a038271ec58f0d2a1b9a71dc7190e5a03e271cc7890e8b202c3a24e379c460fea397c71b0e5d38d606e81d88eef202c3bb4e33883610742bc4e3185ae0bd2717c5050a3938b6282854a9c571b9c086868b0a6d38a616d8e269bcf03546f34e2784de0f241d44e258b1e06ca711cde90f1138861e58e1f8262070270ec71f0f7e152a70dc1c3037e0f2c0a44e1985ae0c8a70bc1d71c1e053c4d4836b00ea06546878abd021a0dc40df8b7b0226283a70ac3790351384e2c786e69c2304e40d54e0f82ca075a706c5f10c65382e2fe843c9c0f1d6c702c8030ec5380e27b8e031c0e0fc45d383550cf23812704c0a701f119e66e984008cef19dc2e586789c0f0f5453980d5039e1d5c38d881f1c0b0f5437d86f90ce21af45a783ef174d380e5df83ed07d20fac5398ba701ca2d3c33880d50d7a3284652861b0cf10396072800d01cd380641083fb0f231c743c847738e3a1dca6ffc7f3103937f61f982ce9bf705a40d44df98df637de1558df5903a37ce3f987709be30fac381476f902e1dba6f7c101003d37b628485369bd707ec1344de9901620226f3c3db07fe37960e78de38f0e378640b874e9bbf207c6eec7dd0ead376e3938dd9902e20526ebc56709b91f8640187e09bab0ffc6e9c815102e1e1a6e8c0c11b9f0f3c0e14dcd87620ffc056878f036a372e38d874a9b9302b40da80f91b8f1d144058728880704cc0e0440188060e3c2004dc5811606aa6e1c4910981) (ReplayFast.packedGroup 6 0x202e2cb81be8c3f0ae430f822a8ffb1ccc00044518c4a11423f9ce331ed919ee1dd8dc88c37186c33d476d877a1db23f2cd7f1ae11f7672c8d428fb700c47bf47d180ae3dfa3e7c5ef1e791f3620b8e0a8f97040c77d470b8da2362a108c5a10e1507de0ee81f683eb07740fa41df83be0842222c411088908560ef82148427077c109479387e638d23acc7930eb11d363c9874c8e631e4c39847838fba1e0a3e4c7dd0fb51eee3ee87ba8f631f743d847418fba1d023cec7d10f3900be3f9802e8f4f1fcc3d3479f8fe61e7a396c7f30e591de63fe87788ed31ff43b4471790161c5a388c80b0e211e8e40587a28f0b205c3c2477d902e1df22dfc7e50b7d15ae3e7856a8f8f1f2c2b547858f8e15aa3c1c7cd0ad51c5e3e4856a87371e141cd47118f060e6a017c717005d000638880009e6b1bac2fb8f349f1f174c3304f8d8b2e3baa79dc0551e750c5e20c83169e1f079478741f38bd207ca66bc41b19ad336e20b8cda9d3f105c74f4e9d882e3a72073c41701cd09e60f482788457079c115422983ce08a224bc41b092d082e0f2820a84130794104420583ca0812103c1e5040d089e0f382268873105c21c443f882e10fa228c41908a10b960f582e48a271074289420383ca080a709c3bf1c2510ee20b843a886f105c21b433d80ca0cf2402c62110090a360f4828c9ce301a47384e9b882e3a6a721c59f1c853e2e1d383a506813e2600f85cf04553e1e284855a9f0b057400f4f8384a202427c0c30307513dfe130808c9efb017473a4f7b80b609440464f7985a2389c1694e2987de38a23a5c74b07361f743c24f4d80b609547a64325864a0ea27bbc5db0ba21b1a745c0571d153dd630d86c69ee701640c1800701193a2e046800501c50cf60f3833d1d150cbe0f3832f0c4608a2334c5a10cd13d360f38f4c9ee31f543dbc80b0f6d3dbe71c83f89edb3b242bc81090a2539ce0348e729e1b04142bc467b8cf61b1a296c52d1e193dae0ef82a50429109e2078426842f077c10b428d8c820a32117c06503ce0cf41174f478bee3d1a7b4c09d0af13d9e0318e749e9b188c7a64f658c461b1a7b1c63f0af13d562aa8f549ec3018c77348058832019c2ac8450889f106402e844e8fdb20143f64781902e1e041cd4f5f8cfa1b22733c4190c2e11dc227453d83ce399a29cc5390ade14f221ec41708793d762ce81be9eb717c47a74f598aee200e2ba855a8e6b200c39a4f5785620ea2771c1df1dc5193e31e864e897b12f425885789eab153c2bc428d85620a3404f82789ea705b40d44f518dd61c0a19dc33506760ea23f1c8050fc616fa7a7c6150c6908b60f3822c8c6f185c23785f30c6d3b8e3078ee29e9b0cbc1164f4b881e008c2134f498ac6197a7a3c67d0dd61aaa7a2c5570af13d0e3a287508ddb09dc1d4452f8a5e1bb43554f418cfa1b1a79fc6191e7b094c31a4f3b83be184410b4f39852e0a2c1d44f378aea130233dc5d30cf53cd633085638ba61aaa2b0c5610ae6158a746c0691d193cce284855e9c1719f42fe85dc8e4b105c705434780fa1f443924345868a0e8c1a34f3180621b3a797c6ab05be1aba796c007000605f23f8c00302fd112e20c844a8e731fc439c431780c6113a189c317073e0c4a795c6f91e53377c0e64f278b223c962d285bc9ccf01a47334f2382ce16a42af4f2189ee1ad278fc4790be618ca57acaf516e60ef45734af587660eb41d78af49e3b00c4046800d018d0616687818f198906060c2800f03013c6e78d8f1d19ee08fc6884f1d848609146784f1b984230641208c149e33303c61282ef18293c5e0f2803b04053c561b683691319386e08081428d6b16442de46af8d6a17143574669802a02dc70d46658cd2170c33244c989ee164c264476d8b1602c4759864b050e203c3f9876c9e27139c4d74f1184da0aaa787c60104153c3629385789e1702640614f098cfa1ab2783c67d0bfa1ab2782c39d1e07169c0ec4f018b2a1c0a77fc32b06520ea2659c3ef067d32a66598ca89dfb04040bf4cb399661b5c65a4a158162285277dc30302853be677c8dae83e70774013828103e53be66d986d71b113bde08081489deb04fc1884ef38132038a367c099018d1b2e36585cd0d9d3bb60958eec845f188c1174ef1882e16442c9843e9ddf206c3bfc7fd0efd3bb62ce81c09dd7169c2de4ee981320312773c09901c13b960f48271003d3b8e18e82169dc300442ee4dbf9b7e1b5c6c94edf85b60ea26c5c6d31b153b760208144902b205440b87b49db7003c00a80e09db3146440687b98ffa1ee276bc6130c693b561b5835b17412e6e1ad836b173520261ec83fa8e2720243898ed38faa16ca3fdc80d0db61c5638a87fa884b103c212479b90061e6a768c1dd03e53b3e02c808e9d9b0ee43724ecb8c2618ca764c67f0af13b1e137809f01bd3b1608081449d87075c1f986769d83059c065c5a903b5032606480050195383e1f88e0e860b0c142d94ebf87be05440e64ebd87c63aee06c81ce9d530f647544eb98d461a742ee4eb58d761bd2759c3bd0c961ba267fc5b5060b0ffc12ec7db0fba1e3a0a6c54b0f861d4a0a3c147000e053204ac1e5006a17fc182825d0411024e04a80030125336e02084388e1f1c8c386c0010e1e1c3266bc643092d326604e84ad018d093e033824e991316d437d873f9bb2)) (q (ReplayFast.packedGroup 6 0x69a8a1c19b011945062fd829f040d1f3e30c87cea27f11c404850b9852a42e2703ce071da144f601c80c2a277099431c51398062024289bc031018917862f0823d0c5944d62c783bf0dd13f5e0348fd6a24f163c89347fda05a377c75f411f8ffa047a899c6190c6939e673c8660a23700fc88d51318082386a897c04d088944b620b8419090944ae0a981ca816702cc0da51298bf217dc29951279c6e1ba2892c59d014215e2891c58320a1448626f803921a105de0b88177003d447e2c18716a23b142429a511b8616439a88cc4170836130288bc69f0d4a177288ad02d0e7e16ca889c07501f9440e13680d7220544461f885a902f2075a887c5cd0b821ac2886c4890906185c73a510b8b0643b2884c3f102ca074a883c5a902ce0752882c5a902ce075a881c3e50ce237e2880c3f102ea074a87fc4ed21fb160c87dd0ed1cc616d23a7c0d509da073c3a785b6a1f316dc07c87318e621f7a87bc07901f943d605e81c4a1e715dc2ba855ea1e3073c877c74f0b6543b61dd80ad036943ae31f8496a1a3168c8684f2f9e5e0c32874c80d0ef242f2873c5ff0415435e2d190d6a1cb04cc7ae50bb879642ea759c57f20c63aca871c219068943860f684faa0d705ac0d4503b8df240ec1af906aa1bf1aec71650dd8f82436e6f49044a1b3165c71050d78262434286ac6990b0a424a869c6bb0a0a12342c290370df143461e981c0a19f0fec866cdd30df1432e2c79024a0fb035483e42ab81a619c415547758efa1dd26fbc6711bee1bf2864c6230451431e2c08e1ea18b09b43b642ab87ce0aac6f9881d217d430e0308226a1831a5436d509fa13e203285fc3e70df542f61da81ef06c60be285dc131037942e62fd82068ee70aac3b984dca0d3043483450b7820a42d63418512a16712e427d50b18db640ec37c42058bf60812857ce51208d42b61cc82f2a15715f42d750a98bfe17ec37950a78b163aca852c3d308050a1e3b58777050d428e1ca82f4850f0a1c1cc82f4a1430fec3c388019bb241ca3bdc77b1001427e3dc851ca13b087c659509b8d7642661ee86f8a12f204c822454b8f8a152a84ac51d211b42343da50938a0a1aec28e88150df142466ec908f87ce41ca846c48d0f09394e1f386bb1ca64112845c4410ab542260fc830ca10f0b6c18850858bf210f2841c6b7029e0d12840c3b31c6e1b9a811c5870db6408c3734e239c461ba2777ce0120590c8e36083231dde1be283fc5971d06070401c80b50246007a83ec3df02ae1afc0e883230efe1d4a83dc5fd087541e62cb81c0a0ef143408547bd8e9a1ef283ac791100141ce35d86f8a0e30e0403f81a8a0df07e4187506d8a121572835c6990db541a63458310974b1aec35e8ba4a0cf3db4262506582720c42807c5c5201d418e40890618f9216ba82fc6bd207a40b282ec5871c3d416e2d38e0ea0b30f9c37c90579bbe073a3d6c6210895150e06c867109ba1eb43d987190e2e1d6440e81d10a861bf282ac6710df5414e35d8e52a0a3044c0d9504f8ce22a6a826c6fb0f5e1372825c5090a65412635e869307c21be47288e12a08f161c34986e6894f123425350458d26384a821c13f038141063258a22a07f3944373503d8db640ee38a881aa073394481650378f06207a81ac671169d1536221854ca067165c7cc50318d821be2817cdd9205b0f84815c6bd0df140a62b98532a04f4084252502587c21af47298e1e8ee71dcc3d950238e2a2032810c7a70e911f163e2881ea03f1884227501d8d6e1be280dc5ff0409406624b8578a02f1d1439e50158a6e14cc809c0411afd40462fb86ad201f174c32f500d807e080a805c14f0d6e0d0a804c67116a9401e2fa8204a00b165c72d50038b2e070a800c06708993ffe3968754864b0fbc19282c09ffb066c77e4ffb8bea3fe601a8206837700e40a581bb0af137be02f8dee8a431e143da85209fef040c1724ff58076081a7f9c40707513f8e3008fe29fe316a40ec46818d020b927f7c03f0bfe0c2c1044fed89ca26e27f5c03d0871155e2ab8e749fd31804021843e9fcf04142894fe58ba6170c3584fe3808610f27f0c4ab0af139660208e589d33019c74c4fdf8bda10927eec4910c8d3f6e16d83429fb308c431c4fd78c4a08aa39ac28907510c6e39a875a805700ac17581f480a7014c18d82169fab17fc1044fd385b60fbc1a14fd18ada157a7e7c5c1040d3f3609c8dec9f9717d41034fc98b2214d47e3c5730b793d162a88f449f8b18041044fc3806e11ec0484fc18c02081a7dfc293040d3ef601a82029f771d740fa4e6780ba399a7dcc49909f53ede01b847d01213ed609883cb0b4207027d9c3f106853ec62d987170fa93ebe16d830c9f5b188c1154fab84ee17727d4c6ef0d5d14c6298843e9f4f172c32f4fa5813609e26b3ce4d1dad184e3098fa29ac7324c67984d119e6358c02e8d669f4717bc31a4fa1881a0b4a6b3c4d31cea18746b34f9f806202327cec5910a693e6e2c984c09f07016c7c14f99878a07027cbc3ed03a53e561f881d29f2718547a04f9185c2042a7bfc5a1037d3db62ba85bc8c3f094402d861e9e7b169c0ea4efb812e1c3272cc5310e49395e02e844c9c6b124c0524e1787de385a705cc9301da317a6e4cd8b0bca00ac3f48797084d362e2f2862c9aff17e421d4d719cae3dd240bc3f11e05) (ReplayFast.packedGroup 6 0x7fe1ac836d1335054684b83c9080e054416d81ff24be3cfc93041ff85b60f241a0927f249607fc7638c191e7203ac63141ff982e07fc933415182a2083411490c92186089c8d7861900ca0c7a84bd09707da2b448fb8bb705b6301c8af51f7a20a0c6436586bd06b2346284bd1f7080e2edc54282db07920f9c946820d16c6034c75d8755075237cc9154f3fa12e3cfa8fbca8506322b445b180d3041e0d648fb528d87ce0b6c1a0927f1e571adc0a78f2a9923185464886c8a51702bc0d8528981aa4162943d2170e854a162ba80b501494a0e1df9156a5031aec82c4e25877e38920a6c50502993ca61f38f29217d2ece35d8bb2a4ff0b6c19f527d80ee065a903c3bf0b1e481a93dc1d700be076293cc08d1f3e00cc0de5277900e37648184ef39de6074a84bc3c9212d49d602c817ca4d71af482c41ff83fe3d3a8dcc031011d46462ce9190a12f07fc2f8830e980f0b6c603834303a63ac631180610455301e16d83c902ca05d49258eb0863f2edc8dc8c0723ee0c7c6524cd9877e38943a69096930b015c7794151976e49ac4c28a4b00ea0d5c0a88cd9183249ce7968059011949ae9358cfd06ae26e2938c5130af149be8ad8dc701e549b611a8cf0a4d7083c5db526987ce40c40ab8f288e6b1cd460bcc17047e08e46774c17982e08cc60a5267a4ce08ec11c8c20a4cf34141228c16a4cb0f948394c918b8a18d2645ce8b03a5301e6038c8b048a3242925c3c900b2492c0465263848233ba758ceb124c31cd478d525f87923dec925c1fd2495497602c81829d8f325c1d4805f1d8d496e0038182a4b3016c7d6525780b608b28cdd19b1025495603b8198a34f16748d35253876649461ee924f87fe1e1c6ec90549ce34324738822700ca1582926c0d522c9492e019830ca49349140c1524780ea3062922c2dd02020c32921c3b30dcd490635b9170a47f3dbc0d7523d86aa48ee20087871bb20f74815523982720c4a91bc373228948d61ee923386aa3bba918d1ed22ad48be7a19156a45b07ec1865229879248a2915c26b054d48a615086eb0625489e1d282a0a44b04d418652238762455a910c3b3243f0f74777521d807a14d290dc3b31bcd48663c392179bc2467290ac2750751484e0b5921188921582805d17120160732907c56f0aee131a906c3f31d81482e1b48400a41307ac8ed52078dd2244c8ad427384e60ea27c2c72f01f5058e0b18f84a40b015c04851d78182475a71dce3b0ea9480e0ae9076a40313ac22184daa3ff06ac0d380590121092603c862b049147f616e8e26a3f7163c1df91f50365479606e91e4a3f307f409a8312a0471a4c81151f7992e430c67e51f59226384a8f9c429223947c60ec8099236d47be3558310827704a409d801ea3db38e41ff51ad8b3246b277ac3cb1de947ae0bb81d6a3d3124c8db51e7874e0e8418751e581b6007a8f1c2df0d114786187831123bf00fc10351dd8e821e3a8edc2dd003d47662c5864b0162429c40787a7094d475e2d081c4a3ab450418a51d3827246a2821c5a10796410c10881c10f2619a48e8c129003d1cbe397878ea39f12442498278a39b09d416051c78382471c0e14fab8bc63eac1d451cb87b646728e4c0630909471e01c80c6a38b070c0e080390d9d470e8c791c19c7210028dfc0d5193546f616f83a8a317462c18a51bb8752178c13985dca373035c06a8a4aa36f075c0ec805f01c546d601e843ea36700540c151b18d0617727bec4891efa12028d7c05b044d46b621484c0a357027c13c51a9885214e28d3c13f03890bee17d82a0a2eb16748ba44a789ce129a8d2c0b101f1468e1398fdca343384c086868b0a71467e1ed81cea33b03540e7476d8766429c3b68813072e466e3c883fea3330fc41d44fbf80763efa8cbc3cb208546560ab81cca3271e448b35191879204fc06081c4a31f163c876518d86ce10028c5c3a705414626150826f05a13ece16d8fb2a30f04c41e581c4a30b0f2c0e051838162444a2f0c6090bc146062be851c8cd3001433451538bd6454a828c3b720a141be1e4906e81670eec059503187c240c28adc3bf22b544e602e91389fbf00b47ef45578c3a155a7fec0591ff9410e2ce90429b7f0fb47814d919b7e1b4436a8d90a2ff0f14201429f8bf60a7a340c3030d0114c62fe85309f83010c7e04ffb84be3fea228c06908a13c3e0218f0ea2f70f9c6f08dd922f545f61f69104a2f745c40e686b7029e157a856d0ad050502ce2c680b2a2f3160c1db85b31cc6448a8bbc1c32242031a8bac1c10386026473e5173827a07128b8c3e70df141a61df858f0e8a37a40d990691c2545be10c8cb2a2db0f7435d90cd22cd45ae2c490eca2af16348ab507f879e41fa8b4c5830b65459e1b58400829b05340e65165839e3ffc07d411f8796100a04bc097004a047a8b1c153039945862d9873f0df115ae24685850ad5457e0b283f1067d45761d99046a2b7163c0da51598b42070a8abc0af036912ee01a825921710a7e01d829f041512be25784bb0af145566ff81ca8d03040c340513988ea44e2298c0410a613d262fb8f48a2a70bbc0fa51518f2e452a8a7c0031d1d095e12b83109dc300b42f68ed0868f004c770402b8056063c1a38760805717b4015514d822e07d28a5c5e50849450601d9140a2931bac2068702a28f010c85c514582da))) (q (q (ReplayFast.packedGroup 6 0x4672985c3d1075139261db8e48a5ff166426392ff09894c262fe86b08c7b0edc31e89e0a60f005c00880de9feb3fd41d452b787320b5495b82a6a60b005400780e2a5ff10a427f52fd8b861ab25fbc69917ed1a1e343851105c90bce16b82f2848f0f7412352fba20a1b2a97ac5d10bae19ca829c3ad20a54bb61d883fea4630ec4918511b8762446a974c9e112264172971c35d1ede414226ec48d09ce137231ec11b0c794b663388b62a5930b841a142298b1e08a2563cac70f0d4afe6f0878720a70f7482947418e82207a959c5a902f23cca94bcd0d1a720bb4679528d89fa319a895c0d522554a1e0669058894f163425352678a0a146a0edc3f103b5489633e910f0d9147d610c8e16a32b4acc3a3511b87ba3926724878920a70d7c1fe502b85c245ba7fac50d0a160b927e2c39905d20a0a73cc4ff1a710c8e1f083229a3317dc73c4c31a2120594618915e98e317d41044bb3855e3e2a563cde114010ab61f3928685530ab41cb82a89523414c71e4a2d8be218d42e686ac845308a471e49e1876e162408d81b293370f7c8ca48338b821ab23b8c0431f891bb62f886ac8c9b015c071463d8ee20bd2114c8111b964142112c007001e02320ffc4750ab905460ff815106de1c1a0a8d1f50fda0544380822923ea08940ff45e993363442112d0d105b6168c449911b079a0fbc1d4827522ee04a437685e32242137c86b8e9524fe08942f48cf119fa08d495f8c18844b49fc16d83411066445c00f82250c2a0164933928d145908a60ff815104520dbc1b882d2845347d43f6864d02a247d438081ff05b618f42cf88930dd60b6c2cf88930d4e0f341f782290bc61bb41d48e9505620d0493f9301000e000c97f86c502fe07642ba84c5098e10b427f463d8e020f348fa81ff07de054416d82290c791fb616387068c9b1c040ff82db23ea0f3497183ef1d2a4ba2114d2251fe907fe383840d0e0247d4114864d079a435c0ff82c725da2b1a326c64d0e0d18f60a889e10c79193620691f50c9a07fc3f6815118c64bd4590464da3ea08a41f987ed02a244141be8b210d9619346318d19015a4b22326c70123ea08a41f991050d960b1c3f681511522193463886a70da631ba3f6c707081a47d43f681ff02a20b1c9608ac7a5b230620ffc2c703fd1fb68fa870104520fcc0a8910506fa0b1c36587ed0c9a34644ebc6bd17651936590864d13ad1fb6353813925fa4bda326cbb707c240ac40c874522d60d64563463d89fa4bec63345e989320f3437082a30606446c3758e95075233c46898cfd05620acc2f48c971a2a014431e860b042a1d943f6864ca42b4a5c3c34ff5a42a3fd263bcc77187603ac653425784ae0c5292dd22d24b6031a981c0030289224e1e692ab0de520ce419836d11254c0676292d4a5ff0f340059117227b0c4401f830e9feb44f47fa422984522a1297ed14106254bee2738beea45b003400180c6845303541145225a45a0ea20fdc1fb24494be61f381cc9523275c0568a90a5ef0f343538afd8b361bca548cafd06b22a42500c3e7039d275e4eb835914014bd60568a20a5e710d40a08e76a5db0fcc97652f18b32131c2bb853aa5df442415b915ea5db49e406e805903a50fe690c83f8a5d74b5401a830ca5d34a3454252e788aa3f7a972c5cd0c694b8e74a915ea5c3192c5f752df81fa134c07952dd84ea02dc71a52db87ae0fe2372c27f0dc94b664dc807515a11d4e2298752a5af1424557c4291ced25b62fb86608403080418946cd8c461b320ffc1ff155e0d6c4b65057a17e0f9c82b52d5861a4ab410352d380ae3b9a968c5090b3210a429952cf8b961982966c17502de007a965c3df233948b61d38275018600e491652c98d7a2802963c5991d41285600180e293c328544f080af16214b16002808ca58700148db52c19f3e00c400680c2a57f01647cf4a15815a285295ec67d0c761aaa3e2c7c50a8d4aee2888578a5730ebc1ff52b7841a0cfa77ac6a71de94ad63a992b388a606528e8d197079616847da82110cd247428facb63220647d28e8d1d123094ac6345810d1c5d3fd69568ff50619402e1f3900aa55f201c823500b9bc2376480552ad861a17fc188477387ca035c33884e7091a1dca8ccc2db23313aee9568eba980f301c94851a589ce4692956cddd07354aae18785fb23c14aa61de9046a54f029c72e41918ea6114c0c852a58aea1572951c0d320b14a866f0929f87ce467294ecfff01e54a6e0198144a533207c6ee9162a52f37648b85295841a0d02949c17924fd4a461ee83fea51f0db403a8198a4df376482ac3e520a949b602b808ca4c338e48b3525f87da0762925c5990981336608a8cd8a4570db40cb41db8b5205e40ed51f582a22c82387c70f00f93ac68fa918e986f02b49374c319d620d0a614cc311852090461b522981e2302a8fbd267183233f411e8d10a193139c06b80f8a02f405c0cc4c8b8b12322a84bc5a321a20c1c3794f3f8b46137c14d86f282a305443834ec78b120ec4645c1150365301e6f18eba933708dc67e4225a22e007c112817524fd1cd60b4909c82a30b2420682c502a10c7e2e785d50ce508a682c86bd176d054656890970e020f240a883ed04520c7c16d8c0707521cd467e828924da306218fc1ff183201d44dc42299916492c02c83a71f3e02340fe80332451) (ReplayFast.packedGroup 6 0x242624f849d240d130e20b8d1f121e1f543a28de90986456c89a85991211243e88c890f0b1e16ca9e2d119121e163c20b8d1f1da6145e3a28de91c4a145c7095119883a242c349841d0dc2171c2ec86ab1a85107620b841d0b22446429a939b8d1604348fd5119882e10749cd44c3882e10743a28de91c4a384c086868b0a75106e20d84172232130c32480a7240d4f0e23f8638a78317042e58662a77f1a9c3fd53bd878a45d297dd05b25f5450e69e8d3108ba34a283dc53520f614da5f0cad10c562f82893c3bf224d2e6e02c914289ab13543c2499f8bca119c7a549979736265c1aa899ea7770b1c33b4b3b8d762cea475c6bb11d54ee62e086c6a76f3f8c27b8fe884ab016c12a8090a76b17f46f653b3878a06f29d8c115232a322a832c3dd0b0241929d7c57d0b6533fe1ed8cfea75b0d5496d53ab8b4e0fb40eb53a98aaa1eb29d3c49109894e9602b808ea7470a4c7e053a199e233f411a8c1883ef00b40fb539f87ba43346c5539da0c24262994d32917294e6e2c88532a73308cc61953979632192c5f453958b4a41b2981c5990a6547ae0079302a3170fb48f54ded8b2237b2894c3c903f2462a17dc3c9074e0bea7b1d1291ec6197a9c9ce251e860732563cac7080141961d985b322c21f543ef8de90f22490c36983fc8ff70b6c1b990648dc71fec921449b8d26162c28290ab0fa61f543db8de90a321b8c24d8784a72309742db538f8c2e112a9c6c3ad06be42827eec6511fb94e2e32b86a30de54e262d68706a13f417434d909ea70f0edc0d9538587ca458279fc3d11e7d4a2e2c6928a83a30f7c0e84e0186f23802901c1272405454e0149152a2470edc891455780ce155a9c1c02119e542b61da90ac850f0ed4143454387ce150a81dc3dd20754de61d89378a703311c2318c4ea6ff0c3c72c830ca6fb0ef437348678b02160c433537b877606d27c4c1e71f114de67b781b4a6ef17f421f50f181a643c2489c913214d35ee0328efc987f168c868830b26e912fe25f8c3e867b0cf42ad4243848608d46bd4043808610e29abd355188e4d5c6275375879a1bca830d061103d4dce1d1839d061d4dc61ee8cfea6df16dc9b6c25d08014dae00a8007018d4da62518c66a6cf04140a253658b461bca9b1c09f07514d8600382dd025a4b528d3c3cb234d24262518908a6bf119c6cc535d827607029adc3b103694d569aa8d9b08b636929acd355188e4d5e22c8c48a6ab11842338d96a29715fc2be8b509b170ecc948448f9b16123c8a5535382da49fa74dce9b086e336c2fe8312a2ef168c26f809922ed199e736830e8ac717dc2b18666a6a317c42fa830ea69f17cc21e5097879a425a9a6cde325714d2e1ee919a9cc3398437347bb8f761e3a508c5830afe15f4508404380864d2a938c6bd13fd48262c1857d13a946ee1e691170de513062cf84c085bf0b7416f9270a36b0f2c9048311061e079409d4f2f8a6a14dc354843a9b8b0dfc09c8dc4937f02bc4df4d659d3635926bec5810b0615fc50c45e98bd233c26b9c139028202326b2c535061614ca6afc3c92375356635085369aaf368c6d7846118953556298830e98ab17e421b4c3f8bf246d261ac3c91e5d30be64b8d0d01da318a604cc09185e319c0758c1c985f03b40778c029857017401a80909813326c62a80f1181130a687781cc938f02c405689c692cf259c1aa8968847b30bc615823d046e090c6144c2b985e091411d8c28847b30ac11e8d54985f30bc61a8233047e30a261acd73046a30fa617cd5f1ab208e46174c2d9aca30b411b8243186930b6616823d1aad35966b28c4f046a35f29a5c3c9007a01048c5534985ba0494085406180be018493f48b581a622d29a3c5810afe2f1a9a2c3cb23b7178c8ed83a888d718ac23552ad8b9a1704355519b8766466c9214e37a2ba0ecc71b50f187c643c25f5c5810afe15f45f551ef862219f495691ee9f0b3e14200534395b20ef45a651b3801a46ca9a0c00f0006052a0e8c15703a138e60598e39257142861ee90a0a56b17642e386b08eeb1dd417a463d8d3218f28b1c153256a458a99fc50922f52fde0b4821f06892e5e78b900d03790cd619a8e949717100c358402b80562fdc5cb402b8d2a2e2a011c0230055037e98380df0bb94cf62fd820aa6774c7c1d45339817604bc0de531f866e4c7a962c057258a038299bc0311dd128560028a14a66b001400180e0a66700d404651b19c6646c42bc4347846633ca06fc3470032037a998c01701c14c7e08382e58d0a0b92989c0d7262546be8688123263e4422815c227235e01940d141bf8b4204bc0df4e0182be40aa6face0120610aa66fa82a8a65f05ac02b81a8a3d716a48f551d7879e475a5c1c7e1170545ce2ce83cf017645ca996c0651d11313611b8c4ca65716a4799532995a207bc5904f0fa036081478b8f0f201a4bc25c5c69317154c9e11f80fc832306440e6532587ee0b3a991c3ad05e94c863c392b8837f02f40df531fa242479298ec3ad07fd1ba61d986e8a6371adc36d53198d76314a8f4c57523d14c5e08b8e2ea62b09b41da8710a62719c426e529987ce4a648395311800a00540a4530f8b5615e20c7c18f1c5d4c36868912102913cae1f7821907ce45bc7958340a52b1d443aa87111be60b5494a82a6a5c32ffc9708b2087f30f6c1fc522fa45e)) (q (ReplayFast.packedGroup 6 0x2c8da4d5f8016357a754c00b23753a8e00591da9cfb002c9a2413b801604ea73dc00b2599058e00581629cc3002c8d7479b801647423ccc00b20851d8600591e48eb7002c7d54723801645d2390c00b20fd05de00581768c1b002c73d45dd8016445a2a0c00b1cf910960058ee4831f002c75c407d8016177200fc00b003d013674785cb092d008e026845b004617b430680210da61c8403e836503ea1d6c3b0879b0f3244bc7a584250a821614846818e8e43116c39187210f2e1e6c7a58425225e161428290949c6716048b085b3071e39826f1c587213d354601b84389a133eb41a182269937407c2ae4a9f8d5e3c1c29a496997322bcc3258b8492cb19c45b049458c2a1b1a487c03300b2066c04748f5801644840bb48f187b60ec42c191ed036923ae0e285350a6e00f42fe84b10875237e08a81b091af3aa46f18ebc917f0e9c1d0830c915722ac4b4835f12c922ae1b2836b153d225625f93090de51fc600387f0910b41546ef8ebc90db151469448678b0616cc431c7d31bb2426a41dc3b1275917661f8816506e63f6a2eac2db2015173e27686bb09ab14142be85af0fa637643df86f509aa151a2e3c0af2519135e34985872125002e00588d71289106e8c987de882f0dac9b6831f89da16da005c5ad00150c161ee830484bf0eb41ae83fc81d30ec420d400b8e0e002c20b88d7128a1f84487801d89fa34c2009cc9b1a6e135c693400b91ae25140058013082e218c00e8583270a445445f8e2911e1002e00588d7128a4fc443385b280330fa4896400b8026235c4a2801900161adc1f6801d01be23ac12f85a91c66167c48788aa81bf0dbc755401d91ae251441d886322f2237a00cc2c5082d004e20b82c500320c7c2e780130456007420685cf0baa17642e380df0c6a4d4c751401d8d6e45f49f988ea803303a420b82c50017105c00e8013001600641648f8881d303a443685cf0bb245f4363486d882e0b149a99059110903a620b82c501d222fa152cd091aa20a9465240e9882e0b2444a80e927e6450c68440e9882e0b1407448678fa637846ec8417058a4a7c82a886c909b4184816425f90ce4454426825f11e91cfe2d7873f1d6944b61b78fda915716dc3e98dd927dd106603a9164882f004c455800b063e023420b93cd225a4d6218fc01300320b1c071831f08324fd66a08d2909ae32729f9c37702ca0d1295ad2a10fa522ae45592b511ae1c0295ad17f078a105c005801909be168c86b80c709724ad437948ab882e138446b894527e222aa831d0631c3d3aee1f38eba9157218c2da87d50e8a442c45553f18b06218a9f7d02d11e14f1e0cf8560a11320443e493ae8e9f0f9c3a7504d819a43e2499c581122f13b42da4417882e24cc8448916926724cc20bc4170832120420b8419278e120a697c3e50ce2035c82640e980260064074831f083234bc6a884d719494fb606a92809ca3394485353eb87ba0dac9bc449f893e127463553e987b64ae29f3c3d907fd4da668e93691a6923ae35e88eaa7cb045494553df87b64bb2978c58327bd42268448419082e34749788d2699ff160c1d88cfea7c70b6c96a50179916045480b53e18f4e1f6212ec25d07f94f7e2d88e6322454f7634c8e2e8f7b27843de851ca7b70f4c0e253d587824f529ecc3cd06214f5e3499080a0fb0b5c1a8907c9c9f1aec7279170a7ab0b6c1b78310a7a70b6c1b783e9067d4f4626e87f50e854f3e60b93a0926f13cc2da48d791ae24da9e6c5cf0b8e18d22a1c48d09ce150a8a1c20f11e124de20c84172286120c49b93c78b8e173c1328634a78b16942ad4937926e245c20b841911ae12029a9c88501a622fa903c5a50ab93fc61f68ff0926f24dc20b9353278e4f141329206a7970fcc88253c98ada0702029c60b00a54f1e20c84171b2e11542e785c7278a368c23186331b494f1622a935991ae13fa9a9c00b002611540488936a40f481c6cc92f188b236ba903c45d08ae366a49bc4170832481c49b9354a40f105c20c84550b9e171c9ac8633189d46863498d4ca287245c46b8419126e450a88cc5bb0af1097e20b8d1f04be24dc88c84591a79446620c8d28a113106420b90891a361174690508988ae118c6955027822a331249bc4551267173c2e3863292430b6c1e490889227244c059490b86e64d4a467c92b2505145e0f081e30e21097e28b825f126d145e2ec86e104be171c355841d8d26350a12fc41d04be233a261c3f303ad128e16d836f20d1097e12f858f0b6a128c48584c3082e1f543a28de90a2e38948ad8e13226a0434053868b0c924bc449b44a3898624843ea87451bd2456c25191349243097c2c785b49217097c2c785b50986105c3ea851712162482495c0af204d130e12f84c312131b8438044c38986235e2dc85bb1c65233e2c786e10b8e176420b88d702a24ba470f86ad1266204429c8dcb0cbf043471244c3882e347212fc25f0985106e1ee83fc84bf13b427084170832120424181ad0dc2173c2e3801d0016176431a808b04ce097c20d815111ae1ab40a192e90a7224ca20dc4e1035a1b842ea85c7003a002c2ec8019083a051435583130836197c062890912424ba4467441b8b26106a484c9091255235e0a888d69257105c4958d238942348a495c41718c9243e272892a92171d146f491a11c49130e9e284c31215) (ReplayFast.packedGroup 6 0x47446128c230dd625b28e8c84101d6072c3a885d70b9247446518c9f0e2219841ea86f10bc547460089330923b00440f28017123933be0f282ed19e9233605390bb21ca137c67788cd11c21a6449c48cd814e439485d834b03ce07ac8af80b10022079400b91d1119a3dfc48ecc1501d6038464948cd919a1a6c48e4f7f83ce07ac2d08f7f0386066c1ce833ea3a30bb434988d099df029c85d85c90bb6137c87286b30bae079467c82810cc2353260bcc1719dd46ee1f48e0b878a178a677c5d103ce176c0f591bb22220fc47058cef23a1382e11881e7001200440f581e51c1546ee8dd823123a20ddc16951d1a3b610248e851db86de3912204c3e90812178a8e8c23107192ee61b9837711362ee444f4e0ba742457c0464c9587e23252677c1650d8e0d2264ac2310bc610241694c178462079c004801103d607941a58c17011a457c1188009002207940f38c170122029c00b8cef0462002400881e503ce305c048801704660904682847f1a0203b40708c9499df33bc11d8cf708fe33cc0708e0aa37708c405381e7001200440f280170bd24e84048847f01c230ba8dac88b015a2112411c823015a20a27e6c6a71f9946be10c8eaa9b7736343698dbaa32713f427f8479098d3fb62d68fed135d03ee07d87310b69462e3a1928a9c33003400180c487bf055c1a886bf07be38628b2c2db06e60c4288bc58d015e4de284fcf2103da11342218daa8ad312942b4851a980f0f6c6034fdd87e63c0a476d3d122ad09de13b8fdc804723b484f91170fbe1e440118d8b1741445e2b58bb711da245c2c0909ea1df054c61448ed80462e844768aff0ad62edc27683dd212b4e4495c48ed91da2cfc053856b176e008c5d087e1175a13f4276857f122e0b0c14987d90fbe2ac4679872d0f224c9c20048ed91da2eb42b58023212a2e82476c2a3004620263f082ce8ad7008c2b587028ee70fcc0054669891a139c39687a70e3203d425284db00da107c22084848ad7008c5d08809133a15ac334916d0b4a2ed22b5cbad00462e84476856b14ca3eec1f98773167d15ae24684e700462e84404899d07ba4a6487780d5233a2ed45b490590eaa1d642d291970d6e1c645d784db0ad61104281855a9013008c5d090d916d20eb4476835f21de29943818fbb07e62cfc7158808a1df008c8968ba097730eb41fc42038d32424a0c9c5f11cd9008e8778bb70b2e008c1e281c1021a064c53283e722fe2ebc37f8bb90b0e43645b4869b21262ed42d28203222e4592877c02322fe2ebc0c98a651e3f15f4703d0ef253d008e011830b8b2e168c380402380462edc276819314ca26740118bb7078a070408685b70fa61f5c6f084531d7a2cfc947918a80470f140e0899d0326299437f8bb925322ed42d28f2500462ebc8cb850916d245ec4038e1f0b1619a45d64023977214543498e071a860c2c18392bd255a33d46878d4506da1b5469e8f1f1c1a11cc68f847f1a52008c60f51558e6203ea0c9c8ed11ea2edc0c98b3f22aa45d693787d291eb0f142cb900322ea07020c9c8f503262ed247ac3ed078a23b42d48ff103ae036c7a588f504222ee45d691d9058a2bfa0c9c3c511da464c0c98bb70b2e4eac80190610381064e0c985cf175d464e0c98baf1b7e173c5db419387da0f14476859d08063bb46e981c1133a169c086813d176e45543e987d71bb2114c82a8b3f0ec23e5c0a7819300ea462e1638ab0a2ab0fb41e288ed275e2ebc6e985a922a9374e0ec927b0e451bd61ee836b20e6374c07444cb8996133c38b88190de945d69d590611b7d388e1d98e2307fd45963f08baca1eb0f4c2d1813d21e945565da91438d7644c63658d44a13f137c5dc4d698a6e44c42994799833247741fe4669933a165c2de84f7174e01dc3f08aff09c2440c59f866916d2080c6b4879914c935a62cb85bd09ee2e9c03b84e111da0fcc3c98f031f1203345d0835d1f091e661f3924c8cd3267403b88ed232e0f2c3cc866914ca3b9406a8c9d00ae307a101c2e70406381c4ce420385ce2ebc57f9103167e445c5d681bf213e2e8437f82c717721abc55882030d3607bc6b4509f837e440c59f909f016e137c8a1509fa13e450e5dc85870d364d2a84fc8ed21a2048c00f835f213e2994897c0d5158d445e2cb911721b22da42de848d225e2bfc1da91d917720f4c37f912109be100c5d08c99175e0f742bc835f0b0a140c1fd87850f0d44be86c8b6911da1c848978d2f167d44be84f8a65225a0b145d0512d875a4afc94f511789c216f284fc5a70f251dce5d683dd249e0e4c3b9509587ba2edc2bf84f3191319c46444e2ba4de1e1a397c72f01f9381e5b48baf1c0e2e8437f8bb90d5e1a6c6a14e0796d206241fb835d070e343a005c5a71e06002c0eb47bd8e8a37a47158e24853b162408d87bc829b054c0a64021804208d40258e07042d0a3e147829d0751423630a868500f9184e1328612a0ff021c040801ea0c3026401c800aa08707641ce81c29fb747048764fbb8b2a169c1e981c12006448478181d70132002a6e4c11306ba47040d74d3b805218b46e487e9022e3eea652c0630899309e69d8ca501de309a04bce25012e456a7d5c0d5091a139c8aa4def8b4a3e1a2fec03d097e10fc2fe86f28c7f18fc04e84968017002c6f74f8980164ef27a5c00b23153b96005935c9d73)))) (q (q (q (ReplayFast.packedGroup 6 0x39d400948238022005c0708c9d123a0ec41ff87871bb2134c37d47e78012005c06284b70b7915ae35e856a8fb73af40698e3a8f2f034c563475f833e157a399c5951dd51bc61b5835510591b8e1f8929286471a2c19146b386be0d54462466186e246ba304d055117517ae187939b0619179e35d939e8bc3164c77545438b0e1a4c371452f87ae4202204c6b50b2240a21fcd33f0f0d0cc61d88f6f1d8d0c8e0868dec85d71b6c83a840085d3168c9ed42cb88f614e2140c8db0d2a252213ec3c70bc5085e2c990668427053c19141df81a622ea090c5850a85012e1db92e28093035494e8a0080530f4c2f140279bb603f200dc01b18d2009c01480490d160024008801701863ae446d8009002e030c025812123760b3a090c6950ba217242ed81eb03ca0fbc163890306be33c43ad82ef03723302025c3d323760482024ccef0036002400b80490096030c634404b83ce00a40f583410b9200240f4801103d6005c73e83a907a63c22024c017001200a4008801b18de030c75c91bb1a2e012402583ef260e328c0ef835f116a21ca0efc86f01a622c2025c049002e00240088eb92376079467c8d1703ce07a40f5833f0752053c0dc8cc905d6226c46382e910dd012600b800900223ae48dd81e519f2345c0f381e903d60fc48af83a90372332417588c706d620aa014c027046217240f385db06320dc402482130d5a341c014911104c609846a58c250c12012c10b8e050fce079c68385d70ba217240088e750cc234b46a684610bc100a601385c90bb60dc410986ad0092005c18c801b06ea0de46348011059e0fbc07081e519f2002400b80c303d207ac1d481b9199200a415181e71a0e031c1188ca300a2098c13081df1a9630943b285e70f2e1d7441b914d01de34e413184b71a96267c69242138012005c00d802706ea31a410980c28093002400b801b004e0dd463480c30092084e1e9812192da178a024c02706e20de40248009002e006c1ba8c690186031c0d6834b046207a4109827d118e2384200878b08a604840dc82631dfe39046a241218d2623443458009002207948d488cb00ee49f40478c15181e00a48a980ff0ebe1ccc090427d86e20de4024868b06ea08c40f28319076a1a5434c8903127209f413182810bc606e41658f19197a33dc0c586d119aa0cc467d42cb8932079c0f882ef181e32fc663804b00ee182448c821708521d948a88cc285030fc41f78887180e230213ec37900221f6a109c89b0d2a22b2024c82b0d2a20f2013c01b03ce002400881e5002e084c44580490696009c0618c5f18c208d464a8c0310d22ee404640498092222a109c01b03d207ac1fc82130502223c1f483a9078e0f0413e428180360a041098c6307f217442e485db03d60fdc16583ef0eb614bc4228409079a225c8c787450f12362a297c1e518be172400481e90022176c00b84df1cfa22341ae82ed104e31bc87286b288130d7c44643f98502006c024c009002e01240f381e518be31841198c6285031024169427d911a225c2e485db0d5a1a5463742138012005c024c0c3004f46ec169401b982e009c0588049003646d444883c50595006e02488cd0092084c0e39307004e02b4058801b014e00240088281192e30bc07580d3183222dc424827d1efe023a140c04906ea0b3a13ec0ad016222dc42484f7014e137c70587048427012401380ad0162006c60b80a70022005c13e80e3050244448db8f030ada0fe4424821301ae325a1fcc0a709be396c3824281a20621aa13ec39d07e221048ac887880930fbc2eb85d103ce07a400880170092038433982c080930fbc01380b10036305c88880490bc60eac47f90a11279084e8da885706ea0dc4427938d109507ce05680a709be217a024c2c7236a0f1444840278036305c445802706e20dd444d889f075a01241fc8868809344449c688a2804f006c013889900920fc4434930701a6325a024c0270bc6102c167402783ca006c678802703ce33f460b888b0bae17442e485db03d60c6415183ef22de1d6c1a080490eca1d740f98ed11a2617ac68b86f10cc1012679d821303be342c3048049100a344423b8c188037305c2eb85d10b92176c0f5827d1116006c14083ef058e227c330835f11360f343ad428184fa0d2c0f381eb050221a488883f11eee0d02140c1e504fa226406981c7260e324c75e87510e8a4c9444f83e90bc60f1c1e283c1115a211c44d82eb1c49006e1a581e703d6006c6778340803709f41a5801b0ba2176c36386b703ce07ac8af886902da32cc9518898803709f4414834b014e1724004801b0bb607ac0f2828106ca226c1e0830d061e14bc086868b0386211c0a291fb25ee22b2140c82906d6227a13ec27d19de02b42eb85c903d207ac1d488230cc2079469f828119e9208e1e683d3078e212c411835d109d247606a88409123029c8da9159112123361f482ce84fb02b41a581e703d6457c466884104fa2474659834510921adc951491d815a079c0f5915f1082053c48e85e319df0fa44b6c3ef059d247605683c1109e0ba61ed934d039909f646680ad0696079c0f5915f03ca212c13e82e9033633d41758cc485d30ed4420834b03ce07ac0f28cb3260e2124069826d19260ba475d427d869606a446680ad109633bc0f3834b076a07ac8af85d7029e2474140827d05d2) (ReplayFast.packedGroup 6 0x41ca46dc7a10dc2263a38bc3dd0766105420987850e2e1e1c403881907fa1b9c369909890f7236c3e08548901f1aec60d851e8953203c3d384a890ab1d1494147a1984a30543d0894b10aa0efc4fa887a90ff163c2078415208a1a4c76c487b81e2169c35a893490ab2e2c43f858b0b0e2154421887b141a21f242ac88d0b4e1ad442a487f882a104c3c28783100e207c617838f181e2e2c42185971e4a41cc43f4c2f971630bc4218e1f208e21c48cb887c985f22342d386b5208e21523d0cc25182a2e2c48288750f423e3442847a1982a103c20a84130b1e1e143d08c5f11ee139c6174c5f9716178443a4c2f815e1292612c6ff1201306e2a38c178f7e1ed260acb8b09c213dc4808929081e104420988831b7e303c066858d015e12943d087f509b5303e44688609257103c20992230b1a24aa601c411082637fc0e74bb986d603a25cdc82f11f242944284b8b838e03c25bcc935027e2372290c40f082a104c2c386930a4128363f0899f0aea13dc8cb8429235a280e68c840893eb105420985870f0a4aba4cfc5931d09263e1fb870292db24d4099886092a70f6c1d8922e8eb31d648ce48538b1e162c4294949882a104c3e387190822104c06a84da927b103c20a86930b0e3b648ae40f1881e10446948d1f08da11c46988c1f01e203bc6348f61193924de49b88d0919b105420884130e2e233249cc41508221aec2a389378f86206c84749278d26161c28c48cd8f82233248ec5a920d9246603a83610331240e1e08ede8a472ecc160451f8a3e159429148ff81ae035452646a18d4201f247ac5b70e62444a473d2f70d4e4752175c36b05d5238616d93d8915b22b42b38d2e91bf229c731801291b7104c20a871691a31594466c6bb0a8d232e1d89290918f0eb4089923e918b194403e48c18d12307a45dc35506b60d444c6484b8b2a1bca24fc84b093d22de1198ee2916b169c43981d691631b8417386950d5e345a456c3e509da3222453c57f126d228e1e99176913f0ebc9b8489d82a22de244dcda70a8a33b244cc26f05811d8e1d18762912f024c9234895912a225c4a9811b134d225e0898117141922564fa898f022a2dd2004c00920c12246004907e8ee700243b9400b8012002a447c0091ba5223600488f4911700247c4488780123d2a2b5c0090ad522060048ea890f300248d8413b801204ea439c0091cf5058e004816290df0024730479b80121e6a3b0c0090ec11c8e004872282ef00240bb460d801218322eec0090bb9150600485408e43002439047cd80121f320c7c009031d01f6004807c803f002400f428f851e081a435c1ef215921a62b681d690bf0f946fc48578b2e3c92427c6bf1a89127e24f8c6490974da424f8d228bc737646f0884b0399176e35e8d448b930da49eb42818d7635120f2c4431835005e81f908e80230d4482f400980221c0c00885c90012176c00b81e507820f141e182810d5a217c06188a7015a31ba0f2c1e50bc5212e84191709093063460f433d8a7a0cf2423c59f0de50ce619c8333075121160338e7490834f240eb483d8dd63d22331c5d30cc520de04e84ad19ad20b627b924a90570f4c9b2482986ee1b2a413c0070006060a411c58911bd07ae0f5908c8fcf00cc5cd402980523eea06fc3e901bd1bc62c8904a8d670f349df468984ca4f0a31fc59f271507de2f681f68c1f008c50144b3896618fa304c6552345175e1ca92b68ba346cc92d404398aa010a2b5c3cb1dc90e461c88fc489830f946fb41fb86fe07ea1fac2e30d110c8627a8abc854b45fc383428787a6390c32e80c123ae3fbc8c4427d87b64ae4950878684bb16dc0f9d0910fa507a6286853483cf09742d9415f85c2057c65941e5880e0044381401b87620f6c67f83ff01da3792008c01b00221c1a0efc58307624dc2010c5831b99006e203827c80270edc8ab401183e6004c014801b00220fcc1f786f107aa130420040118022005c07185db002600842e8802907e21b242eb867503ce15ac15288ba804307cc00d883706d622040ef8ac6803707cc1fb801307a600a40f4801b07e63cfc167401b83e6004c1e981e9004200a41fb83f51e7e006a010c01300520fbc0f9801321b21acc1e9840300520f540f283ad00423bbc47341e5a4762312010c1f3002643642ed83d303d21654379864921a2137c0538403112a00a41ea8699075a436435985db0ba21b2408681e703ca345c6928d5319f2341c1fe81a1033a17b43078789184a337c1908287004107a62e485db21b22e2a07cc3cd233103861d88dc880274bd40088017002603840f381e901f20b041ea83eb11fe217c1d883ff09831e1c6f0919d110103e607c81f38dfe23fa07cc3dd10be0ec41ff87871bb21822009c5a70b2a16f4270801303d207ac37f84c101f20f4472183a910be0f5447f83b107fe1e243a29223124d03e637f82cf1fba0fcc06688ff0036178c1e683ab07ba0ffc3c6872d01f207cc359923b113913060f481eb03ca1bac37782a11bfa0ea2009c5950ba2172400481e9002207ac00b80a7018603141e886ff0026130427081ed09ee18cc747935507520f5447f80fd0e5a217c3c692ec8983002400b80c5018619742ca86ff07a2004c2de85750b721302009d2f50012005c06281e9002207ac25b87e70b4e16941d480e111fe0f5441180110ba2)) (q (ReplayFast.packedGroup 6 0x234c1d683dd07fe1e863c787178f920c7a28cc40f082a1462374c40f082a250486890a5021a24bc28cc57d0a3116c638c881d20a914862078ff127660264443803d1a3d12fe1d686990f760ff2254c5a91fe20fb426f90d1082300240eb41c590c2214425f8411038a12a4868840f082a043409987a5123e146628d87b71da512a625f8411038a103c20984f30afe20e426f41c58b621c5c3d085210b621f140218923008623f428c89310b3a0714254864b1d022292254c40f082612a437441c58086029c05881c5079e22923d0c5210b621f14021840f08264ecc053886512461e8427384a48f43010c8bf87a11261219638b85b08a4316c409881330086148438bc7c510d1148629089308b63010c2078415125a251c279857f0b620434099893b0e2e146a2d8c043128e15fc279840f082621942d887d50f46129405888af079e06f2432c043128e15fc279840f082620e60538864905f1f542d847c5808616042c589228f4b010c3e289310b0a248a290c52111a91e863d287b90f411f162be857f123d104625f84110f8a21ec41c81c7105e45fc3e2890507b6216e2768c62907320bc3e288391112100c0df90e5073e02dc90181630a9213b445688c290731f142c088cc905f1f1443d893b104b15f443447c58086251c0218fb511aa1484498917f105d15261f9876103a514862c388dc882312fc2a4917f0b423884868810d082223343e289390afa0f841f285208823010c20784111262235434c88cd11a2305c28f45498086152441745e38bc608641694549897e0624506882517351486474887d10de22e225fc83910c215240aa815310a212fc2908a0d029e23e443a88e507e2074c42d890510f71604434485b87a61c8c031885a90e31604389c7131c3d21a620a84131f6114860a781530a423e5c44148658b664f8425245218822104c06684ed0a4216da42dc4111a5115264288411082a15243e187d7063d216635d890690a715047ae48518086250a417ca0d11f9203e1e283ed111d12fe021882510b620bc02184bf128e161c021840f082a054442988d50f6a045c28d44bf8a2a103c20a84110b460f4c42181c109be043425f88470d16203a421c3d30b4617f417480410a6210fc2fc882a905f103c68f48258afa23323d5c3ed10d23e6238bcf710b5d14863d584da8a33010c49e88fc81e3045c47740438a42010c28c86ff01e21c5c07885210dfe010c417882510c920be0218589119903c60788520904b161c466471790b221fc4a040438a3224fc0218717105e209449c887c904b45fc8cb8843082a104435d87c50a8e0f9c3df882510e21fdc1b290c090871bfc4674717905e1c5c28c88591272210a417c717181e010e38b85190086105420888f911f6214435d85470f7e1fdc43d8875232e232447b83d507c200a4472890520b61a54417890786ca1b6a47bc0430a321f1447d487b8a32010c49c88fa8e2f010c480887b0e2e241c37f88f6920f163c46648f790f6233e2088889126e233238bc87b2756053c38b858f0dfe252a43dc519127d214e20a84130f091e862078415124d1e0e2698a008a331464290c043120114663c180f1835a165c7cc86ff021a03c448a894b0a3214844b688388f071e8442986ff09321e0c4a58861081e104c467485389ce1e862d280f1125224542c985bd09c2146441c917d11060f9c3d0478380861e0c37f88510b1a23da3c1c85310ca16344964717882a104443d404380861c5c3c188828e2f010c07885190e2e20e23ddc7bb0a3d23be34c851e917b01dc3cc48a98b4e2282021c0f10086241c45085a5141a2432450c59303da16f2191cde90e8a38941918e1290ef169479947c78c1a007c21a85348f5f1a9c721478389d6318238bc0f1122a13ac20985a71c1e23bc69788bd07e63f7488280cd127e48043d790308a33062428c444b889611342e080030875138e21d86f0808703c448a84e3008624ac43090a51151138e02180f11836138c1ee871709c21f1c2c5894910ee146441247179e4e03c45068c151219138e60d804307ba1c5c8728e81014e138c3c187c789c2318a3c1cf270f8a2502271c58b01e2103c20a84130f061f1c40887a7214e129427188a08e2f03c449a858b0e2d318e3d0888898c30f6c3d04c5fa20e059c7998509185f1574612c621062d306e2d3804301e23ee435a4935926a246a3b9c3cf1d0602d40e080bb0ee524d6495886491bb103c20a905d0d363b62454c8390a33103c2088077183e347c3998d2880871264078840f082a104c49a85850f0a1d0c3da85190d16306c43089e10166237445480431a3d306e2078585082a104c3c287b50a36043428c8597230a434446e869b129530562718d3098071a646a1492b89e224aa5c5c69506be162c840484f8632213a46dc5db0c1d1e8606a8c028e6700dc02e808e8bc33c0479240f18f42104c2f084e109ee03c4494892b10c21ccc4a5802907e634bc45e4733925621842d384131a5e476445e88a907e63f740eb8597079e3a0c00481c08bc32e2c4418b8b11b6178439988891f1a21922f0c5e101e120ee218911c8bc31ccc3d088db1076178449648f384c60984244483b815e163491187450f124fac41d883f20b623ca506c3dd0f890a7634c829c93eb043408b918511c5213e365884e8f8b105420886bb0f8a) (ReplayFast.packedGroup 6 0x1df45b08bb517260f943e248f1a0b6169c2c991b70142027c7fa857890ab0b242d3899f0b2636fc1f6837d10aa3844961920490ab0f0c1f691b70142027c16f83a890731fbc41c82fb0e0201241f68dbf20b64bec5b08bed176a431435e8b1f0592430c5678359041e10346bb483996c2215454147ef8e02012417d87ef1072287c8bf90d920661f844a382c7021a2e4c5f98b1f159e0ee487490469073287c38082fb0fde012441c859721b20f1447882c5238923c6163917f0d5e251c1628a0d01aa199465c840d12d22b3c1b18caa8fdf1c0417d8839143e1fbc0244839911a287a3f7d17f21b21abc86c917f128e039449c867712ca32ea17dc701009220e45e683b30fde0bec1ee88f085f7246c2c783b30b4e0fcc82d81d903ae4bec1ee80db02c635148cd8dcd1c460ffc34586490f121d149ad8e25014e0434493894705f624ea493c4350a71246e2c783dd129648c48cd8dcd12821a2c5878139079220fc8b28ba88fdf2f3402487011072246c49383dd0fde298c4e547ef8fc21fba493c3b30b4e0fcc82d81d903ae0f7406d8163037e27fa48dc94907ba25b486c89271d02246c4a3919a93ff48cc4ff4a6381aa37946c54a0d94ee476451d49f5963e47645f6496da436272a4a4cbed20b647644a483d713fe16fc57d4949943e43642df894915dd20e638080491072362c3c38de11bb225b449c8a0120aa29224b6d05b0d96351482a89309297163c918919b0d262f9a48dc5870b162f9a41ccb490e02012448d905b10722e7a4a4cb8b161d21ae1b1886a928f1a543498b88928715242b981231f21193e1e79338812f025c3274941a2362e0249fc0bd1cb924f62d08e5d037e3e6405b812302c6152249dc6bd15f524e606a80d7149124d634a8b9292631af459d492f877a217a38ec71d1d7924ae33b892a925b04bc05d93b29257259469b404980922ff2494c4e701aa247a47dc0d306d62b1a3f7c3dd11f61fbc95c48fb9b161e1c6f088fa8093263c02449279b161e1c6f088fb0eda4a7c53b48fba53e28ea478c3ff0fdf1e1c6f08773a33a2a0a2dfc5970ee5025e3f785be8087010c04b470f80861c3a000c043000116fe02185be8fc7010c3f1470d80861c32477d2612445095e16d825689470f3c4414049936e01245e6870111de287c49388fb150623c41e087fd176a128c41848fb8b4e23ec7908cd917e523ee6df80cd01ba4eac1f58bdd11e201dc47d8c37163d249e50f8701119a169c1f68dbf275646dc04f91b3120623c224fc49f26d123be50f88ef17da244c1628b1e91db035447648ef943e1c045b088551506169c1f68dbf275647c433b8965236e31b404f91b3015e240c47748559d7a1d4442a8bec921b371c07a4049921a2f343808a83119a401405382c7159e01d4024453388f214ca491ca011ffe03d248fce3b1401246e4428a6a922b12043108f7c921b1c044468bcc920f0f2c44149058b1e4142480c58107664dc247ec76125b923ee8fe8e29030523e63578d428b6316c4989472381ba1c8a47bce5d04223bb405b88730a9123c61148b928947287c2518bb491df08a45c048e989e62fb2472cb1f22062d82456c4ed1159238e1ed921904bd0c161d983048037006c47848dd881a33c2467c8cf16bd23566ec91710d6e378497c814f068a087c80582e10179234e58f90ff143d216e1b7885a919f221454048cd950622145b048c987ce3af4069826d20b21adc94a48c38d7a298a45ccdfd005122d615b8344915f0b6c977488f86b2083c4478d76914b0b6c618488fa186089c0328f96911300646bd80de910f0fcc7ee81d702ba1d82441c5972006070401c887f87e222d404c8f0290fb434400484de90f73bb42a44875a072411a434c36b066117ae1e481f905b617aa432c36b26dd21861ee83af249d217e844904690b70f0416d90691061214616d83711e5520fe1d9923482334be408c8a00850f0b0c14348398d96176a08cc0430d2a013c1148e3d23f6204407f81191b9605648ad8efb0e6d20c63a8881922e24be420ac6b7029e006217dd1f905f6389a209c42d2219010e42880430b061054209911f1da5209613a88728f8b1af472a47bb8a1e478a3d2c11306ca38c23c1c0a7021a0ba2208c3ed0b5210447f841b991d615e209ec1b9027a0714004872300c62472374c3ad2759178e95c85e30f0d148630a851b883618d228cc4b7108513a60b584df017b02dc05e801e883717c42f7882a881f100c1ce9104825743442d48509025604f40e2912502ee007c224891c838b16a4284859d03aa410c7b48176826709b442f404390a221ec0e2893f10a22184021813309521d3c441413390c2010c428813311120f9c42d41338b521484407810d0a3224ea021c04310a221840998905107e103c496857f10d1103e1ee840f1276106c086813f11c60eb412f835d0f0e1e2c3c782471bc2376422987c9213206542db86b7029e1e0c9958888883716848eb91f3115e246c2749094881f16844fa85188267010c428886102662404276840f0a2a16dc3ef879120a62de2207c5b7021a1f543db840f083620c2207c40f082a15f428d4133a1a22182021c851104a21840e288510f4a1ba4021893b11f204cc254887c82671d3c4284043a2fe04cc02147a590a20fdc43087a50087434402187048f4b043409881330a32))) (q (q (ReplayFast.packedGroup 6 0x4eba553c0bf12892a0e0b385a9185e3c8a540c0371afd25164a280b9003d29ae64e8a6381d631a2515c3db26391c3e1c388bb1a1d077602f8e86808f33cc0ee804727061c3a329c6531fca20aa4c5c0a1092d22ee4c588bb1455262e45d898a94b705ec0b9801e94771124242498b86d60d7c4c54a2b932a0d945b34a0d86b62a9a4ffc56f1fa127d62e08615087e12121a4c2db0691195632d865500f91f363e68484928b251400f49cb87ba097a4dacc710ee212124c1d1550b6d25b6223862f090124f605a893c8e6316dc39880fc809b01342bc47178e2e207a4a2c4251c6924f605d81769277052417449358d6e4a22493c0b5117305ac45c4739816a1ce2474c16b0aba01740d248dd85c24c2a469c4410ac1233e1e7856f0a22373c0e080bb0291076624b85d30b961b220b8c5a907e607640eb81710ec122e60b0801e916f0d6c82f484182c2048c0d34795803e22448354327816a02942b88dce8553018c00f429f8ce20aa482a427980921dcc37f810397f6040c02288d282071dcc1628102843f05a484e8bf705c61b1c289910f0f2a20aa022c0490ee6011413c917f0b46388472d86ff117224d41f4837710820b1c890829f21a2048c05388b7043e02f41938b91159a380c58e421f82d242745fb821f074e0b8c35b8f75250e0b02193c327124e16d43ec872d01fa01b456793cf1e36088428d48b7945628ec7018a5a908309e43b9893506ee0fa402485a31cb6448471088b9053e1bfc8688123014e011416688b7017a210245bc07f02d2086c19f834504d2198e171894486730ea43408ff71056171433142798672012486887730dfe09e445b89b5159a2c741b68151201a23745c848b7808a012486885a30ee6396c37f8279126a22dc1f5810d119e0c9c54189b7159e4a3c474873a92570d8c46ec1ef11b923a620688d4919f09e43b980490b46396c05385b70fb21cb44db9113159d22de0538a83136e2d845678075071109e63b982c70ee6012419c85a31cb6011445b80b7126a0fa41ba8279163e2a0c5c98b61076a232213cc37507d215ac481821b04f23e2c2e985cb0d8d22de022877300921bfc2d18e5b014e21061938a830fb62d8219cc84100921dcc3f085a31cb6011437f8327058a0ce4467484185921dca3cac4b3261d1746007800302910e2675e80d325390ce60538acf15061f6c47a8982864f23a45fd431da0161f4a14fd0e7053e20aa022c0490b461dcc1f691211cb60f1c45c8045036e0c7449e80b7017a058c83882cc863b1dcc4468389003901163b98045232e012489088b9064e0f1c31f820b0b46396c05b8f990a823bb4446838906720c721c4c4ed17f50c762068d0d12561d842a482c72202016403286cb184e4f3c680831d15590ce63b98045232e012489088b9064e0f1c31f820b0b46396c05b8f990a823bb41f6888d09fe12e425b882b0d3a040c3b085492202016403380650d961a042428d450eb618bc1c493cf0d09040e4b286771a81011602487730b46396c19380b7111a12647cc9121020605240a884ed1a6213fc25c84b708aa30fc02241038092168c3b98e5b1f320fb41e3800f0202040c7cb8f571de5011644685a31cb6029c0a8856b212e011468790f91a3e33d40668fdf1f2e44043ca80650d96381468188b71a890c9e45c80490b461dcc1f68e5b078e228c8e38f970136174419c83a912060c9c42082c71e3a2e5c9e78ace91731dcc3f082c510832d842d88bec8ee72f344208a8307b61dcc6f0878711724bb450f48b98e0e2f344208a8301aa24ec5634841979a2104383804907ba25b458f88b9075e287c056923d257221845da87870f1a2d841f8905b1bb21cb44db86fb2132372496f86b7172601d43308ace92db0f4472187e10d16287c1d8896d0d4e2e4c1af9053048e1e1c3c489651bb21ddc1f9826f21320ea43e282d520b64c8c08989b692db2fcc91e894b176a416c4db494b86d64704763494989ee10a424149398d321b7a45cc8410e0e01243f088b890831c1c0248bcd17da24e450f80af244616343a18de11bb20f749f587730df2210482d87c4872b0e5431e4939927624e48978a82928f0fc4014494187e600a249dc35f06d62e4c86c89b6927300a41f889358d961f146a244bf86ba045c25f49278afa15fc5f347398176007a0efc4ed03bd00060ac8739000100861ee80208d071a0c08485129237160c2bf8a12919b1964329807c9083255c91889ac8fdf1af45cf47c58d7a2ed23bec355222d1b3616b83510c791a1635e8aac86230cec34286cc812f19bc336809685f70fcc13783cf0c9e06dc2a4876102c64a140ec41b782ba048c42041b5876e06d2024cbfd036e0bec3be87ef0f8a012416383110816103446689351235233609c88cc86230c444a3891b9d622c7a478c5c51f1d0c46163804907820df418848118b2616e42bc431186221a2c70988111b96389408688cd83564bac16d88f0862323344088dcb1c4a0434843831111e30b740d381ab11cb01640c348cda08a2fca42ac037035520e670c8ee6836f012417d870127561df46df80db02c6416c3f783bf0b1e20e41628bb5163e40b405688190e8a37a40db904526fa04345f9868b124d20e64fa87c585f60b143bec8cd11ca012438082fb10724eac0a7905b1b7e0fb43f783c310aa23c44a38e13100e) (ReplayFast.packedGroup 6 0x258c97c908f205a45c40a789b7133a1adc43b801913661abc8d040ff935e0b14661404381fe010a3b6ca77135e268c4dd89b90eda25e461489630b7e330e2d88986985326ec90d89a29753053c43b4a77935e268c4ac8a1387ba48c21a7c34f123733ec82845658aca3872432c3e10d82152c2b29160882b4e2462d84151906330c43283ed09da16dc3eb845321a204342d186bb115a13545aa8be9232e4a3c61482c315852196661886490eb166c353889290cb285c8b487d31bb22194162926516a9105620a8cc3253229e220acba91986105453c8a170b0621d220accc30e2e246c53b8415142530a61e984df1146471c6a281d301364cea2a5d03102aa152a5d4c71700892e0640d87c31c5910561f3911522f245846148ba9082a2e0267dc113232933e60aa86c11c5933de1b8927e99df0dbc7d74ced80ea48aa66fc38f22ad17ee16d813f234e3bd41b885fa99af4e5c5fc48bf851222fa66ac27517992a9616d837103f20c34958906e904b20948cc439985862a92178c39905e1331e77b92c90291330e2d684f3003932fe770891903ed152e360854a91c3043435388e0939f1a2c843906f021a4a3c4e74c5b8e2e09e2520c38f20e5203e818880e93d340c493289e49307448477b90d090eb0f9c877480fa4ca290238bc5ad01621c1a382c5ad0e09171e03a89828a571c5c81640b18b8e02c41138865101e44442954865942e43fc58945c781621d3c53c41199c7a201c6f0811889cb0ef443a40b198b602c44f484e502e243fc8ec8959224226ea272c22712f102c6272886509da320c0588c5b09524e22058c2270b5a03242e380b12519171e11380c90b5a32fc2e389de997f089c4f48c5b0afe278c978884d15e62bfc65ec1db02f20afe48182bf27a5320e2d6870098ff21344e84c5b98fe316c4b14c7f8afe381a63eca3d0c962a1a63ac6eb1a71316e4538c5b271131ce10c826898b727a411387d90e5a4ad42798a3d230630be1638a2e979b0fbc76f4b3791560d8478a4a458eee0be2308d2bb003d179663f8c5b18e631d46418c7d0c22116411b85e48e971d2c87649e9a7122f344568b3713d2203c3a78a44966f2f344569115166e44447038a44901f16a4254880f17d52f362728bcd185e32f47598b64997b30bc1138ae0937f02c44df4be7877e2f9a473c8e7092d08063548141040132ee4bc90a713752f36272857f197616cc3e98de1115a23fc5e64cbba71212a411385b722ea32e64f790ff15c1239e32283a89077166c41d48c786ba231a2fdc3cd11cd0a3e2fd828e91d715dc47547a5876e1e92274c16109d1240e1f48902909f14fc427482d885220b2655c3332659322611382788e6711c43994c6180ae3e7a330c3ef0cc117962f28d3a91d715c44754ba386a631824f4c5830afe27a257bcba3214e2bda630c3b125b513661f286710dfa136435b908a986f04545b74c2f8afe0f94644417782ee07524b9d02d12e50ba6105803f00760ba229dc6a70a75309e30b855a971736446db4b5f806e10fa558c14719912a9e60b853501192a6e20d863294533c1c88e48c1984e1582401c3e91d591fae88a8ab0844f4e2416282268f9b0884617452ba22a2eb2263c69914fd089e9c4822722fa318461f8c370b5a1c04514917d01ca13f42638e43081a14ac0d481a708ea02047f785611f5a17a2295c4fd02da05ac0b08e71128a021c295422f8c1a06aa113cc3f18c230dc9c485ad081a101c54d822f01ca3a2c2d4927b2222089c2958700845f13f4203840d1fe22a9c33b87010c1223047eb822f0f9a016c7d685608f9b390c2b086231eb61f32117cfd70cba2d7c11780bf085a483c40187ea918313f4721852b08fe23042f4800300b249fc7ea4aa7881a1c0473884fd0cba14ac23d847508fe49cc2f48293241e4a943f5452b89fa167c721865d279e47dc149852b23263d6c7ac4a9b987e16b427e87e12712101c20684e1186e2a6c06680e5260a28542d491b701424b1c0a28983030a25ba460c47f266617a211ccd0f1a062e2c11c88c0898f167c721865d08e611e47ad92131eb215842638161154d32568878634955744545554c93831a339a638c4470c2a1582637c56d1e6d2a6e7f88a29953626f43f08a28953713b454d4a298afe1d3c51441b19e8606c2632c487090617cc76b43479a020d1c6864c63814243aa31dc5c50c7526f62c1874f13792aa68168aa898c316b427f8c3f89da34c261bc2c9271130be3628344984f143c3644c1b8a1214d460b808e84e309c40524535806e00cc29a4c1780b201748364c158b3623343798647031d303e8b8895e87eb143c1fa4bfd9d1a407c1a243f58d860fd254fca9f0a6d0b961d4868705ca157a11fc1ab0a62121211accf3047e30ec11a8d6e847f08fc9cc45e98bd22ff411d926297fb33dc1198d0497f700dc9bb4be7877227e25e6ca0114992ed60c28c1e973f22b45264b9b9a1e307c11c8d02972317047d34a9b945e1c7454d4b8b9a7a08ec68149b18b0215fc4d848cf8a12233a343c68707512e262c0857f16ad0c9e138832696f30f0c1448ff296cf166c7e64b61890200dc2434b5f82f605cc4a24b499e5a3b1259dc6210c2a121a58fc12d155d2c76284855b00ce3cca587c3b127cd2bee30b8560959f167c4404aad955a2782566c35f07ba079a556c7450faa)) (q (ReplayFast.packedGroup 6 0x44543e981fb1681043e6448ae2815302a486b837d0f1e0fa416d86b3063902a686b8b670312043c2d987d50e8a1f4c6f0853f044e0f9c88a916114024be435b804f029e00644f28b39116602a456b47ef949e1fbc52490d71382160c1be85b30fa61f546ec87bf0e8a1f1c40783d5071e1acc0d98a47021a437c9ea814f0d3e00647b2927e8fdf435c4e0822721fe28ca087c5830afa27aa054c3bb26f602a40d98025021d1ebe1b9816d0d8a0d143128560862b2cc4010831527110c763d78583063a16ca3d7c9eb063a4eba18ac315082a316c4af8fed04b90c5618a8a4d130e1ff459f83e905b60dbc80587d312662d922eac5810afa2d7218aca4d062a175411387af0f1e0fa416d836f12060b2445f91eb1dfa1b9668493d28bab253c59283e70fa61f546f08dd90e8a3afc37c92f90d6e053c00c89e522162b5a18ad197149a0c544c093af0fa6376460786bd0baa25f218ac315275e2d6a2eac36f03f50c563e98a4d1bc23afc18a836f167d0c566f08ebf167e07ee1f485d481772b645a6918f13cd01865a38b4d2686217a010c021115a0c54598806103f62d14279857f0dca089c3b9884d0b5e2cd43e987d506e637643a280bb20e6337c4f346e583f62d142798ad921fa1b944f341fb91c201861f6917d06fa0184452878e80c345f43c783c105b64664884806103f64c143f748e19f6a279c4708b4d077e160c87f8ad9191216cc42f87d50fb22d1c3a28de90f3e04e48ad8e13226a029c345864923a644a42768b43152a11ae03c844308d523867da89e70b0643fc88a8ad9166a390c1f882db06e617648af86a50d3e188c6af4315915a2cc457588ad062a10544c34315930e23843f08b250fa637643ea8c89078225c43d789cf062a0b6c1b7906916c9273e64489cf13e125c63ea87450fa637644f79073071e322c5ad48e195ee0f0456a8b250fa61f546ec8745148227bc2c1910b12e22b7c16d836f20e641a41c78ae311c206ca592d16913dd29063e987d51bb21d144f7910b15ba2b7c5208c8a95ef0f0411381c319712bae45680211695273e2c085b30fae114c1e088650d76279471982db06de273a56ac79b00c21e3a4b8d11515ad253e4a790ff12e120ce2e6883293b72bcc5c290a717312626496832702c63e5a4c2c3e509ad25de05780ad15d524c68818ae6914f3bdc2e88ef290c728549d24801930a3e5a3f7c09f003d1f8e4ac90ff12f11f167e593ce89ab1aec3f744cb8b06141426a84cb0a8d1ec63e487b11bae16ba372c131230a15b470790d71f6a42ec9a384ed0dca441c3b985af0fa61f546ec8de920622bdc5ce449b821a135a058c1c301611046279849a80c30fb41b780612201070e2d08f990822070a2a1c3550a851e3e36589311a890c568188b3e851f0c548438371051d1afe05989768c9b35142fdc6bb0f890086456802107ba193495c85fb15a91936456802107ee1e1c3c78dd90f92426c84c902d275e1dcc35b8b2525662cb2010c8ad0c9a00842fdcc8909da218c2db40218bf6435c01081df13b5008601084ed247a227c4f2857d0d6627aa2fdc1df0d7e17ec20b89708bf7105c276923d113e25f42be85fb13011936456864d1912219c45387e28d7f105c4a7464d8d7e00843f189891f6a20043264989a0ca105c4c448a787ba1aec8329161171215f48c88b5c90032e2418246bf95c6160435f47e3a0ca27c235fc30515c5150e35f85428f8f16cc40087d28dcb2854367464d95c60f7495c87890f1e1d143e4910b114e27c47da8b56817704c485d9185017602d42b6816303aa19340d142f385ae0ed43c486e50eee0bca3c0c5990f8d1b963c387890f0237a4372466d8cda19bc3f1439f873e042a6e3d3811895369e020843a9aff019c0bf4d7b82023b726bbcd09067d35be2a28194860f06a418381a49aa701940d4477b8ef624e2260c26d098135361b590a0829b0f9c35d814c92370d5435e891a9a7709b435d84c0824f0b8409390769237485407441778b5205da2b2c113032a159448d4d2fa7823e8a696c36f05b64d4431a91330c2a037a39dc3e721a915962b2873a9a4b1b2c4eb8d449a4712440c74d178d4e4b423ddc69f0f75043e08780009a2309dc11085dc85d30f4c2d190a905d1341e35d903d24c920ee00f860d107530c61f88c309a0b0f746fa4d018dd64aaa14ec125026a007a0f1c505053907860f081e30f0133fe0a787938d7638b472f9046891b1234338879299fb0f9c26b48538d76437471647938b0a1aec28290370df907468188ddf03a107f60fe801e8a83394483941718a1216442d387931fba036c0b88541243a214a40ad073102a499a494d005014e24a267dc5910a6d1ef61df87bc87430e8413a91c690c34cd49d240ff937203fc37f8860985319dc650486181fe30a44d183dd12f226bc4308e3912b121864bc8cfb130e21844d14cfb934625044b18cfb1bc2376497c8a01217e45c40a780cd0cd61adc35e899d23ea0b4a67dc3dd264225e2614cc29130e16c44d74cc3843a1772614c2c312de268c1ee89af241648c43c389591bc216fc8e58962979b1854140465987a219642f886f294ef0e345e6838a91bb09bc1f788dc931b25444d0811b131922ae244861709051db645583631e2903fe38089af0eda03fc33289bb12f232ec3258913100e25646f08dd9111a) (ReplayFast.packedGroup 6 0x1afc02241b781f6079c4519107008a434408681b701f64f2c26541e783ce152435fd17d0e09152607d84cb8b9e01120f3c0fb02ba079c022917d059d0e7e031932f0ac20d2c35b90ce83cf4344086815d036f00840d9c4ed023f15f408f415d837e06cc0ae88fd02c506ce1f9854903ae048c0db8573073d047e08f85ae8347383c0b28942823f3dc49ee40fb81f645f40f3811f03be1afa07dc4cb03ce047c35f8583000e43fc2768917162e2bb43e987d5076e37643a2903103662be4086816506ee44240d180cd00da03ea35fd0ff1609132e1fb84cb0ee51a964568adc8997219c0f342b391a6136a0f3ca1b023f079c1598aad00421afc3e3811f02ca442435286b704f24ebc73284ca8d7f001c8be86be823f001c08f90ff15dd047e00390ff023e2b923e3c0070d7f43fc57342b383be079e0f386bf000e0acc8be87c7047305941bb823922111f1e35f857d0b661f4c6ec905513d227b20f3c6bf07ba079a3e2c37921c51afe9e585cf04f11a961bb88b483cf00841d6857d06be079a159c9df2206279a13bc34d1a09080e1f2820284732854982814b034d04c609a80870355047e35e903110361f0c265400785ce001c08f410b9612277c9418b02800f001c2d687ec81530b6c8b7400783e6001c64183cd026202a45b38276815307cc64190d7015207cc64183cd0b561f4c6ec8007026240b487f860e815302a40f98c83079a16ac3e98de1000e04c408592cb13b9042e0f98c83079a001c0988583056502a60f9800719060f34098810b015208e42ecd0ff139908e608582388b57013c2d9413185b60dcc0984239a22a28da098c59f25d504964df89c71471001e7d0810b03e616b40d481ab024a04d40988701079a167c003816b0f8e08b42e0861923be3c6a098c1f30356384464183cd0b3e07cc09882388b3f0b6c39a8cd50539019673691e0800f061c00380650f8908e611c857d0fd508e64ea90ff151d001e78d91f700ca061c11680071f9d08864e8835513a5042e1f981f304720b6c0b285d906e61cd46598221220a383c884857301b60a740d1810b0a9200d47a083128b030c247c0423984720fcc0f991050ad7450c3b9423983e60df445781f322fa09da0f9c1f305ce047c2d682c50e0d088e140804883e7088c11c8415136216cc3ea8de903e508e69c483cd04461c5c11c82e7023e0b1c2b582db06de21d4481841104ea1fc498080c709bd15ae3508c5a868f1a8436585db1331043e38b810f0d7e255a18ec50d163d0c5629e87ef24ad0ace88a8afe844716b438082230e0e0b9c08f82c7081a21d416d82770b5a1c0435382e7023e1c1c1638d1709fe13b431c8ef8844716b4383831506de0b6c11c82230b5a16ac1e082e7023e1c041638d0108221fc498082b309da39742568d30862b088c13bc6a104f1088e173811f058e08e42d68701081a167c11180cd056e0af499a827724da20ac9e784ed0d4a16dc3ea8745063a4a9c87c42238b5a1c042cf840d05ce047c1638239062a4b7472e856b014e088c352834684470fac1e082b9055e088c2c04347868e01b42768730868f13b41a347c78f8a47da1a3c5b717361f4c6f08a2f00463afc3e343158b5a1c042cf840d05ce047c16382390d4a13b41a38315101e0ae47bd827710563c6c3e78619110120ae85c82070b822202407c3eb07822e6c112814525aa0e9c1608d671c9a081c2f446a58b3e0b1c16d88930d4a1a7c40782b91a21203e16d83eb0782037c362875a868f000c2768f2d062a0d1c3fdc53d045a1fbe3118560862b16dc3e98de1062a1f1a1a3cb9b006a0d1c34485e88b0346f413b85808f8f4a7c4ae43158b6e398c4de83148f37117c6d246a18a7e450a29dcce70a8a368a126c24d061d023602d808c88230b6c1e08e9527a50afe317863100f9080689e82010d410ace2d187f3105508e611c85ad09da007211cc5ad0e0e16b4173811f07e60f0420882b301b6037415f82b1081a0b141638ea303ae1e6c2b9856d0e0208e40a084350a7508e6173811f09da34c42db82390faa1d1418e4411882214fc173811f07e60acc06d80dd05620f047518903104d0ace173811f058e0aca38ecd9f0a8a338a159cc3f081a3e5c208853f0b5a0b9c08f84ff058a1c7448182b31766093c9fa471d993a3dcc38e879b1cba019c25b84851ace4fd238ecf73183e46cc41380c314c5104662d82790b5a10443804315862a31fa208c411187d1606567865700f910462088ff1271110462d684ff1a2e4e2464484e1078202c4173811f0b6e1f543a28cbd058e0c742068239856e08e21dec8c10ab90c769048c7f12de0c5618a811515550c5663f81b30776445454543058a124bca0fdc5810b06256a0f9ccbb135d073e35d92a28087010c0e6411f915a006a087c415135902ee27a871c8153160c2be89c8809f160c2be8a1a80372cc401080a9149a160400d8c8903e616ca00dc3150152006c027917f1971018602181ce809f2b841de885f16b5006e0548581060a008418a80a9021e1b842c085b30fa61f546f087451bd2013c4f38e13208a1a2c5a380bb07921fec00d404f823e04c43708061168e475c64484111689010e02780430365006e644899b13ca006c59a410f8b020c1452140a9862a00849c487ef01520f9c0fd89f10b0643fc3e3810e83f70df4710857b0b66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d43ec872d0e02382426f4239800232241c8917d00420b9c11c914287ab282446f8bc4873f26dc888899c816345f4058439b87da16841e28e5d1f32084445343918e9e2e7a0fec3c906e6335408f82db1f5e1cd40fe434f8fc2000219dc717044e000219cc00713f243fc579432199120002055c0ab0ec50c460a98aa322561d4c67642f18c320d12159c6bb24e109b6136874a854b01640bf428386ca159210ec98d03e230da10dc44d2002018c0e941f18226045c503415582aa0d3a0f3d3af0afa1a647b89316839319c452641c396e2246c5b441598d761a1208fc3730b3d04761b2893882330f0469641118b52317a058c3c5016103761e281c28037006c59740d1831207ca067c1890829032e29f909e81770f4460a40ab874e0c42039c62113e9013e2149387036a04340538073235217dc06e40018002160c065804f1c0e28f204cd0cb023100060279389000245fc4f1404fa1fe013a039d1a9155e142c356404f809e4e24000917f09da097406a929f143e41646f086bd0fa6183c0b681e6809f4e24000917f01961762023c8911bf6007a008cdbb1a9d00060008b191e3e032c51e80018b5a1c04276804f008e00449c484df014e001c17480010fb62d6c163892b1591013e00080071719011e00080cb14f9004606580010022013c703402f971e07bc5654011a1fe2722000c92f0002001c3578c0317310006000857d2712032c003802f05d2434489084df021a048c0538047076a004434c93af0faa1f243b587b727ba011467a8d431e6a34fc13f840d1a1e1e541a883910132008c1cd8c9d02da072466e4011814e15f434c801100460ddc03984f314f202dc3ca80450a0a4f7435d87b51bb21efc75a84cf0a8d01ce34c811f215601143ea816d0ed61ddc0d4886b011628ba023c57d1c0e297a017c57d0196001c0178e07155a2732017d0ff13f1000664180cb00024e24017800705d2137c868810d0afa29cc87893af0fa61f543bb87b716f61a6408890bd008e01cc1904047a1e2011c039c2c7169d011e6ec8de1014e06242d68a9715520fac500837711aa1cc40678501008d000600380010d5e13d42d680730d3239e2039c4f50afa16bc3ea8de92552001c5cc4001a71200bc003807309ea15f42d787d90e5a1f543db87d31bc202ec868810d09be029c0c480ab076a1a6471781110a3e108c1f3884d14024be40f08000815713d487b801b058e2a8a039d389005e4344086800705d213d42be80cb14be16bc3ea80730f6e4f7402240738afa434408684df014e08741418a7921a2048c26f84f5017a13a44268a2f070201fc011821b04d20d1430a8a9a805f00bc0038b7b155a283a017c57d09ea43ec9c480cb0312001c15280bb0b5e1f4c3ea87d91bc21edc15983b505e214fc1f38a0125f2145c06780d113de044442681590e6e0b1c38689d903e204740398423015600ba178c4f50afa16bc3e98dd921f6423c50f42b389ea43ec4fc42a58afa13d487d89cc8003033c068800082231a64283811123010a3619d82c085071a641b1862b0ef642f213bc16d1c2909261788282843b15fc2778421105e1e8c3db856883d7144c98741e787ce0354276919d122e41643aa85670d6e1c6415941bf83de0d8c12441b786f231ca0c7cde10f0e1ba20b1d38d0ee5049e1d68acc82173c340a540fba4162af206ed20f1ced036e2cc857909261e02065c0dd01b603ec06e87730b52059c799840f0196049c2768d7d0d6e001c2da939d0faa1d146f4810b037e43f486381b6824f03ec06e8773024e032e06e80cb01b745f413c40cb81f6037400385ad0ee6441c06d80cb0a1216a40b3855d1506018c07192d10926026468c92fe81b714242d481670aba0fcc7608a8300c6036c0b140cb8a1216a40b3855d1e6618849638491031e4b449818a83095e032c1ce8846824f16a40b38f330a1215742cd8f5503ce076c0938a8300c6028441d41e78b52059c79985090aba166c7aa86210d92174c24b80a1220d06fe27681bf16da47645b941bf913e24042bf8b86836f227c50540dd81f616b415280dd019216b427e84ed036e43f463380af162506de06e84ed0b5a13f40648a171d26320206ec0fb01ba45fc0ae82ce81bb4e241f680fb000e16b435081651c1e44241bb857501ba0b340108a151e164bfc99e8701051a0f1c32b865107523ab403e86eb043a0d140f58269011613fc2769296834718847b340dd82ca383c88481270ae6037406d878082c7183455740fb836e058c0f381b70346058c07d8add16a247645ae40fb82c603ec00390d12242137c45183d3018e442404d81bf07da0ce20dfc0fb036e068c0b188a32212441c0228021037e079e2d89103161906fe0f38b4682c70e7c07d81bf034600840db84ed04ee397405b81631f2e03342658b5d0baa418a13bc27709da1a9445685d5113d0e7e07d81bf034600840db90d109be048c05b80bd02c61524022917d220e44141ea8277075a0e7a2a4c021271a13b413b8f97019a2d6c265d0550ce21ec440f4277968e440c58241e7875a09dc4568b38834706dc07d800702ba079c5f584cb0e2606dc07d815d000e079c5f593cb008a13b435d884d0b5e2ec43e981650346376409790990f562f2a265caed16fe47645c741e782ba0fcc86885a310de0f4c8e38275067106de07d81b70b9e) (ReplayFast.packedGroup 6 0x442470780cd0ada388435d83e5024f19c437e881d1be61c64788931317062bc2090c017021e00040e78a5c821f00040a840d18002043a00bc01701a222343818809002e223416790d10246137c85285970a7e169c1738653016a125c08ec5790a2619fc79f410f8b622eaa068c001002e14fc38087071a4a137c0b283770845005e9c68016816300044eb40178162034400b811d148645fc819810f148d047600b80d1016204748bf9033021a33f45ad411d802e034405882cf1d0204745a3401781a202c400b812122fe40cc086898514f90486536801781a204848bf80d30162005c0938d3b1631005e8bf83b90fc2049c5f486950b16005a093c10f2065048606880b1059e0f8c2cb83cf1d02070408684d7179104762cb83cf0382043e08680ba81a3242405840bb8a0a378a058d38d0176034437f8b650176034437f8a8701a60f9405d80b101a21bfc3f0908f1032206c40e881f0efe37cc6ee83df0396053c0118b2307d20ddc2eb931481a300045b18001039e2a12058c0bb22fe02c4819810d0dfe03445ae8a4f0e762d5a068c0bb01621bfc819810d22fe0f940688a7b21aa29fa068c0d3017602c437f859722fe0f1406891c517f20b9c357869919690346819810d22fe2fe41f286992126341c2c2836305922b12058c00101762ffc000917f21a204340588b5314961cec5ac40b1a1a2043400080cf01622fba067c00117e902ee40480bb14de2d340678e81059d033e5e38121179502ee85290d1021a013c5338a69148602c62c28202809f0f9c5e290d51791008616d83c306ee2de47d7401d8ce22d2a003c8590fee1fe46ec877721461be2000c001000e02ec9c4400180424e24162800101620ce2000c0cf0002007402785830e26160c01085b30faa1d1489181b5015a0b144bd404f90e202c40678a22803b06cc000c001003a077c2c185b30faa1d148918de9019e387c4d2401d8002033c058801d024e0a340fd401d8162033c068400186424e34438810f003a033c46f832122d21f643cf87d50e8a160c0008021178e013c5e082c309ea11ac55c410f819e0c849c680b101a321c450540cf819e4e24068810f0b0616cc3e987d51bb21d1489190ff017625ca087c52b0c1d034600082270d960a0419040cf819e4e2406885830b661f543a29123016202ec3f140d1803a4e24058802101760344087811d143e076c27680cd0b8e0b1c4ec411d81621d3c4e6410f878e166c058885d13c60ed41b286bb063e1f4c3ea87d703e637643b584530e2a1a2c347869720e63ad436e86f30cda0e5c33786490fd208e4177828481a3033c0588958803b034400e8c890642160c2d987d50e8a448c4f090ff12e9007606883210162043c2be89550b561f543eb87b708a61c5400e410f81a216cc3ea87d70f6e114c38a810f003b02c400e84991436045c48c8365023a1a64078925503321b6c3028071091d043e6448321021d03469c680cf01a245e40f189a121fe02ec4ba40d1819e034405d80b1028e02c450d810f022e3312087c0b10fc50346058895103ce281a067c02104124e2200ec0b1142216cc3ea8745019e4e3400e40cf819e02c41908c89021d007606881b3019e16b4789801c8367082401040d187aa02c60588417036502c619d825d036603440e9804501622dc20e9c1d3067609740d980d1019e0084432839103de13b472e80a711ea0b1c54e41d383a60f7417187df0f224ae40d9918d04ba034457983f704ba06cc06880cf00420a1c832839883a706cc068833b00420fcc06785a103120e441e28f9909da397410880a71dee41340e943918366034412e8b70867713b42db81b301a2097495a8a5e85c709740d980d1275e2e32146c7a113950976438825d0a56008a12ec02104ba06cc067938903de1d3c54384ed185e16dc3eb8453036623d43c1891884bb4e241e2802107d606cc06785a101a2062412e8f990422052477b833b1f2d09763a78021271206cc53e8117275e1f5c2298919185d08e61b29255123218b20f9c6bb0db61fdc3ff8dd90f7e1f2475a85b30b6e133c46841ef878a23da0d9cc8305c608e414689a3036608e44ce902d103e3774965839112c506ce11c81f313260f4c2d1802103de258c7cc80b11cba44840868045016e06cc439887b136507be11c802105f625e40f98993058e25bc0f7836309da08e40f9899300420bec4bc83b505d216b412e8cf3008a0e6c27f92d125ae4a7c345810d148a1d421cdc2391e3e26ca1c8c0b1068d0cee1588e96851b0cec02282391e260f4c2d1802107220fbc4d789a30d7615fc39f82c50cd60e84451828d1a890e4619d8239068d0d3e19b828085f70b1414342398e9e08e4171c3f7271108e6010800105f60b145364209858a000205dc2c500430e4401088ad0176082427692f113dd082627680bb019e0e4401082e7041206241cd83c51dda168472d80bd016222b43c79101019a029c87c4209817622b41c8802109da16dc3ef879113962d2a05dc8ad01760c844c340bb915a261c1a793890472320c1c8800107860b2433b853f115a008417385ad0f1e383c0b28377221230c42ba8a15074e0b8c05d85c1041213b420a865d25fe108e40081a8882b13f47748d0d19e60a841768c7484734e2411c834fa71222b44c38391115a16b4000917f069e2624276914b019a)) (q (ReplayFast.packedGroup 6 0xfb436586bb24f640c440c8de900022e5437f80cb170a276c2d882c5166107ee101811103f5080e0008b9520b62da41eb85911dd613dc3be8b8483f7000413c8b9520b6213c5b441ef86462e320e1cb7107b6070c0f7834b06d20dac551899300fe27e41d88c0716620b0c2f18af2838700045ca8b6903861ff44fc81bd132507be0008b7107b62e5420087871bc237640e69099211e053c35b8b9310ee07bc4c981f386d644ba0f7cb8d16e20f9c03f89f9076216246038dcd16622bcc1618aa306d244ba0f5c63b0e35079e9568e0c83bf04e4353853683a7090411d8d5a839f36046b582331b29072e02b91c8837b165c710807e836f16944cf41b58b4e3c0c892800a82d3028429640d18002034459e41658b2e46120a8c86d1a89049e0938a590d262982093c695098d01fe03f8702817b05745c5407fa1a2049c26f804f0246054405e807f05a50576345870b1b2236e20a8c017008a1c1c093859702a213ec7924151809e022c1694127802e011438385a50b2e3c9402784df224232642bc850f214a0f4c0d6812708361ac442584b91a5e4f0413b8164824f049c38383d302a2212c26f8597002e01148598f2482a31c1c0a890a509be165c00b80450b4a3c940279121193215e428781ad221e05740b2c6c911b5049e38390a5002e01142cb8f25009e137c8908c9902a206b40938f5511b605761bc82d282a31c1c2cb8017008a3c940d4815109d213ea0a8c4df224243440918795013a42942d181a91e8a049e24385190909047625b8fea80d7371c0358daf08ca366a035c46926bd013e03982c500e624b43f08017008a45f402785971e4a1c840b5907109f6005c022816b001e0034909844901021e54072806a809f1c04000804f024e04740398017008a45fc329852117c205449128f3e82a30004362867502b9013e093811d00e624b43f08017008a45fc027863b087e1c0486884df0a42048c05a8739112228ea027c92d06ee21043ca804f0e01049e1648072823b01cc4968017008a45f408e812302a20004039816522fe1abc0158017008a484c164812682cb00040398017008a137c86881230e72484c1648be10c724b6433b8d4882bb4b646a44151803e0394193412780022f8431c8d4a823b193c1e781c1037a249c4ff406b865e01aa05dcb430b622eea039c703002e01143838721079e165c32787e108063a0c79285a50bfa194c0068017008a13ec24b9213089202040398485083621e2027c0b509bd005e00b8023a1b2043a00bc1270046005c4468a5f0dfe40cc086917f17320f9c0a84017809e047405d80230fc22bd400b815d1bce297a05dc11d024e013c3f0801702ba008c85284df05d202ec51a83af21420d541b48a5102ca289a05dc04f0fc20474174812709be4294011853f0d76423c6a288210d961e440b293e924162a22027c04f023a1c0c0118127002e250485290d1021a02ea08ec02316e102ee05d83db171a434c5c240bb94ae296452a83dd0842161440a404f8e06013c29f914305d2049c26f90a502d102de5308a3523b2295a027c703024e1c847408843009e020424188ab0912019c28d88f30351013e7408e83016a194c24b8721001e165c29f85b9023900be2d388868047013c8bf8017024e1bfc819810d111a00bc05b83b90d2a02ec0118a7d05ae0d443ba83de816f2a1c847881b0efe0f7c011402fa2fe1bfc819810d111a00bc54380bb14f900be8198123025e043480282c722fe1bfc1628377005e0ee434a80bb211e0f9c40c87771bd23b349cb893f0e6a0b5417b871105ea09fc1b18a8e805f029c84788190ed61ddc05b8b1b15960ed40178363049102de847881b0e2a20643db83e70d761a64849851f0db242c449b858506c6116455f80b71589013e35d853f009e44c200dc3d70035013e02781b38dc21c0a027d38d009e42945e8404f809e1c0c26f812705d205a61698165802e14fc700837902ca02f403f873517ee198c0db4165802e086470090d107a60fbc82d85970a7e47141d091c710860b04756809d1eea144c2bc87c50aae16e47fe8e4d09063b2c0db40b7816e011a027c12720b6165c1e787e1038204340278a6c824f0004093853f1a49049e4848001002e0484093886f1509049e38390d10246137c1bb85a3002e45fc29f81c7024e087c49f41278e0e45fc00b83c5058a071c26f90d10246168c29f83a1238e200c04e81ea824300045ff401b87720bcc1fd4017802e006c86c8121024e22348bf9033147e2cb408683e702ca135c599416580361bfc093c017003643640908b27024e179c59941278242006c86c8017164e0f748528b2d059e1f848698b2a8243006c00b8121024e40cc086917f21b20f940a8c4d71719049e00b801b0242436437f8b98824314fc00d812120b6450a090c6a10036436400b812102a20ecc0938c0702c905462cb90d914a60f8c49883cf1d02070424d8b6e8243006c00b812102a2006c86c8017039e05968818a3482a3006c00b81278e4205a43f090d9024e16c452b412787b2034c6038ebd158e0e4c3aa8ddd069637cc40f82a7041a49041a24121a1b2294c5b980d30d7604842608ae6824343648528b6f14a60f8c3f0848d16d902c693b86e68037005c058810f003502c600b812102a214fc1f280b1024e435c38041278002035c09341518002) (ReplayFast.packedGroup 6 0x1bfc53c8bf10d2a0b5c50b903322fe04345f486af07ce161c70f804f204a201c4068b13175a37643bc90bd06ee05b437c8ac303521adc1328b8a85af08245e286ff17e20b9c18f831121962eb2109c209178a084c5d686ff17e2416c53c8bed05ae285c819917f021a33f45f442d784122f141098bad0dfe2fc482d82f514f1084e5f682d720fa29e41a8820904264eaa18fc20905e62f140f2834b06a20d8c5d68ac30dfe2fc41dc83e904120b24589905b14f20b1c4648b54862308241798bc50dfe2fc482d8a7906ee079449288b122fe285c04cce4f01310bd67278bec85e7079410483f7225a0ba653c905b175a48f45e242e39baa41ca14fc1e5022e286a13fc3c9154909761ee90ce848b14242888148847311d4227422d9e0216f20ecc55303b215e2113cb81213102a61b880a8840b495c6a9822c819f083410f823904220914113825d019e10342058363040a079212ec22706c609fa113c40d019e0b141134245881a033c16281fb06b2089e08782268473083410f840d019e0b14087821106da089e1748cf0840b047c7d740cf881a0b1408782051e2e401c8068fbd2036102c5cb8227042208cc10181e5015a08e408d80cf1e1e2bf4171423998ba31641228c00844f0b140878fbd200e08141088c231a2609146a3421f858e04cc106420f905a15d47904175984631ac0758c9e82df1704967413385920b1c9dd81330dfe2d92099cae10266169c6df802b07da47c48db80cd13de0284056858f231e19ec6368743099a139c3c28b550a06164c2bc4133949a039447f83e7253e1d446ee8745103e463c4f790050b2e029c650891f09c23c94839896481bb31f453c40d193c6410450b402b80560374254888d01a20b8c33284fd05ea34d2068c0d1111a0b1410640d1854600ac7f880cd01ba4444446867101a20a7c09985b1041e08e4164816e805700ac179416f843e16c411340c18d760d9434a80068057223406087e10056083409dd103046500ae0158f9707da075c2b68e5b0f5600e43b082b106210306015888d07da075c1e28f970ada47140608e5a80570f141f680450056497c2b68e5b1f3200e4439809b069e0ea2015c045002e05bc0ba893f01fe223443e888b02764ecc39c8f31176a0dbc015413b82ea222c43e888d078a00ac12e813a85e72234179402b805623e2188c3ed078a0c440eb810707510c461f683c50ada3a5c7cc40c181820bd427e82c505ef19dc0008d3685eb139c104427f821e09fa12ec09f233108ae23e80370879086e9ba92f70fe5003e1e6919907e2169c2ca82db0ba6172c32086450d8e4dd497b85790fe6144c1a18349001e0dc411541e584ba070c5cc80610dfe2dc2030c06114be09740f2899320b648f45b441e583ca086c5c941e587ee062403081e514bd086e12e806114be070c5cc86f5109e27e44a38b6883cb444438741c38086264c12e806114be07944fc888d16e20dac1d981c321422e4a0f2c3bf03862e4c0308a5f04ba0bd45b893ab029e07943c98b8c83cb09740308a5f2756053c1df8043132607945c2891322ae2bcc3a38453059233b455141e58b1e010c4c981c3172607941b68aa304361f043a290ed05922bca10dc25d00c2297c2d38f2116f61aec9d5814f0a99079612e806114be169c7908b7b2756053c021899303ca114c93e41e584ba018452f85a71e422dec6df83ed0b1e070c5c9804313261d1c876807715e60b14431821b03c90bd6021899303861bd45c941c38dc209740308a5f038627e4446870283df0f3c2df8e83038224f405a85d101c63cf20e1c1ad0086264c370806114be09748888b6907c2070c5b893ab0d7a33646a2863b1e122e342a985911ad1070e021899304ba0d4c5d1833103de1e22021c06114be09740e18be700862dc417a8b932796494459842f584ba018452f804305ea2dc2021c25d00c2297c0e18be700862e348be93ab19fe2e4a17ac043171a416c2a18b68838722340de406180c2070a000c00125b103fe00080fe85e7000469242ef80022272174c001265100ae000802a85c7000497042d5800239aa153c00114950a360008a84850f00045de428580022f3a13fc001132109760008b94849300044dc423980022c42119c0011641089e0008a98843f0004560421180022b42106c00116c508260008bee8407000451041fb80022eda088c00117c50186101899300862e3408889f903f601845c941fb822207ec4fc4203822227e40fd8b930d760c4495182c716610446101899302224a645c94111838600045ca8597200a1bfc053820909c204441068aa3058e1f6c598420d80022e542d2850922f61c9c80280a70406444c4c9411182222e62104c0011e4a2e52101c3e700022e5402181c3171a013c37f8af317324aa490b880683f700045ca86ff00022e645ca80cb02232e34357841c81970f9c19188190ea245c40e686b7175101860008b950dfe394c5cc40438a2a06240658a5f00c209e400b81c3000227e45ca88d90dfe2e645f3858f07ce1aec83990591032207c3a28ddd0085018600080cb14be2e542c88515031223642d2850902222dc437f917f173227e45f3858f07ce1ef48bd87510e8601840e641118196297c1fb81c28197032c8be8111081e2dc410189f8819700045ca905b16d2164477585a704f2005c4fc81fb16e2))) (q (q (ReplayFast.packedGroup 6 0x283c2c68287009241cc40c881f0e8a377497c814f034e043409c938703f50a1e2d28509228a45ec086918a81a7048427d8f268177036424c80bb174e1af493491710ee6207c2d285091bba4be40a788770aba18ec3108f5f073102ee06c828709320a8c06990590d6e1aec3b9887702da03fc47d80ba850f036405982870f0e0b545a1895315b628ac9058a0f16522a5c09f834e85ab036405982870f0e0b541918b6b1c522c02191d20b050a21447148a8c85ab036405982870f0e414c58080d9050e1d0c0098a0f093206f407f878720a609bc1618ab3079e0d8c53b8896850f0f9c6f08dd925f21be4847814f0d6e21dc3b940b381661d443c482d505de414c75e80cf050d0b56059875125f2053c40c83e7211e1be435b887700921bfc3b940b384f61d140598a0f093237a4853929f1bc21e1c16a83230932228c27c84e7237d0c8e94f87450166283c6ee881f07ce423c37c80450d6e21dc6f7814f08823eaa16ac27b022216741f3919716fa414c5e083c5200a40cc8bf91c7021a03fc04e836522c62f7c2d28ea0854f06f4507428d97ba2f641918be4850b2ca455082c315d1097e74989f68493062c07f4247a47a2e9a119cfe326fd084645084fa80e74364039420d88764ed421c4203835a22540fdce2516f904863658ba51a89000609080011851070616d83e90dc906be1e08cee831f165c40581c12372015c782413b87420792090c0d501ae0a9a070c0ad01c1040e05183a881b3036411981fb0492040c3fe828c8207040c06c8249046607ec1f087070056080c1db811302761adc37c88190e8a1ddc4828013035e1e940908071015a1a2c1e382d5108d04ee11985db03f5040e08781e481b31c1c206823303f60364081903110421e4409d80cf046607ec142810f0dd2079209dc0d90206005c11981fb206220843c8813b04062c3c142413b85460364081818f046607ec36086cb02760b244478210831f08cc0fd92690519036606c820d048e4f2c146818f019e0a120c7c23303f6043c8cf818f03c9091e06c820d019a0354906828c81b3091c066910701b20a32123c24722fa097a123c35d021e0a1411981fb03ca0eb41a6824686bb0a8c000425f851a08cc93581fa8467043c0f28233051a097c896828484bf08cc1468885019d08ce11982a3019e1c1a119c10f03ca097c10183b7041a08cc92882848467083408781e507b219dc00091031a2a08cc16483630421097e08781e500560a1403f83dd0492097c3c38dd907b60f64087802b050a1c2403f81e5075a09241ae83dd04be1e1c6ec878b08a60f4c1f890d1224244440868045048e426433586b71ade331c68587231ce6148a1efc36503c90f6e82a820c87b3103438343398546033a198cd5706620ce462443d58d76230a1dac5c527710e9e4198f4087431a5434c8bf8873701c4549864b15a50e661cb84e2843b182c7b541f1843a07c44f943978de201046f6429f83ca044c14f430d86f60c321c9c07117ca4314585439199ca361c0c68c4886ab2f0c0578a0686a3195c462434f86e224821a1c635115618e219dc987110a258a19bc65b066d0ce622e8c4e866f10ac264424399e6090c6268c32866311a43cd432f893e01c214cc29907510c9e2b78fc686430dac506431f9c861c0a188cd75046e073a17ac39d244d0bce2ca86588317331460f818b19b9084e31b8067221908262c385c88323421421c8725108d05c62b88f6c826727fc792407180e229e40c88bed04264a6407f407183222fb410980ff041201c45e281710d761bfc5f8802b142e4eac0a783c1109e35145d6833706de41a440c873d24ca04cc6768ac2832301c45e2821301fe08240c88bf105e62eb417a8a790056285c1df835b0d7a408c5f48323103240b217ac2f3175a084c3fe80fe85e701c45e283e902e20dbc0c88bf10412444453c82db10b6402c50b8807200a465c5f492a91e722c4a0c8c20900e21bfc5e24171841201c45e281710dfe2fc20b8c21301fe06440388bc50412053c9d58a7902a62fb40f28171142e40cc8028039048a084c07f8071178a08240a793ab14f2054c5f685a5126a157a0c8c1e500e22f1410980ff04121bfc5f8836502e2285c015903314f204341f38f29032201d456182c7201105c6109822901fd01c60388bed042645b407f407180e20b5c50b821301fe08241ee82f314f2465c0b881e516aa38ac12f42f380e2142410485a5042603fc1b5879722f62d543c3920b27d22b0c1618b1280e3084c07f8be906d648f45d683dd1c6e2fc403882f303c901c61ee836b022e0eb48298699207612fc45e87990f161ae403a80710e2a123c36f42f385ae285c10483d3110629e43cb8b550b2e0ba666a8e29238d0b5e10482e90b4a084c07f836b07ba2ee4198878717d2376416b8a792132082435b86bd10ee05e45d642e985d22fb216bc21301fe1bd45dc83f917d9084e16b82090426079486c8a1705e62eb482d86ff14f2216c5f842f38412084c0f290d9142e213c5f6917d0dfe29e45f8904901962fa216bc2d717da2f14104821303ca436450b82e987620f7483986bb104209743c8836925724f9c5618b1305862d5216bc209178a0ba4104821303ca436450b83b112362eb4603816d05b60dcc5aa8fd322de1adc561836904b9084e17382f305ce08245e2821322fa) (ReplayFast.packedGroup 6 0x872154c1c311010a9e2a98682845717cc115428d83864dd2143c00308250a1672b938f00d509c61938aae83db07b46c440db8a122c74799816101b5074667585451b7105460a88cdc837f239c2bc4157890a03cc27b853081af035406b8a2480ef01dc02140f78056258c06a80f702ae0744022415781fe055c80286ff13761f844bc80f70b4a09c427289b282af06fc07b83190056258c142804503021b040ab86cb19d10a1607f87e112f203dc79386ff136613944dd420f81aa258a0dfc1bf038b13ac02141bf81ee0c6407f8597038a0d1a07bc0ff0fc240cc086802b0b2e258c1f380f70086071427b80450dfe26ec26b89b3232e083c2148a0281ef03fc3f08455200a029c81984eb01aa0a140498979133a25bc31c862b00f2303407b82cd00121cac2088769037e264a142c0ff0fc225e4881821e84e312b4963425f87ea1b0c76490f30926296a124cef11e4901a631280690b4a39d2123c97704bd03b663b80ed2452315a108c6cb017905fe02c925d102e05fa104c1ab176a03fa101c0430ab61c6c9ab41fd834a09220fdc677003a13546de41f193de22144e641ef868601aa0f6cc93189501ae03584890085071627b8f2483871654087415d8aee1444138801e827b110c0214121831207c2088c10f070903ee07d836d06d20d644ca40fb8642259a076c0ef01da301203dc07b008503ce2438331008502ee9ab804281671084021407f81420aa2039ce5b00fd01868fe81fc809705e40ed891d184a4caa003c3650d76001a021c04b01b2010c2d388a101b21bfc5f2806100e6283c9418bd48087036437f80fb00c201cc5078043120a2f92021c0b300e6283c0308b7d0086080c53980d901aa01cc50790590d76032c5bb40b381b21bfc0598a7300e6283c5f280bb10b62e9a05dc073141e2f941df80430ffa40b485789a6816729cc0798073141e216c06c86ff01662f5c06c86ff008626ac94c80bb17bd03ce539806101b2010c0398a0f174e04440868e250dfe03ca088c12114e62e9c06c804300e6283c6f686a7019603ce3fe89aa80c3036437f8111027a057453980fb01e61d0c6f0874501b201cc507912b019601845bb415d822203ec079874500e6283c09e8cd914e201845ba413d822203ec079874516fa018453a41118222036407d93ab029e1d1c2298073141e04f48888f27174e0d6c5ec8115032904f63a187bf01b201249d5814f21be04f42c88bd8827b0364775811181b2169c10840fb808626a2079c74d102603640398a0f0dfe38f45f240d3815e129a021c04301631bfc06c404380862e9c069917d009202c408885a72756053c818881b0f86437c5ed90e10d6902c6069917d0092010c5d38073141e0efc2c780d90b4e4eac0a783e1152202c40798b0b16f60df41f692fb059218e40ae40f380e6283c429854117aa2f640f686b481a72f940218ba702421c045398073141e40b4065881921b62f62021c0d90dfe416c5f28a7300e6283c42d89110132010a039c0730b42012c06c80d3002e1bfc02481ed1e49034e4d480d301b201cc05d92990089034e025802b14e502ee2d288a080e701cc025c04b177d01ce0158a7317aa24a406c40618ffa20c45d3404b80964e7c09e404b809629cc90d813c809704f4025806124a62b6c1f980d30b4e0fdc0eb86bd0d762e9c0bc877280c304f41ee92b907ee1e1c6ec80610bce1dca030d111205a2e9a025c13d00c2283c3f080d307ee01845078073079e012c07f80fb012602ec550836700ea03cc90d8a5481e7220c1c18c18817703ec06983f700c2283c0398d8b0f0e1e346ec872d03862e9c81887730176034c1fb807301fe16fc74180a7127a3cf406680f300ea2aec8648a968387034c1fb8061141e01cc48385e7017503ee0308a0f07ba08c407d81c3174e0b6c1b8834f20de04fc345919b0b0e162c5e941c381a60fdc0308a0f00e603fc1a9922081f7034c1fb8061141e01cc07f83b301f62e9c1a9921e81f7012c13d80d309460a1446b8a5480c3018441f8ba680c3012c03080fb157a058e1b885ea81f70ecc07d83dd01a60da4905820921420a343c4404b87ba034c1fb804b037a283c724813c8097012c4d488e314e5012e025813d81f62f92025c3f702c60b9c1ee80d3027a012c507859703dd012e2c7804b25d2269a09ec0d30b4e0b9c1ee85910a1215e40e183cf22e623ac776813d0389070e7248a0e829335343b940fb81f60ec450780d3075605245398883048d052607d83b1141e0fdc06981bd075a0ebc0e381fb01fe052447d8ba7161601847148b4e81f7070c5398c07169e09f48e58b0b1bc20b0c3c380fa83f71f84585827d14e5070e1ee80d30386137c890887f174e4eb435e87871bb21bdc4a090348387070c5078a1305ad070e45480d283731bd43b941b58d761dca0a4c0d307ee1ff448d82a701fd04f62cb85a7029209140da88a1027a0e7474191c481a70fdc38340bb85ce0bbc1ee83b301760ff43c38e370b2e0f2c1fb87730b4a4a84538813f0a1206e205dc3f706961c1c1b58369132e241c4b582db12c23cac46b897e8167034c0598b0b01760b145a740d381b202ec24c80d303f603fc14385a50a1245ec37f88072532164428a8ebd0ea22f941c9828d0b16387c0e183c3141e0dbc6b2813f1f5d0a1e94c8bdc83f70f9c8bf86ff06ee)) (q (ReplayFast.packedGroup 6 0x209a029c639005a18ca028c34d00e100b61298e4d0bea0d7c0758cf304c617cc2f886310b82177c118835d089e0c5c74c802d03ea35e40288ca71962014c646405180a236c20fac7650eba07d46c482ed1a710d761af85f30c6209941cf40eb8c6203ac34485f30b820c5c18ccc1f1a3e0c6469440eb993a18c427f84fb0b26098c2f985f10b861a241e78d45183e347c075831918d234a41ae8f55271d0e7e6cc8c4b0632368a1b3cf550f590d7e31881c486af369c29683558b82070c0068e8e86a747ac033818a867b400405d433b8dd64052194c5a50a7a0cf49034103820615e2171c20919b601aa016ccf3270600b462242038c76154c2ac820283cf079c4e9835713f9079e1b3835313a1070e2e18433092d06d608a81171385044e50e8113021f2e3c08a89fa8167070c4c780b281d309640d740b3821e164c17180ff0b2203a40e180b303ce16ec68f8e9f1fd63a6c69f834b06e206d469884a118d1079e08785910b260dbc74d81e68167043c20f81e701650c361b783c105b64d4431c871b04b7094c06f41e786de0f042c881c305b6083c31c81e704b60c3a059c10f0b260b8c07f859101d2070c1fd80b3178633645e340b3821e1644074859307f60b8c07f81c3016601dc1a68355019a076c07a8a7c85c7043c0b68373078606a2107c5bb07b634f20f5c37305b60f049e991ef035204d47c14197a7a6201406f40998132065c69082ef1a55065e1a183211a3503a62cb810e819701dc0cb40999a4e34741868d328037006c4ce8099247a268a00dc0cb07e202644d180d901fe03a44ac87e1120e00a44bc81e5003626ea074c09913460f741d880e905c626da074c0e90132268c06580d902f207ac3c38dd92132415435b898710ee26cc4f0916b03ca38a44bc41eb8132232c4d140e9819602644d187430e8a37643c4909921364154074920b0d6e26dc4c3834b12de05e487140cb819625e44b1809904fa268a065c9630132268c94f833b1bc20b0c3c3920b12dd026604c89b701b21bfc4dd81eb019626ca0f5c0d901ee25641df8e530f260ca44b140cb813226dc06c80ff0196258c2d38dbf1e4232941e540cb813226dc0e3820f2501026606c85a501fe164c04c8963275644440db899d0d7a35140f58553100a0f1c7f085bc8133036407b89590dfe26ec1df8835019602644d981e5208e216c403902f1339006e1af8695271a006c1cf4415895614b2209c2db0cc20864412913d01123e4c6f54109821249d2207c591145237b2201c53b1b690ff665b8c8f0a8a32b20dacbc3156a2f1c50283bf03690d565e58a0706aa0efc486915687f7281c0598a0487f3035451743f7804e00c48ff43e39d4a4af465443e18c7602f21eccd45079f392c6a143af9a8a343c36a8d3c802f005c022435d813a0d721ccc1c5027a349a1c9cdb9061a367a1c1c37f004d01fe2c8850920da01fc2bc4363878e010442a435d895a125a1adc5a5258d0d3e045802686570394071805f275501961da80648653053c9d5426d99c2361c2a28d92846f473c7d284c4842b0eec13641b580f6405a088c37123cd01861f7806080ab19dc15180550c0e08543b3879d069e14fc6b840a58ac211d4099409588ea11c47e44027881a04440cf8095004e3cf41ae9204804f02541ad8027072634f204ac0870222025401782d0812b025408885a5033e0d8c01381b7010208b423a855d0a2222442bb84e1010e0d2c03681b5084a02940538a6d0e5e1002052c1b718d202940668f85138a02bc53341b5824a03246344095812a06d46a240958222025482d86ca812b0ebc365809506560ca47a68111033e068423d8327073222443818d71079e027c98582d2812b0d6c69e8f4d004e04440d084810b7216ec6b883830596025467a8d03046e28ba1e7d1cd05a10e0e1b980270706049c47c438386560ca47a68383216a0b4446e82d28707067c0d08399112215e405080a305824c2c167435b8222067c31c847708fe0c9c903877302a209561da8f4e804f0f3c01b802704aa067c01383831cae1dcc0a881c71c7e0b441c18d710d960cac1ad431f863e0b4a1e7c3cf004e18e21e7c383004e395c1e34383804e04442d2819f03420e841c18037079e12dc7e18c1711d210f49db850f0b820b4c1ec8702870704442d280270c720f1c80f875f033e0e8489c84fb241e1c0c8a48382878f0f1c69e43db9a3e0d0c69843d987a223348c443cf806e08321e5c13d1a510f1e694830d1a3d0f0e2b789ff203e481a1d9ce571a51009e01393ed0ee50ebe23a847108ee2452013c3630222067c1a580270bc211d42b086b7141219e48b84027836e01b42f084e108ea158435b8071015e009c8b840f5815e035427380f50e4e1ca46f0874519be46721d5c59120f50e862d28327193604ca1ccd3491f220e121c9c2d7145d0e0e72182d286db1c746cb4363837a04421aec19f0222169c0eb83f3142a3cf2088c11106ee1c1a1adc2c104de0b4a088c40d02210d6622a8426869f1154222404388ce010a03cc07900850d362788042868f1194021434388c6010a198c46100850c8e22f804286431174021431988b6010a186c45900850bbe22b804285af18ac02141d183a236920e0c36f0381003e007810e824304844c64073a30e01ca16ac3c1061908760c48b3683bf166c0ef405180a2) (ReplayFast.packedGroup 6 0x1a406c427184e203620abc15701b106de0db80d882ff05fc06c44559cd20362228cf9b01b1113e67d80d8872f0e5c06c420d841a0362226c85701b1063e0c780d8826704cc06c42498492036219bc33701b10c9e19380d882e305c406c422d845a03620b2c16501b100be01780d8837b06f406c444592820362221c81101b110ce44180d8884f178406c442390960362210c87701b110764cf80d8842f085c06c44098812036220dcdef01b100a601480d88017002c06c44178de203621fdd2fb01b10f6e6f680d8879740cc06c43c3a75603621dcd3b701b10e866df80d887133c9406c4379a00a03621bbcf0301b10dce82d80d886c33cf406c43599f1a03621a8cf2701b10d3679080d886733bc406c431f89920362188ceeb01b10c1e35a80d885f739bc06c42f18b4a0362160c59101b10a8e2d380d8851713dc06c42778b7a0362129c5bb01b108762dc80d883f7165406c41d38b2603620e7d3c501b1072636581fa83871bb4299415386f61c0a067c739019d03fe83c80d881830b0c06c80c106ba0b141c682fb01fe0874687412389ce01c205dc485017504766e8835881ef063460f40cf9d060362063c94901b101fe06c85a500fd0306162870281672e447d1406580ca015405980090126307a059c0cf200a029c004821f07120b1c05940ab881a0d3460940658156019416280b380560472055c0cf00aa4014032829305160b1405385972066002400083c5005602ac8cb80b31e4a101c2068581183e11fc3ee40b387121e3c44482db06de0ed433340ab819e01941629005014e002405580b307121e3a059c0cf00aa401403280a70b2e002479285a5119e138407e917b0e4d02ae067805501ee401403280b5059240cc01c8597001200040558f25119e296c9038475183d02ae0248c1f02a61f9c66e4065819e015407b9005014e40cc0048001005602cc02480c70182054c1c4821f059a01940919033200a00e41e2840d0155048e01c8c1102023bf477b8d7f129248b2032c3c50056465c44482db06de0192060c0cf018e0004059804900aa03dc819810d200a00e400483c50056048c166840d015603048cb81c28183072406040ab9ef649e493687e7068a42746b880aa8393073c0e484f702e2074a0e4c6650391074e214882d00d617bc0f741cf8d5e049c62841c981ba02dc1b08c408387222416d806482470b1c08ec67701df07246a040c781de02ce06780552066401401c8597078a00ac79285a5036e326436780c7245a101c206809b039e15e41d48e870a1e1a0405982cd0ff60b0472687571dae02f2059c2c7043e19dc3388d4080ab033c81990050072165c00083c506ba43648bf80171e4a048c20385a5193204740db86cf03a6070c0b680a508fe11ec23a808b02da1abc1fa8665081a101c1668f170f9a180c3ad83350ec604ec059839b1b06370402a8dac83a7005c01c81d28473066c0ff411d8b4a1034203911900e60474343809b1172007c0d4805d0d120f1a004c00100121c020eec0631d210026206800883a732648e3809b03a5002600480f700da005c2cb8f25038616e4802903300720d7486c83c5035222e404d80391932101c0e9c6870af100262cb9033200a00ac0c4807500ee00240e985a5036e1034203818d03ba3a1c006922d1e720b1416481d90d02035c111cd45192e1b4c65141d3801203be36580010445002620680088183289c51883b90181002603b8075031240cc802802b031a002464e80ef1a6213dc0e98efd245a0b1416480d683a74014819803914b602740e7c5a5200a40cc01c85970af2094c122418d9a1e063466e41c3802e0ddc7a940cf8e02000600086ff019e0a8c01580e480031bfc19c86ff005600020e0c5f916bd06462889206809f1c040c8870300e605b41f481a9228a08e40408087011607046bb82e1059a013c0a5419186ee1c0a059c31103a6073a039c07309fe070a039c1c3032205b42d285bb04ee0a345fe914520da481c01980b30aee042c039811d05e20f1a13bc1c309f605b40d4837704ee064418f42f18c720de401681eb05e218ca0e1c16d0386158418381eb01e50c1e0b682f7874203620e1c16d03862ff4146c379004d070e0b68e8d03860d141bb81330e0d070e0b686c50aaa153c747800d000607ac03581a9034a0ddc0e184af097a085c38341c399b610ec0e1852c83d718e4016871a832307ac0c886ff04720a320c8c1910e050a360f5816d051a1aba0c8c1eb037a16940b685950dd61bbc2de84fb06a20c1c0c882f706e6443c2279206832300dc0c843738a220bdc9078031029645141bc83f6860f05b40d28277060e18e472c9341221e3a3c05d435183d616942ca85bd09f605b443b869d0d461b1403e8491258d0bde0f5816d051b0c1c1e1923683d7071438380cf09fe0a8c17b40b382da0dcc5fe80b31e4a158436187af09f60a340f58702851b0d4414643c382da16941b98bfd0aba15dc2b087af06123d1c08f83730cee0e941289258874b49fc9e983a50e06191c2ee42399e4e16940b68377272a3ccc0d48621047103ae02c80ea86bf1bfc0de435da1b2013a1a6c84918790c461888d60862f0b6c1b783c11aaa06ba0cbc451032d0bb62948fe6837f040c0df425387820fa416d89031e72026c8e341f58b4a14247ce847b0d6903ae2c8808f1836)))) (q (q (q (ReplayFast.packedGroup 6 0x35b4012c025023900be1be83c127c6239401782cc866303a40ef837d026238441e0813904e20e0c6e282c106220e2419893e326c22392198c0e903be0df46e28e11010204e419384571f6e0b0429b86a9091e0e24188809504e20e0c16280210cee40ac36588e50c4e101c0838d5e83bf0cc40ef438383fa0d3c0d3433d9722357c332433196ce1c0a0efc77322861acc38140e983be126c0748139067a0e0c22f8331043a12ac292825924710cc60ef833d093609d472b83310641077e074849b25ee077c25a8326867b04e40d5837d0e05036e18a80da8343068469e433181d204e4198837f0c710cc6708826508bd03a609c8457064e0cf434481390a721a9c381833d02720e0c0d3805903d20cc40e08e5704f20e4c074818687270fb41fd8392866304e40e0833d1cae0e0c8ff8035093a06bc36585fb0661127609c85390d4e1c0a19ec139038206ac0d2837f0c720cf224dc4fb0582014497b81390e060c9c1be8f2f08ae00dc7084271851609c20c7c18f0066243c9d28360815b126c74980ad1431126e7498b1487271aec198404d80d6013407942f38a12083c1c941f785e63254721411d8bda04740fb448f858204e46ac448d80f2122616b8c4e88bf06ac01b91fe86430c84694444b98de09da124c0f309060104124444383f60e2221cc6a7021a0f6a21bc44d002d10461df9016836b06d453e43f3822a270a1f0c2a31d6d044e0ea81d707e62852087c10f05ce045c089439f834230821c9c06b0516010a0f4c2c1025a07a21b3c50905e243d41338a5a868f28b4757837d068d0d5e06a8c9c86ab4f3c06b8ca086930b14072433ba5ce37440fb420d85a622641684003a7520d2431087ad06763a3c001820c8693074c255836686770d5c66d4331872636aa190cd3d064234c2142c38d06920e2a073c61700a502669e9877080a30cc4028805309f6185c22f4051850a20f404c8051066213ec035901f01cd0a1604c84fb0509026619884fb01310cc6198840d09f631541608703064e0cea198d01315020822191c7f11d9d010e60f8d3d0086347a0d0cc1f066234a2073c1a11b6a1b446d7404d81ce112c28482f1058215e41aa843b1b4e000c02640e781ce10dc6a884390b82453c079431985e20b0460d42ef873e0c8c62382ef18910a161a8844b050900a61f880290e05098e31c826304ca0c621a3ce112559098e31c826304ca06ac058861500824d3c20d8bcd00910c8e1cf8323068e365a13ac08508820bc40e9841d0456142429a845b062a106a0fac08b02be11ec11c8411021610f404388b904ea0d3c162819b03ea0fac058808b08160ea42218ff91cfe0f82221c44308d34af41d74443817a0c4c98f410b8116042c0af4411869e021c042844102da451402a80d90822052a0afc43d010e021422082f1064e15740b68442821711ec11c834f010e0204042844105e2036422c81a704a622442bb827502be1fec48180550215057e1a781a7011611ec11c808708d201540af4469814a022c23d823908d1121e95e87dc88d302c495e846888d73a442bc4469887a0d3c3ee444385e209dc1938481067218ec2ad443d8116021422082f108fe0c9c2ae855b02da3242115d13b0456021422083c6862b0bc445c855304cd08ae01b843d0e4a08ac0398085088218ec9e380bc810b024418a808b010a0ef4115872504c21f721dec3510a1213ec2558442862b0c5404883bd0116098480f83ae88c701540de43bd862a02441b1c08b078d0c56132809188c60d8c04883bd0629119e2ac83ae877b34c40b8813308a234fc24e8070862b118c68f411f804e069c18a811f24b1057e1f7815f1216052a1b1c46300b201740408073077a0f1a048c027012200cc0d383630ab2399c1d743638d12009c04383628123024423a8d2886130c247d4423985e20b041a88509182e14d422b82390121118e178846306a2305c7e1446388c611840138d0a88c708ac23080371b4a119c666819b08b20c9c23d872508c5119e17884610456369401b8027021a47fc20e8bfb08c71b5c6d44461806e017489f40c38186032404e8450877b158430a83ab85e20ef21a1cb07015a2822124c5f30491013616083ab000a0132133c1d31c8d083e178805303d6309a0e0c50908ad06866d98db7068636720cec05303d62bea099c38903f6074c0e081331722014c0ce838903f6074c099846706a207042318b9100a620f433282f105360684162822c8343120c0d4824f0e3e03940768d450da6350a099c38906a20704231806b0342066c0998f470fb907060e085f7041e1184133838903a607ec1a88469186a158a234c4bb08c107062308267034e0e240e98351038207ec233846509020262107c4610712074c0fd820f08cf2e447d1808b00a5083e1c481fb06a21abc2308267034e074c0e0820f090211962ac80bc84cf0e240e983510382009c1a78267041d11860d5840d084d06761c48351069e06740998b3b08c61184035446380823a72230cfa30702109a22fcd1f1a520bbc69841918e4a02f206cc19101b10bce17980d886bf0d7c06c435d86ba036222ed11901b10ca619480d881d703ac06c41f583ea0362107c20f01b1025604a80d888b74e5406c40a5814a036222cd20701b10eae1d580d888af3e7406c435b86b60362195c32b01b1103e20780d880d3) (ReplayFast.packedGroup 6 0x462204ec67d05da14c400881bd018a027438186c703f618842bc821d0901026e00880470116021c0918051069e069c3ee853101363fbc1d781bd00da021411c8441061220f422c80d90aee052c181811f156e028c36283dd009e462405380fd0e5a1e3420083ff07620882051cf5f196619dc1d2409b808e0d3c04581a70fba3fbc6878d3d048233d2028c47f1a61011e0238441010a395a023c011008e087412984fb04ea1dcc04d8151078e01440d3828d0d95026e02384fb04ea00443b981eb02a101462558579082a42da023c2f700a207ac023405180220bdc3b981c50805009e15184c300220b3c01382a306c2015c26180e301720a8c261801105a2009c0eb809b0cba1c0a013c3610546075c1ce802706160d748e240278546130c1b081d70146014499b80270137004404d40a38546130c045802681370b3c12c82f480cf0a8c261404f80220b4a013c01105a1008e00f849309f5004601180110162009c027826500ce0f3c12a8d4480cf00fc51685f100421aaa027c0b10022009c01187dd075e0e9c7a080212559011e72b83208083048c016c1d304ed005e807901117221b1c05e4011881a004401680230352400405d81ab1cb21f72008c023002e00b402780f301760a2c206840b043a094c11f81ab035201040808067029610bc008820b059226d201cc041074205a40054011805a013c05d840d0356008c00b81a902020104079828b08160874129823f00ce052c293840701620844023852d037e3d8c04e80a306664c7c00882a104d200e2033c02300423fa421f830f062e170c16f898b092e0e84006818680ab174c97e4053813e0ac4195404f804639cc00b802d081a06ac0d4810100ce093c02781d305160c440358287030e10a406f814a809f008c20681a900ce39d42e585cd049e06ac080840b080e02c4739802d009e01ac10e825300a6061c1d0898b0af2144c010860d1fee4d8a029c02d01be20cc05e404f881a06a4091824f005a11b4753403f8b8a4b92016c02d004600fc02980b106e6008c02780170d6e07ac145805501ca0954164821f019219940ba92a301b901560118615058e0ed431a405380461b2a027c615004602c40f586cb076a1b1c414848307d23d3c2e981ab05920104478833908160b1c7568237024634c2016c0550c2e008c0168845035100fe1408278805b039c23980230702084c073846f08e60e040588347081205c430b8fa308a20df40118383268239d2011c04f0046083c0ce80530aa2098a011c04f0162008c160802106a2142423984790386073c33e841680471034027843d036e02c48be81ab00460d1c059809b0c2a1864056803f266a00440168038815b013c04d86150c3202c40db8023016610f41a380ad1f9600e400840ad809e026c30a80b1004610f41a3917d058a0d24074409b8162013c011843d068e06a40b6917d0c6a171404d82c506921b24074409b809e008c31a85f50b8a10f40d4816d040a02c40db80b3068e00e4364801080734f3c1cd402d858a19dc1aa93cf209d008e0db80b100460b2433240238592013c01681b7087a06a4058917d004615dc153850f057e1aac00880dd058e19dc323826b0556087a011c09b009e10f40d48161035606dc17880ad019200e464c8023037502b6058804f013611cc0e7862f087a06ac0d4816102da053c08681b722fa0bc41bc86c9015a174c24b80050146052c1e08407237902b61bc80d701a203741f38579272607342bd80ad0361035e16380e502e9026e0db804f087a06ac2268133049211bc04d82c901920cba04dc04f087a06a40b681b70356048c19382490c2e026c2ac8133016245f46b3834700220e6c162834901ae413c658409b846218d419485f50469013e058811d026a08ac08e810b078a0d741858275238e0de404d83cb0336009c420802305e2013c20382e4809f02c4027410b823a02c40988073009f013c0b6810a826304740588131026b021422082f1058200842848f8708b6066c54f4131823a0214220813106c604740138275016245f409a933701920b1447f83e2826b047409a80870102009c0428441016245f409c82c501ca057424381ce827304740fa82cc826b08ac08e413184ea354423d815e804f0e04013411d881a0472097c2f1038210d406d411d85e206ac0d4816b025e00841e0829d026206dc1338551023a02ec1d18232826304c40978021026a06ac0ab80bb1fd24dcc08e413188ce06a2097c131035206ac08080b105e21abc09c8379086e0d740978c9903760a9c05e41398d5e04040a5804108ca02ea098c131035205ac0d5810105e224fc0db8139026e036a09cc14b0082010a09ac4fb05c504760d581a902d60a7409a83c102da04e408e81b7062a064209cc2f1017601ac2a8855904a602f43408102826306a40b681ab023a02ec2ac80bd0d0215440b582f1058208bc2038130823b06a40b681ab0a62010405e8553023a0b0409c931f080e06a445c82f10263102c081411d808218ec21f40e991fe088a017c25b0231009635d89648043008c1738515027203a46e282710706077c1e0837d1c2204c404083311f860b2c23f81e9038209e4017827b058a0084212902b0d9623941d083ed1dd20ea418086bb0cee36f408e87e50476332c63d8d85004a357211dc23b209d04766688c871b42)) (q (ReplayFast.packedGroup 6 0x2ea021c3c10742014c8cc400b80d2060441391b30d960fb400580751a8a010c0c24003815a000c13c806922860dbc07b404386f60562001c0ad0842116c1a880b3033a000c02140b386a2108422d86210a120bc41e082c1036e11b40fe84171ebe0c0c1f481be815b008416080ad08b60c6423a8388815b09e414080a38782008436593d306de0b6c7b286231ef6174c100409d879a04448cc403f807e0fca04dc2250549025e348868d1bb20f7437d81e1012d02463b99111116e27f2045c2c10a122a9a026c4fb0099021e0448083003d00d61458034810b133c6a0404987620122040c2a3022501ee3b980698022006a02ec50d08ad00fe08b811b129900d601a805d005a171411881ef085a00fc07985d30b9a074c16882d304de1c0c1e88e430ce61a7c05184b10172030c7398f67047a0c941c2405d805a171411881ef085a174c2e68fc10ee20b4485c8289055237c402e4035806a08c4016803f05a20b4c15a82af00ba01a41e491bc80d308c4040405d81160a448de8770806b08c4016803f0b8a0b4c6168fbf00d2022a018c2f104bd00b6042803103a602141458311006a0244042802d00ba0a2c043842d00f6031c00d823118ca026c2068d410722133c0f6409b8462006c0c081191dee02662068bb4812306dc042cfd900f700d400d802d00ba03cc145807b091102061c68f1a80c30f041e183a100be4922018c231006a00c41c5838d04620202028c2db1ef100c601a8051006a018401882310eda02061688e2905a500c6016805d051630e40188c39187608c416882bd0109018601a823101f60b44169808100c102162688c0a810308c401682b90102359c11e4081805a0a2c15e829301d90186118803501f600b402e806100a230e2030c231006a03ec016803100a301d400d4031851630ec2678c42805b074c01a823100c200b411280311d160e240bf836080930efc5e8402d806a00b41188225054a00c447f8051012601740308b61011a3a2c24082d1081a02c402483fd0bd2026436540518462017401a802d00a23d3c1128279054a0542028c231006a014403081d30bde112a016c2f1046200d4030802c806300c401a823100c2074c1884031806a08c49628035046201840408051010a08c401a80510126018416283eb02e20bec2288031258217bc3098f7b078a1d8c3ad80b102dd020602e8081006a08c4030809309022d847bd842b0bd212ec04e4081846210341698231006a01840e98311046200d4048808100c2035a048d3350fa1020601a8231044a0a94206805d01020aec30f8f7505090206030840d0ee609ec04984990c120204028808b07160e346b183ef05ce0cec1068f4d06d90206030840d012612045b0842b1ef601f4106862707de1b2a030c28b0125014623e8092806b0174030803505160144240808701163fea028c03505160184118805100d3451c10b405180c208c49d1403580c208c401a877100423f8a01ac05d00c208c431c80bb006a014402791fe80c3018403482310102024423e863881230044042c2d301360a6c0b8845480c3017404880c700d2021404385f304623d3c00882d30e0607dc213801104620b4c16880610c9902467ec8068810b01a4040c231051618e2034c05d00d2020407984b701750206034801103a608c40188051009e009c02c83f705160c4496982d105a60a5c4a281071d2a17a2034c05d00d201442f4808500ba0a2c240842b00d202045b0801104ea1dcc028823105a20b4c15782b5056e25140598d630c4602b4120809104d902b600882750ee60744048c1070532085a042c05d00d2013c028823108be0f1a034c0f3051601e41cf405d83a608c4042828b012201740348011062202fc30e86251c8a02b426282f503ba0832056c0690022391432e80ac817f01a40088085019210ac02e828b01663912034c085019210ac214823108c201741458069016639141bc841d05e239d41a9801a80d308c4042805d017e0324230862500d1036e14f801a8193021402e80c881af074c1c440c9851605c417d40bf8c2e11bc7d1831e80d30244616405d80ba02fc722405d84620044034805d1f3d01a60648091010a1074034840d047903260428617046218d4237828b0bde032205fc0bf010a0a2c14d80c998de107205fc23108c20244042846f03a602fc05c84b1018639cc61640c385e2112430840b383a601f432a93a6815b0044381409b83a6112a048c0850462024414581d30c2e11bc2fa807d0922370c8a084548123021422082310136017423880352666024473a85c10116081a04dc085051608c4035842b085a3efc85c821680770a2c01d831e81170a54149831e807700ec061408584620214615808a810b039c04d84410462022c04280928117022c07380428137395c7468c2c811708c431b823108c23a34616808b09560ee41ad90010462118410e84ab0a5a06940c5801a811708c4045809b0c0202767df821681373a3411884611859022e11884611d1a451c0e28242810f120c1774051833e009a027c19b004d011e097813705e2036a013c011004e011c045804f04ea1dcc0288a2f07f24a02028c04f002209d43b9802700a24fb45364051808e0d3c1b48d0e809f011c045804f0136011c0458087024601441a781a70fba3fbc1d7809d014700443818f510dde) (ReplayFast.packedGroup 6 0x4549478ab7002629b42c487b90f8600d4023877300963b540ca814f0081012e0fc83d107e20b6c0bc8cf7013a09cc661404799f209fc5d04041802600c40088bc9022a16241e880410d16108c721864900e202bc0ab40418e2a1ee428e85032636044a01ac0090f721de4008803117920454009827b07be07940cc8195076e18f40f186cd0d3203c403782d905f2056c18d8cbe8063004c008836b0082079401a8189035a036c0f2836b03f61bd45dc83dd17e61e1c3c59117118e37642298071014e42640af8e430cba0cdc35e831f0d622ebc21680308083004c008894b06d62ee41ee8787222e37640388e430d3e00b456482c320aa2d6a009c0090022004c1d8836b008207944a58a7d16323f6c2c686f504ba48d40388bf30d6e2ebc0bc87bb1f6600b41b88ac880830dac0708b19006b0e544344013801200445368bc9160e0eec00993b1029e019c167401380222f2408a81ad0686208c3a38453251e2adc3a187bf0ede37642c4834b1daa0f7c16d80130ee6437c932814f22de2d2a009c00914da0fc458386e303b605e410c80cd16960f942eb82148023004c008836b018a01c41ee91168027004400988ef00e1007618c85090096037c61e811b070e0e2c97b8152802700441d881890026037c0a4401380ee004c00884ab06b606e2009c1c506a230743b98e57073100460c4801100ee05843b98077027a0ecc3b9813d18921eb498c4011818a002453680710b1a02bc00882790d7600741ef81e50026055414187490e8e2e840a787151f2a1b7406686290cd100760d98bd1002209e403892f70d4e0f34324801d021a0424945401d801229b429c844f0862140c2a58ba107e20b6c147401180e20b0428481110916002400887470ef21d243d380af0b1a29b4020911117421294069841f0c92070420b810d0d1647ec3d28bd125ee0792008d28300264a2c5e8843903c900260048011008e00d400e8bc9018a01e200ec047003a0024156814d27ca09e40db8070808f007403b8047183d004600e80c1002201d603b8c1e802302c400e800900f601c407a801100ea03543388b65058e2b4a06ac07b00e200241df83e7245d01ee06a807a8183002406a806d01ea01c4023807ba50206dc13c4047803a062406a81c710c2327200ec01d006b472c6f0878727be002200ec047003601a400493ed00f6030413a828b006a0d4455b8bc90b120ab400480d521da2c1c161801d20ad0306004807980e202bc00481ad01aa071c64e883918d1011e00d8069008e01ec09e804706ae32946944047838a03540398ba125961d5438c807909f6074c0608bc90a12011c22d844109b6122c08840c180f213ec13a800900e62e8496587510e8a03540e3916b160e030416180e51939030655b8639091901e6004807317424b2c3a88745038a03540e38351179208ac8b58c4b195e2c1c03c80e505862ada008c00901aa23b426e838f0eb21eca004c0c10012071c00d8011141209f48e589e31bc21e1c90589d9058607c2060c00903e628240208009038e07c406a83e7058e10644ec40098082118c06a929f24d6006c6f0860f0f0e459c00480c101aa4a0402290590d6e415c335846300360f9c00e8b0708322adc42882190e0605a407b8e1706ce02fa07bc463038e03dc03b8861183d03de0e393351db6118c07480f71dce24ea060c0d520ae05b4060801c82db4a7c6f0878708c6459c00d416b885203dc31f801f03dd002606a800906f2029c4914169a53e1d5439680d5234a01c20b0c2c1025f04bc60f415f80ee06620aec1f905a9055e0ab80d307621ea45e4874d1045056624a811082af455c084d02101a5022e08481ce803f007c0454039803e00e20a0c01f08b903ae00f80ea8273007c0ff4137803e06fa09ac01f043504ce00f822c8263007c26c412f803e306a08fc01f24f5047600f91b68237007c2574119803e1fca08bc01f1d85044e00f855e8223007c2bc410f803e09da085c01f08d5015e00f805700b20752020c01f09c2010207dc01f01f5041e31c801101cd030671480c08207007c183404d888e185c18c804c81fb190c33940fb994a40040ea40f788520a2c968896d1a460d6a006c167001903ce297912726f21e243458649014e1d1432f912881db07ac40283c681d305ec90840e7858e218a06fc31905e5035e00f841c818b007c1a6403d803e00f425e80c481930dc420940c7858235a2061c011111102fe1af898281730d7c986404f809e4a6a013c027034902160a783e080ab007c16080550a524062011c08505ce008c08786af0022051c34c8cc8810b2fe4011c22914361a6c08b82e70d5e0044558401f85e209e410e801e804309449e9401f85e21aec6a28d711a62350404284d31a52068c64e400d804e06a2005c2c100420bc42848351001602e405f8579004606dc00f800d03b22c7200fc1011d0e007c05083a08047142416082f10af204040618b1d0045030e178863b0406105421d40bf86a20bc428481c107b60f0416085790956082420282ff037d02e60a081c108620ef2005c50905e20f04160836f07d20b6c0818a5b060a0504104400380060b048cb802100d2307c005836f176a04040a080431dfa22246bf800d00be02b405f80c7017102fe18681a081730b6c1f483c1018a06fc10e8c08815b142c29386c70c2a))) (q (q (ReplayFast.packedGroup 6 0x941d3403581623c1a00cc0090046006400380110d960fa433e800f031202c416d86a91eca4f4c152809b1ffa0054286805d063a0f2c0ae833d007a00a609280dd1909006600380110d9619f401880191eca4f4a00cc007002200c4365800f031201647fe802d035d00460078007031200a400e83e900220a943f8809b05c20dd47bd834080230044003800f0052007400c8030802300a40088023020611d40a882788023008c0078189054a3ff4008805c8053008c014841b08ea040a014c023001e06240148035088611d40458560806b00a401186af014a001c007818900b23a247439273005a0b52014c023000e03a401286af003205cc003836f07820624032802d009e3eba012c0b1000d008e00780070312024c130825104ca00941f480231d560d141918319006202f2011c0090312001c032800f00520c640118a7c806302c43574029800e062404982c70c36002400780070312024c16380ee804b001c0c4800f003a0c640588009000e0194007801314f9008e0588012803b44c400483d48027002400789cd19b22a1a007c00f0312024c00380e70741003e00383c30056004c17381890052022470d8365074202c400e9337004601c4081800f08f6017492e82c906ea3a4c63c401d800e0f0c015801305ce062401480891c3602c400e81b7004a1abc14f813b0d9617ec669402980260b9c00383c3016200ac3f38029003a1abc14f813b199100a6003802b0162004c0c483a118c249b401b8e8b07da047c99983c30fce0d94173802300e2040c04a800f27863dcc1628e930bca0cb463c4013800e0f0c0c480130052024c0db8f7300860792014c0070742062407380070786004c0128189036e46cc1d082c70655009688880d7000e0e840c493a5006e03ec08383c6803b001c1d08189018a039c0494013800e0f0c1d0818900260b040f283c1003a0dec12c9245008601840758509010e0284088401d800e0fb408f83c30312007c3f39333035e3dca009c013003a001c1d0818901cd0076009800700560f0c058818901123b1400e83c106f609641328faf08d20c4a00ec013000e0e8401593370592001c058802b0cca25a41238c6a8027001c1d0818907861f9c9368013003a001c058802b01a2409c66b401d800e02c43328d3e8027001400383a1058a0caa008c47b0205003e0e0840f0e66106a003c007058206240098077001e04bc3b9400f801e004400e400f802601dc00780070312063c381919707a610cc45d83871879004e00780070312004c8cb80290e0622ec1c3812b088a1b2c33b8d93004a363a009c7030022004c3b9801da2da2822009c013001e048c0088a0906d600740368f85019a076c025401d8026001c00782c10a1204440c49111183e1c3c97b84b318c629aa009c013018a001a009c189000e003c03b801306d6007402440138e06003c00880471411003e0048a6d001200444e680070312003c0f283ad002601dc6a681610089004e00480070e06003c0f283ad002227341e982c103120f748298d4d0f0e01146ec87f50a12004c088848b006a407420d812300620134098923501fa293430783ef026e32ac3b14035a03a1082007c009002227348cb80078e0600d400788430082001c1e6843309be448402881650252033c22281fb06b2015c3b980631e7e1a2c08c88371a82072401282ea80c71b2c1b081171a8a018c012889a80af0d640b28129019e02d40bb893d09f611240e58c710755014601a8041088a0b3a020c00914da0024007804100e216c45264041801e00d400383cd03f60ba4008804a806b004450480111436010400880510ee600d435d8085044d0146888804ba47a183a020c01100122732003c0090022001c4e6800f03f6062426f90d101724c449b581050ca6125c0884007800e111405f80b9260a0d82003c0510022001a007c0110082012c0078051000f281c4f980070d320242028c189028e0dac8b6877322220e1c14f8cc0800f00440c48a0713e6048435d83650d32001c1c790b08097002402080111399003e1e68041001e012c02883f107c203e41b882db06ee08cc04f80ed0cc20472028c041001e00440c4807500ae023c040814f14123b5430783dd01961af43a086f8809701dc00881890126012c1c581e71831012e1f88050801f01040db803507e20b6c0078f78806b00441599130801f06dc1e681fb07e20f8407c803506ee47a409a800f0cba46aa020c3d300820dac200878b08a645b402280ff036e04340af4049a2da1dca020c041008f11144044041801229b201ac0c9015100c60fd805f021500b612c933280270a2c0b540118022004c018836b005a00d45fc91c3163100d61b585891d8e1d34409915d1fb62c8a018c01300222f2466c8bd0805b004c00881ad031200b435781470276036c667402d86d609ec016801300920044018803517f2163c20087870f121d146f49157226a025c92140359d8e04543a6928f10264574569403186d6004c008894b00922fe42c78163175e0f5c07992da805b004c02480110e7a114c3a2878b19162ee45e4401380120044009803114da2f242c48115006a1cf43a293e520a2322c03881e5071e390c345869f212600b445b8773156e012c5d040358062004c0088bc9022a4a3c55b803510360b0c82a8b4a806b002401880111792) (ReplayFast.packedGroup 5 0x7406183b505b60dbc00883c1016206248f58e6d1dfa0c3c9e9824b066a3eb200bc00707be10346874015800201d2007c007001e10340c6400f800202ac0034005800e02c4000818900560f0c0078015028e386c062800500aa0e5c06382790502093c0564015800e0f0c08083a100be062400b80070782003c1e183a100be0fb40158001031244440058ec51af6001407182c70026324420680530b020f62009c1b7090a01ac2ac855104a604dc17e83030179003e00383c302020e8402f83ed005602c4000818900ee005400c8ec51af6001400f8013017615642a8806b18a613ec627814123d21b54163800e80270fb4009401f800e06240c18197061a0f1a00cc015000e0f0c08083a100be00040c4800b002f010c0c14015800e0fb40158189028e0b0401c810f002a037c27d4015800e00ac0c481470786386c00283ed00720e8465283c7002718e4163811c80230194003400f80ee0b5c4ec8ad308222b22000c001002a003c0098023002202240c48ef7028e09141858139071100060038065000e00441bd83c1002a008c0078013011200040588189009e3b149b382dd01b2005c09c811320de0c3c223873308ee3be409186c911e200ea00ac0230026004404180070002062400a837b005a0c4a007c009001e004c0088007000202c400c801f024e33240048007001e00040088019003e019400981b4803f0f0412b801c8033001c007801100ca004c00081891ffa00640a383c1002e007200cc2610021004e00080230032008c00880830002003c0c480131ffa0404743841707ea10bc23880370835004e0098102802f0b6c12693d280270024011847f00020044003800f08f6105c00e8375017a0a2c05882c90146005c06e80b706ca3632008c0070002003c0c482250022007c04d8013004200cc03281428043008c008800100330b2c0814013803a00649e9805b1ae50046004800f14fa001c05880110796004a00cd3d50039005600480070796003c53e800101620624093803f199d00460c48225000e00cc03281448003001c0c48011003200c400a8225003e00843f38033028a023400093d3257900860c48019002a007c0088031000e009473685ff035e4af200ac0090062008c00c80110cfa003c0038189004a00843548035006e005409682dd063a44dc0ae8665005100de28482c10106021c01b815900f900de22386c502fa116a01ac13f0795008600380650022009473685ff000e00c4011863b035e02240c48ec5004100c600380b1000e01940c480190046001c0088031003e20cc33e8509011200d422b86c906ea0fa470d87cb04a20cfa00cc0110032)) (q (ReplayFast.packedGroup 3 0x3c04080048027002c9828011801200049e58004801b0024002800d0001003e004800102ce0012005c0090002441c0024009800615ac00083730009001e2318000800b000c0048a6d07ba001497680090002118c4e6400580120014003828b0002118c3c4874500e2488c4e640078006002400080070d7a1aec3b9807314c90006000801a800f00240018a6d0002006c1ee84630012273486688ca800b04cc001c0690003000c0008099000d000e00a8011000e005c1e08005016200040c480030016003c6bd8b491d8a0fa41b782db227a004c0c9802e80170004003800b0165000e00380170002000c0038005002e) (ReplayFast.packedGroup 1 0x1000600441684001800a00041bf800c800b00540098005000e052c009800b001e0024002807e802b003c0138000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28194 : (runProg 6 (evenMask 217) (s28194,get4 s28194 0) p28194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h60 h63 h64 h72 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s28194 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,Z5133,Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6714,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2558 113)⟩,⟨⟨Z176,(R (R Z4238 u56 56) u120 120),Z176,Z176⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R (R Z7009 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4539 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z5454,Z1342,Z1342⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7415 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z561,Z4972,Z561,Z561⟩,⟨Z1456,Z5619,Z1456,Z1456⟩,⟨(R u45 Z2332 45),Z7620,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R (R Z5183 u56 56) u120 120),Z980,Z980⟩,⟨Z1723,(R (R Z6787 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z233 65),Z4331,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z5342,Z1146,Z1146⟩,⟨Z1940,(R (R Z7078 u16 16) u80 80),Z1940,Z1940⟩,Z2982⟩,⟨⟨Z484,Z4596,Z484,Z484⟩,⟨Z1380,(R (R Z5499 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2161,(R (R Z7447 u16 16) u80 80),Z2161,Z2161⟩,Z3351⟩,⟨⟨Z605,Z5005,Z605,Z605⟩,⟨(R u93 Z1486 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z7757,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z5223,Z1004,Z1004⟩,⟨Z1765,Z6834,Z1765,Z1765⟩,(R u113 Z2714 113)⟩,⟨⟨Z293,Z4414,Z293,Z293⟩,⟨Z1200,Z5385,Z1200,Z1200⟩,⟨Z1971,(R (R Z7191 u16 16) u80 80),Z1971,Z1971⟩,(R u63 Z3018 63)⟩,⟨⟨Z505,Z4687,Z505,Z505⟩,⟨Z1408,Z5530,Z1408,Z1408⟩,⟨Z2203,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z2203,Z2203⟩,Z3437⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5059,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z5715,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z7834,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4175 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1032 88),Z5245,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1828,(R (R Z6933 u16 16) u80 80),Z1828,Z1828⟩,(R Z2782 u120 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4462,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R (R Z7346 u44 44) u108 108),Z2030,Z2030⟩,Z3158⟩,⟨⟨Z542,Z4927,Z542,Z542⟩,⟨Z1427,(R (R Z5573 u56 56) u120 120),Z1427,Z1427⟩,⟨(R Z2239 u108 108),Z7519,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5097,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5779 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2523 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R (R Z5144 u56 56) u120 120),Z933,Z933⟩,⟨(R u88 Z1643 88),(R (R Z6733 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u49 Z2579 49)⟩,⟨⟨Z183,Z4247,Z183,Z183⟩,⟨(R u88 Z1122 88),Z5314,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1870 u108 108),(R (R Z7053 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4556,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z5462,Z1352,Z1352⟩,⟨(R u109 Z2110 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z565,Z4977,Z565,Z565⟩,⟨(R Z1463 u124 124),Z5632,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z7705 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,Z5199,Z984,Z984⟩,⟨Z1749,Z6793,Z1749,Z1749⟩,Z2628⟩,⟨⟨Z255,(R (R Z4355 u56 56) u120 120),Z255,Z255⟩,⟨(R Z1171 u24 24),Z5353,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1949,(R (R Z7121 u44 44) u108 108),Z1949,Z1949⟩,Z2992⟩,⟨⟨Z491,(R (R Z4607 u56 56) u120 120),Z491,Z491⟩,⟨Z1390,Z5511,Z1390,Z1390⟩,⟨Z2172,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2172,Z2172⟩,Z3393⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5017 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5674,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2421 109),(R (R Z7779 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1015 u24 24),Z5229,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1800,(R (R Z6849 u44 44) u108 108),Z1800,Z1800⟩,Z2734⟩,⟨⟨(R Z297 u72 72),Z4427,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u88 Z1238 88),(R (R Z5399 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1976,(R (R Z7199 u16 16) u80 80),Z1976,Z1976⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z509,(R (R Z4714 u56 56) u120 120),Z509,Z509⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z7475 u16 16) u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3455⟩,⟨⟨Z741,Z5066,Z741,Z741⟩,⟨(R u93 Z1531 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2510 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z5261,Z1039,Z1039⟩,⟨Z1837,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1837,Z1837⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z352 u103 103),Z4487,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1309,Z5433,Z1309,Z1309⟩,⟨(R u39 Z2035 39),Z7375,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z546,Z4941,Z546,Z546⟩,⟨(R u60 Z1431 60),(R (R Z5594 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),(R (R Z7549 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3510⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5106,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2529 49),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,Z5158,Z957,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z190 u72 72),Z4278,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1132 88),Z5322,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1905 109),Z7062,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2957 60)⟩,⟨⟨Z469,(R (R Z4573 u56 56) u120 120),Z469,Z469⟩,⟨Z1356,Z5476,Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3323⟩,⟨⟨(R Z586 u16 16),Z4986,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1469 29),Z5638,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R (R Z7715 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4095,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨Z1753,Z6807,Z1753,Z1753⟩,Z2670⟩,⟨⟨(R u8 Z263 8),Z4370,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1177 88),(R (R Z5359 u56 56) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1957,Z7148,Z1957,Z1957⟩,(R Z2996 u124 124)⟩,⟨⟨Z497,Z4655,Z497,Z497⟩,⟨Z1396,(R (R Z5517 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2182,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2182,Z2182⟩,Z3399⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5027,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),Z5691,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R Z7799 u44 44) u108 108),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4147,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1021 88),Z5235,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1815,(R (R Z6866 u44 44) u108 108),Z1815,Z1815⟩,Z2768⟩,⟨⟨(R u8 Z305 8),Z4442,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R Z5408 u56 56) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u39 Z1984 39),Z7281,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u60 Z3054 60)⟩,⟨⟨Z518,Z4910,Z518,Z518⟩,⟨(R u60 Z1417 60),Z5552,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,(R (R Z7484 u16 16) u80 80),Z2230,Z2230⟩,Z3462⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5076,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1535 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2514 113),Z3756⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4203,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u93 Z1076 93),Z5270,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R (R Z6944 u16 16) u80 80),Z1848,Z1848⟩,(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨(R u8 Z366 8),(R (R Z4500 u56 56) u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1328,Z5438,Z1328,Z1328⟩,⟨(R u8 Z2043 8),(R (R Z7400 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3202⟩,⟨⟨Z551,Z4952,Z551,Z551⟩,⟨Z1441,(R (R Z5604 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2315 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩,⟨⟨Z900,Z5113,Z900,Z900⟩,⟨(R u93 Z1591 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2550 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,Z5163,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1136 88),Z5335,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1924,(R (R Z7073 u16 16) u80 80),Z1924,Z1924⟩,(R u60 Z2962 60)⟩,⟨⟨Z476,Z4582,Z476,Z476⟩,⟨Z1360,(R (R Z5490 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2157 u44 44),(R (R Z7442 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3335⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4996,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R (R Z7741 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4107 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,Z5213,Z997,Z997⟩,⟨Z1760,Z6830,Z1760,Z1760⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z283,Z4395,Z283,Z283⟩,⟨(R u88 Z1181 88),Z5371,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1966,Z7164,Z1966,Z1966⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z501,Z4666,Z501,Z501⟩,⟨Z1403,Z5525,Z1403,Z1403⟩,⟨(R Z2186 u108 108),(R (R Z7465 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3427⟩,⟨⟨Z714,(R (R Z5047 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1507 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u128 Z2469 128),(R (R Z7821 u44 44) u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1027 88),Z5240,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1821,Z6906,Z1821,Z1821⟩,Z2778⟩,⟨⟨(R u39 Z320 39),(R (R Z4453 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1260 29),Z5420,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z7296 u16 16) u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z536,(R (R Z4917 u56 56) u120 120),Z536,Z536⟩,⟨(R u60 Z1422 60),Z5567,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2235,Z7495,Z2235,Z2235⟩,Z3467⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5084 u56 56) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2518 113),Z3761⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4218,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1091,(R (R Z5281 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1856,(R (R Z6985 u44 44) u108 108),Z1856,Z1856⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4527,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1333,Z5447,Z1333,Z1333⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7408 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z557,(R (R Z4962 u56 56) u120 120),Z557,Z557⟩,⟨Z1447,Z5612,Z1447,Z1447⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7605 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3566⟩,⟨⟨Z920,(R (R Z5123 u56 56) u120 120),Z920,Z920⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5848 u56 56) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2554 113),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,(R (R Z5134 u56 56) u120 120),Z930,Z930⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6716 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2574⟩,⟨⟨Z177,(R (R Z4239 u56 56) u120 120),Z177,Z177⟩,⟨(R Z1116 u24 24),(R (R Z5299 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z7016 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z440 65),Z4546,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5455,Z1343,Z1343⟩,⟨Z2083,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z2083,Z2083⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z562,Z4973,Z562,Z562⟩,⟨Z1460,Z5620,Z1460,Z1460⟩,⟨(R u45 Z2333 45),Z7624,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z981,(R (R Z5188 u56 56) u120 120),Z981,Z981⟩,⟨Z1727,(R (R Z6788 u16 16) u80 80),Z1727,Z1727⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z239 65),Z4346,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,(R (R Z5348 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1943,(R (R Z7079 u16 16) u80 80),Z1943,Z1943⟩,Z2989⟩,⟨⟨Z486,Z4603,Z486,Z486⟩,⟨Z1383,(R (R Z5504 u56 56) u120 120),Z1383,Z1383⟩,⟨(R Z2162 u44 44),(R (R Z7448 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3352⟩,⟨⟨(R Z612 u80 80),(R (R Z5008 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z5661,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),(R (R Z7769 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5224,Z1005,Z1005⟩,⟨(R u39 Z1770 39),Z6835,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z294 u72 72),Z4415,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1228 88),(R (R Z5386 u56 56) u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1972,(R (R Z7192 u16 16) u80 80),Z1972,Z1972⟩,Z3041⟩,⟨⟨Z506,(R (R Z4695 u56 56) u120 120),Z506,Z506⟩,⟨Z1409,Z5532,Z1409,Z1409⟩,⟨Z2205,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z2205,Z2205⟩,Z3451⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5060,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),Z5718,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2507 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4176 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1033 88),Z5252,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1830,(R (R Z6935 u16 16) u80 80),Z1830,Z1830⟩,(R Z2783 u120 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4463,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5429,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),(R (R Z7355 u44 44) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z543,(R (R Z4933 u56 56) u120 120),Z543,Z543⟩,⟨(R u60 Z1428 60),(R (R Z5577 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2240 u108 108),(R (R Z7532 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5098 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5781,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2524 49),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z5146,Z934,Z934⟩,⟨(R u128 (R u88 Z1647 88) 128),Z6737,(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,(R u49 Z2588 49)⟩,⟨⟨Z187,Z4254,Z187,Z187⟩,⟨(R u88 Z1124 88),Z5315,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1871,Z7057,Z1871,Z1871⟩,Z2946⟩,⟨⟨(R Z455 u77 77),Z4564,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,(R (R Z5469 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3318⟩,⟨⟨Z567,Z4979,Z567,Z567⟩,⟨(R Z1464 u124 124),Z5633,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2337 45),(R (R Z7712 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z5202,Z985,Z985⟩,⟨Z1750,Z6795,Z1750,Z1750⟩,(R u60 Z2648 60)⟩,⟨⟨(R u8 Z259 8),(R (R Z4356 u56 56) u120 120),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R Z1172 u24 24),Z5356,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z7125,Z1951,Z1951⟩,(R Z2993 u124 124)⟩,⟨⟨Z492,(R (R Z4608 u56 56) u120 120),Z492,Z492⟩,⟨Z1393,Z5512,Z1393,Z1393⟩,⟨Z2179,(R (R Z7455 u16 16) u80 80),Z2179,Z2179⟩,Z3394⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5019,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7780 u44 44) u108 108),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1016 88),Z5230,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1812 u103 103),(R (R Z6856 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2754⟩,⟨⟨(R Z299 u72 72),Z4430,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5401,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u39 Z1978 39),Z7246,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z510,(R (R Z4715 u56 56) u120 120),Z510,Z510⟩,⟨Z1413,(R (R Z5538 u56 56) u120 120),Z1413,Z1413⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7476 u16 16) u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3456⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5067,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1532 93),Z5736,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2511 113),Z3738⟩⟩,⟨⟨⟨Z139,Z4198,Z139,Z139⟩,⟨Z1042,Z5262,Z1042,Z1042⟩,⟨(R Z1843 u44 44),(R (R Z6941 u16 16) u80 80),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2787⟩,⟨⟨(R u8 Z354 8),Z4492,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1321,Z5434,Z1321,Z1321⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z7377 u44 44) u108 108),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R u128 Z3195 128)⟩,⟨⟨Z547,Z4942,Z547,Z547⟩,⟨(R u60 Z1432 60),Z5598,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z7554,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5108,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5800,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2531 49),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5159,Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6772 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z192 u72 72),Z4296,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1133 88),(R (R Z5323 u56 56) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1906 109),(R (R Z7068 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2958 60)⟩,⟨⟨Z471,(R (R Z4574 u56 56) u120 120),Z471,Z471⟩,⟨Z1357,(R (R Z5477 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2133,(R (R Z7439 u16 16) u80 80),Z2133,Z2133⟩,Z3331⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4987 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1470 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R (R Z7716 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,Z5208,Z991,Z991⟩,⟨Z1755,Z6810,Z1755,Z1755⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z267,Z4373,Z267,Z267⟩,⟨(R u88 Z1178 88),Z5363,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1960,(R (R Z7152 u44 44) u108 108),Z1960,Z1960⟩,Z2997⟩,⟨⟨Z498,Z4656,Z498,Z498⟩,⟨Z1400,Z5519,Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R (R Z7462 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3417⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5038 u56 56) u120 120),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),Z5693,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R Z7800 u44 44) u108 108),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1022 88),Z5236,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1817 u103 103),(R (R Z6867 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2769⟩,⟨⟨(R u8 Z308 8),Z4443,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R Z5413 u56 56) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u39 Z1987 39),Z7290,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u60 Z3056 60)⟩,⟨⟨Z519,Z4911,Z519,Z519⟩,⟨Z1419,Z5554,Z1419,Z1419⟩,⟨Z2231,(R (R Z7486 u16 16) u80 80),Z2231,Z2231⟩,Z3463⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5077,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1536 93),Z5754,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2515 113),Z3758⟩⟩,⟨⟨⟨(R u8 Z153 8),Z4210,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u93 Z1077 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R (R Z6952 u44 44) u108 108),Z1850,Z1850⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4507,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1329,(R (R Z5439 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u8 Z2045 8),(R (R Z7403 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z3209 u125 125)⟩,⟨⟨Z554,Z4954,Z554,Z554⟩,⟨Z1442,Z5606,Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z7582,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3543⟩,⟨⟨Z906,Z5116,Z906,Z906⟩,⟨(R u93 Z1593 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2551 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R Z5174 u56 56) u120 120),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),(R (R Z5336 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1930,(R (R Z7074 u16 16) u80 80),Z1930,Z1930⟩,Z2965⟩,⟨⟨Z478,Z4583,Z478,Z478⟩,⟨Z1368,Z5492,Z1368,Z1368⟩,⟨(R Z2158 u44 44),(R (R Z7444 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3337⟩,⟨⟨Z593,Z4997,Z593,Z593⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5653,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2361 109),(R (R Z7748 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4108 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,Z5216,Z998,Z998⟩,⟨Z1761,Z6831,Z1761,Z1761⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z290,(R (R Z4406 u56 56) u120 120),Z290,Z290⟩,⟨(R u88 Z1183 88),Z5373,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1967,Z7167,Z1967,Z1967⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z502,Z4667,Z502,Z502⟩,⟨Z1404,Z5526,Z1404,Z1404⟩,⟨Z2187,(R (R Z7466 u16 16) u80 80),Z2187,Z2187⟩,Z3432⟩,⟨⟨Z715,(R (R Z5052 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1508 29),Z5708,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u128 Z2475 128),(R (R Z7824 u44 44) u108 108),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4171,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1028 88),Z5241,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1822,(R (R Z6910 u44 44) u108 108),Z1822,Z1822⟩,Z2779⟩,⟨⟨Z340,(R (R Z4454 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1281 93),Z5421,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z7298 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z538,Z4919,Z538,Z538⟩,⟨(R u60 Z1423 60),(R (R Z5568 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2236 u108 108),Z7498,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3488⟩,⟨⟨(R Z776 u77 77),Z5088,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1556 29),Z5772,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2519 113),Z3762⟩⟩,⟨⟨⟨Z161,Z4219,Z161,Z161⟩,⟨Z1095,Z5283,Z1095,Z1095⟩,⟨Z1857,Z6990,Z1857,Z1857⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4531,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7409 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z558,Z4964,Z558,Z558⟩,⟨Z1450,(R (R Z5613 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2329,Z7606,Z2329,Z2329⟩,Z3570⟩,⟨⟨Z923,Z5125,Z923,Z923⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5853 u56 56) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2555 113),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,Z5139,Z931,Z931⟩,⟨(R u128 Z1639 128),Z6720,(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u49 Z2577 49)⟩,⟨⟨Z181,(R (R Z4240 u56 56) u120 120),Z181,Z181⟩,⟨(R Z1117 u24 24),(R (R Z5303 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z7017 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z441 65),Z4547,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,Z5457,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z563,Z4974,Z563,Z563⟩,⟨(R Z1461 u124 124),(R (R Z5621 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2334 45),Z7695,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z5194,Z982,Z982⟩,⟨Z1735,(R (R Z6790 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z244 u77 77),Z4351,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1167,Z5350,Z1167,Z1167⟩,⟨Z1946,(R (R Z7080 u16 16) u80 80),Z1946,Z1946⟩,Z2990⟩,⟨⟨Z488,(R (R Z4605 u56 56) u120 120),Z488,Z488⟩,⟨Z1388,Z5509,Z1388,Z1388⟩,⟨Z2170,(R (R Z7450 u16 16) u80 80),Z2170,Z2170⟩,Z3357⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5010,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5666,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R (R Z7776 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3674⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,⟨Z1009,Z5226,Z1009,Z1009⟩,⟨Z1789,Z6840,Z1789,Z1789⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z295 u72 72),Z4422,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1229 88),Z5388,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1974,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1974,Z1974⟩,Z3045⟩,⟨⟨Z507,(R (R Z4696 u56 56) u120 120),Z507,Z507⟩,⟨Z1410,Z5533,Z1410,Z1410⟩,⟨Z2209,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2209,Z2209⟩,Z3452⟩,⟨⟨(R Z722 u77 77),Z5062,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1529 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2508 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4183,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1034 88),(R (R Z5254 u56 56) u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1831,(R (R Z6936 u16 16) u80 80),Z1831,Z1831⟩,(R Z2784 u120 120)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4471,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,Z5431,Z1304,Z1304⟩,⟨(R u39 Z2032 39),(R (R Z7363 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z544,Z4939,Z544,Z544⟩,⟨(R u60 Z1429 60),(R (R Z5582 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2298 45),(R (R Z7546 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5103,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5784 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2525 49),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5150,Z936,Z936⟩,⟨(R u128 (R u88 Z1650 88) 128),Z6742,(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z188 u72 72),Z4262,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1125 88),Z5317,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7060,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u60 Z2947 60)⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨Z1354,Z5474,Z1354,Z1354⟩,⟨(R u109 Z2116 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3319⟩,⟨⟨Z573,Z4980,Z573,Z573⟩,⟨(R Z1465 u124 124),(R (R Z5634 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z7713 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,Z5203,Z986,Z986⟩,⟨Z1751,(R (R Z6799 u44 44) u108 108),Z1751,Z1751⟩,(R Z2651 u56 56)⟩,⟨⟨(R u8 Z261 8),Z4362,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1173 u24 24),Z5357,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1954,(R (R Z7138 u44 44) u108 108),Z1954,Z1954⟩,(R Z2994 u124 124)⟩,⟨⟨Z495,Z4615,Z495,Z495⟩,⟨Z1394,Z5514,Z1394,Z1394⟩,⟨Z2180,(R (R Z7458 u16 16) u80 80),Z2180,Z2180⟩,Z3395⟩,⟨⟨Z671,Z5023,Z671,Z671⟩,⟨(R u29 Z1501 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z7788,Z2435,Z2435⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,(R (R Z5231 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1813 u103 103),Z6857,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2755 u56 56)⟩,⟨⟨Z300,Z4434,Z300,Z300⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5403,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u39 Z1980 39),(R (R Z7258 u44 44) u108 108),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R Z3049 u124 124)⟩,⟨⟨Z511,Z4904,Z511,Z511⟩,⟨Z1414,Z5540,Z1414,Z1414⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7480 u16 16) u80 80),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3458⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5069 u56 56) u120 120),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1533 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2512 113),Z3739⟩⟩,⟨⟨⟨Z141,Z4200,Z141,Z141⟩,⟨(R u29 Z1044 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R Z6942 u16 16) u80 80),Z1845,Z1845⟩,(R u63 (R u39 Z2801 39) 63)⟩,⟨⟨(R u8 Z357 8),(R (R Z4498 u56 56) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1322,Z5436,Z1322,Z1322⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z7379 u44 44) u108 108),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u128 Z3196 128)⟩,⟨⟨Z548,Z4947,Z548,Z548⟩,⟨(R u60 Z1433 60),Z5599,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2313 109),Z7555,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3531⟩,⟨⟨Z883,Z5109,Z883,Z883⟩,⟨(R u93 Z1582 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2532 49),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z959,Z5160,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z193 u72 72),(R (R Z4300 u56 56) u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1134 88),Z5329,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1917 109),(R (R Z7069 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z2959 60)⟩,⟨⟨Z472,(R (R Z4575 u56 56) u120 120),Z472,Z472⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨Z2136,(R (R Z7440 u16 16) u80 80),Z2136,Z2136⟩,Z3333⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4991,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1473 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z7720,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4105 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5209,Z992,Z992⟩,⟨Z1756,(R (R Z6811 u44 44) u108 108),Z1756,Z1756⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z281,Z4378,Z281,Z281⟩,⟨(R u88 Z1179 88),Z5364,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1962,(R (R Z7155 u44 44) u108 108),Z1962,Z1962⟩,(R Z2998 u124 124)⟩,⟨⟨Z499,(R (R Z4659 u56 56) u120 120),Z499,Z499⟩,⟨Z1401,Z5521,Z1401,Z1401⟩,⟨(R Z2184 u108 108),(R (R Z7463 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3422⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5042,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7801 u44 44) u108 108),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨Z1818,(R (R Z6886 u16 16) u80 80),Z1818,Z1818⟩,Z2770⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4451,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1254,Z5418,Z1254,Z1254⟩,⟨(R u39 Z1989 39),(R (R Z7293 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u60 Z3061 60)⟩,⟨⟨Z522,Z4914,Z522,Z522⟩,⟨(R u60 Z1420 60),(R (R Z5555 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2232,Z7490,Z2232,Z2232⟩,Z3464⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5081,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1553,(R (R Z5757 u56 56) u120 120),Z1553,Z1553⟩,(R u113 Z2516 113),Z3759⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4211,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1082 93),Z5275,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R (R Z6964 u44 44) u108 108),Z1851,Z1851⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4508,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,⟨(R u8 Z2048 8),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z555,Z4959,Z555,Z555⟩,⟨Z1444,Z5610,Z1444,Z1444⟩,⟨(R u109 Z2319 109),Z7585,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3563⟩,⟨⟨Z907,Z5117,Z907,Z907⟩,⟨(R Z1604 u127 127),(R (R Z5843 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2552 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z5176,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6785 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z5340,Z1139,Z1139⟩,⟨Z1936,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1936,Z1936⟩,Z2978⟩,⟨⟨Z479,Z4594,Z479,Z479⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨(R Z2159 u44 44),(R (R Z7445 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3339⟩,⟨⟨Z594,(R (R Z4998 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1484 93),Z5654,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R (R Z7751 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R Z5218 u56 56) u120 120),Z999,Z999⟩,⟨Z1762,(R (R Z6832 u44 44) u108 108),Z1762,Z1762⟩,(R u49 Z2682 49)⟩,⟨⟨Z291,(R (R Z4407 u56 56) u120 120),Z291,Z291⟩,⟨(R u88 Z1184 88),(R (R Z5378 u56 56) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1968,(R (R Z7188 u16 16) u80 80),Z1968,Z1968⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z503,(R (R Z4678 u56 56) u120 120),Z503,Z503⟩,⟨Z1406,Z5527,Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3433⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5057,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),Z5712,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7828 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4173 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z5242,Z1029,Z1029⟩,⟨Z1824,Z6911,Z1824,Z1824⟩,Z2780⟩,⟨⟨Z343,(R (R Z4455 u56 56) u120 120),Z343,Z343⟩,⟨(R u93 Z1286 93),Z5424,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z539,Z4921,Z539,Z539⟩,⟨Z1425,Z5570,Z1425,Z1425⟩,⟨(R Z2237 u108 108),(R (R Z7515 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5090,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5775 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2521 113),Z3763⟩⟩,⟨⟨⟨Z165,Z4227,Z165,Z165⟩,⟨Z1101,(R (R Z5294 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1860,(R (R Z6994 u44 44) u108 108),Z1860,Z1860⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4535,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1336,Z5449,Z1336,Z1336⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7412 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z559,Z4967,Z559,Z559⟩,⟨Z1451,Z5615,Z1451,Z1451⟩,⟨(R u45 Z2330 45),(R (R Z7612 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩,⟨⟨Z926,Z5127,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5858 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2556 113),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z5141,Z932,Z932⟩,⟨(R u128 (R u88 Z1641 88) 128),Z6732,(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,(R u49 Z2578 49)⟩,⟨⟨Z182,Z4246,Z182,Z182⟩,⟨(R Z1119 u24 24),(R (R Z5308 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u108 108),Z7025,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z446 65),Z4555,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5460 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u45 Z2090 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z564,(R (R Z4975 u56 56) u120 120),Z564,Z564⟩,⟨(R Z1462 u124 124),Z5623,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z7698 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,Z5195,Z983,Z983⟩,⟨Z1736,(R (R Z6791 u16 16) u80 80),Z1736,Z1736⟩,Z2626⟩,⟨⟨Z247,(R (R Z4354 u56 56) u120 120),Z247,Z247⟩,⟨(R Z1169 u24 24),Z5352,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,Z7120,Z1948,Z1948⟩,Z2991⟩,⟨⟨Z489,(R (R Z4606 u56 56) u120 120),Z489,Z489⟩,⟨Z1389,Z5510,Z1389,Z1389⟩,⟨Z2171,(R (R Z7453 u16 16) u80 80),Z2171,Z2171⟩,Z3392⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5014,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R (R Z7778 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1010 u24 24),Z5228,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1799,(R (R Z6841 u44 44) u108 108),Z1799,Z1799⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z296 u72 72),Z4426,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1232 88),Z5398,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1975,(R (R Z7196 u16 16) u80 80),Z1975,Z1975⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z508,Z4703,Z508,Z508⟩,⟨Z1411,Z5535,Z1411,Z1411⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z7474 u16 16) u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3454⟩,⟨⟨Z724,Z5064,Z724,Z724⟩,⟨(R u93 Z1530 93),Z5723,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2509 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4184,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z5259,Z1035,Z1035⟩,⟨Z1834,(R (R Z6938 u16 16) u80 80),Z1834,Z1834⟩,Z2785⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4486,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z7370 u44 44) u108 108),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z545,Z4940,Z545,Z545⟩,⟨Z1430,Z5587,Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5104,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5796,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2526 49),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R (R Z5153 u56 56) u120 120),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z189 u72 72),Z4270,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1128,Z5320,Z1128,Z1128⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7061 u44 44) u108 108),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u60 Z2950 60)⟩,⟨⟨Z466,Z4572,Z466,Z466⟩,⟨Z1355,Z5475,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3320⟩,⟨⟨Z579,Z4981,Z579,Z579⟩,⟨(R u29 Z1468 29),Z5636,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),(R (R Z7714 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3618⟩⟩,⟨⟨⟨Z61,Z4079,Z61,Z61⟩,⟨Z988,(R (R Z5204 u56 56) u120 120),Z988,Z988⟩,⟨Z1752,Z6800,Z1752,Z1752⟩,Z2664⟩,⟨⟨(R u8 Z262 8),Z4363,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 Z1175 88),Z5358,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1956,(R (R Z7145 u44 44) u108 108),Z1956,Z1956⟩,(R Z2995 u124 124)⟩,⟨⟨Z496,Z4651,Z496,Z496⟩,⟨Z1395,Z5516,Z1395,Z1395⟩,⟨Z2181,(R (R Z7459 u16 16) u80 80),Z2181,Z2181⟩,Z3397⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5025 u56 56) u120 120),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z7797 u44 44) u108 108),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1020 88),Z5233,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1814 u103 103),(R (R Z6863 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2757 u56 56)⟩,⟨⟨(R u8 Z302 8),Z4436,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z5404 u56 56) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u39 Z1983 39),(R (R Z7275 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z512,Z4907,Z512,Z512⟩,⟨Z1416,(R (R Z5547 u56 56) u120 120),Z1416,Z1416⟩,⟨Z2229,(R (R Z7481 u16 16) u80 80),Z2229,Z2229⟩,Z3460⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5074,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1534 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2513 113),Z3741⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4202,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1070 93),Z5266,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R (R Z6943 u16 16) u80 80),Z1847,Z1847⟩,(R u63 (R u39 Z2804 39) 63)⟩,⟨⟨(R u8 Z360 8),(R (R Z4499 u56 56) u120 120),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1327,Z5437,Z1327,Z1327⟩,⟨Z2041,(R (R Z7398 u16 16) u80 80),Z2041,Z2041⟩,(R u128 Z3197 128)⟩,⟨⟨Z550,(R (R Z4948 u56 56) u120 120),Z550,Z550⟩,⟨Z1440,Z5601,Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z7580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨Z894,(R (R Z5111 u56 56) u120 120),Z894,Z894⟩,⟨(R u93 Z1590 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2549 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R (R Z5161 u56 56) u120 120),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u1 Z195 1),Z4306,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1135 88),Z5330,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1920 u103 103),(R (R Z7071 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z2961 60)⟩,⟨⟨Z475,(R (R Z4576 u56 56) u120 120),Z475,Z475⟩,⟨Z1359,Z5488,Z1359,Z1359⟩,⟨Z2156,(R (R Z7441 u16 16) u80 80),Z2156,Z2156⟩,Z3334⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4992,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1474 29),Z5645,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),(R (R Z7734 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4106 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5210,Z993,Z993⟩,⟨Z1759,Z6812,Z1759,Z1759⟩,(R Z2678 u124 124)⟩,⟨⟨Z282,Z4386,Z282,Z282⟩,⟨(R u88 Z1180 88),(R (R Z5369 u56 56) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1963,(R (R Z7156 u44 44) u108 108),Z1963,Z1963⟩,Z2999⟩,⟨⟨Z500,(R (R Z4660 u56 56) u120 120),Z500,Z500⟩,⟨Z1402,Z5523,Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R (R Z7464 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3424⟩,⟨⟨(R Z696 u13 13),(R (R Z5043 u56 56) u120 120),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1506 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z7820 u44 44) u108 108),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1026 88),Z5238,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1819,Z6890,Z1819,Z1819⟩,Z2777⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4452,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1255 29),Z5419,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1996 39),(R (R Z7294 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z3067 60)⟩,⟨⟨Z531,Z4915,Z531,Z531⟩,⟨Z1421,Z5557,Z1421,Z1421⟩,⟨Z2233,(R (R Z7494 u44 44) u108 108),Z2233,Z2233⟩,Z3465⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5083,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5759,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2517 113),Z3760⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4215,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1083 93),Z5279,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z6984,Z1854,Z1854⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4519,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1332,Z5443,Z1332,Z1332⟩,⟨Z2067,(R (R Z7405 u16 16) u80 80),Z2067,Z2067⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z556,Z4960,Z556,Z556⟩,⟨Z1445,Z5611,Z1445,Z1445⟩,⟨(R u109 Z2322 109),Z7586,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3564⟩,⟨⟨Z908,Z5118,Z908,Z908⟩,⟨Z1606,Z5845,Z1606,Z1606⟩,(R u113 Z2553 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R (R Z5179 u56 56) u120 120),Z979,Z979⟩,⟨Z1712,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1712,Z1712⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z5341,Z1140,Z1140⟩,⟨Z1937,(R (R Z7077 u16 16) u80 80),Z1937,Z1937⟩,Z2979⟩,⟨⟨Z483,Z4595,Z483,Z483⟩,⟨Z1370,(R (R Z5495 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2160 u44 44),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3341⟩,⟨⟨Z599,Z5002,Z599,Z599⟩,⟨(R u93 Z1485 93),Z5657,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R (R Z7752 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5222,Z1003,Z1003⟩,⟨Z1763,Z6833,Z1763,Z1763⟩,(R u113 Z2713 113)⟩,⟨⟨Z292,(R (R Z4408 u56 56) u120 120),Z292,Z292⟩,⟨Z1186,Z5380,Z1186,Z1186⟩,⟨Z1969,(R (R Z7189 u16 16) u80 80),Z1969,Z1969⟩,(R u60 Z3009 60)⟩,⟨⟨Z504,(R (R Z4679 u56 56) u120 120),Z504,Z504⟩,⟨Z1407,(R (R Z5528 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2189,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z2189,Z2189⟩,Z3434⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5058,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R (R Z7830 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4174 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R (R Z5243 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1825,(R (R Z6932 u16 16) u80 80),Z1825,Z1825⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z347 u72 72),(R (R Z4456 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),Z5425,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z7304 u16 16) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z541,Z4923,Z541,Z541⟩,⟨(R u60 Z1426 60),Z5572,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2238 u108 108),Z7516,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5091,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5777,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2522,Z3764⟩⟩,⟨⟨⟨Z175,Z4231,Z175,Z175⟩,⟨Z1102,Z5296,Z1102,Z1102⟩,⟨Z1863,(R (R Z7002 u44 44) u108 108),Z1863,Z1863⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4538 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,(R (R Z5450 u56 56) u120 120),Z1337,Z1337⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7414 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u128 Z3306 128)⟩,⟨⟨Z560,Z4969,Z560,Z560⟩,⟨Z1453,Z5618,Z1453,Z1453⟩,⟨(R u45 Z2331 45),(R (R Z7616 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩,⟨⟨Z927,Z5132,Z927,Z927⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5864 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2557 113),Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28194 ok28194)
