import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 1153049061244076102) (lf 57349)) (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 11953940559313576148996) (lf 1130494775464869902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 8707908112678497615880) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122313) (lf 774708756708950046) (lf 1122313) (lf 1122313)) (node (lf 15637733541) (lf 8265042150715703230492) (lf 15637733541) (lf 15637733541)) (node (lf 1925323) (lf 13154607172) (lf 1925323) (lf 1925323)) (node (lf 7315726417) (lf 114359142055956) (lf 7315726417) (lf 7315726417))) (node (node (lf 96216999387271) (lf 954863187500105782) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 138002668585016) (lf 65426915254343) (lf 65426915254343)) (node (lf 3227907) (lf 11006312484) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 6715389541134645952528) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 117660629778496) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 1130533264412213352) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 878307490117713936) (lf 1062977062656868440) (lf 1204363)) (node (lf 10551960982613777399830) (lf 123155503644696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736542807803314182) (lf 1130538755930636302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 129751768203276) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 783720904101576748) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772016811) (lf 7379481342685233922078) (lf 15772016811) (lf 15772016811)) (node (lf 1071978771065159878) (lf 16375832692) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7852564533) (lf 8560172037099036901396) (lf 7852564533) (lf 7852564533))) (node (node (lf 44531361898509) (lf 13423370312) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 7084369475098456277038) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 1130531062973005892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 129753513033766) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 98965710602256) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 10402988040) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 76974940848136) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195219) (lf 7674728331454972461094) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630814725) (lf 819738699561877528) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 7084324429206577840156) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 1130533258775068692) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 108861181181966) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 1008900885470511148) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 7379562407478526738462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1062939682415673380) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 134150485868566) (lf 16577880247) (lf 16577880247))) (node (node (lf 114358941221000) (lf 1008922877850550356) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339772698647) (lf 7896161322331974303790) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 1130531063107223622) (lf 778323) (lf 778323)) (node (lf 3490079) (lf 114362363281476) (lf 3490079) (lf 3490079))) (node (node (lf 118208171532423) (lf 116557896908816) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 1130537656016338952) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885)) (node (lf 3490145) (lf 1044949469739221048) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543626759) (lf 878288799225069596) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 1130531059885998102) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906717868) (lf 891790797451083790) (lf 15906717868) (lf 15906717868))) (node (node (lf 774698310208405636) (lf 878307492533633076) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 7379481350381815316524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 91269867700262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 208914994790492) (lf 7674728322658879438870) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 46731190509573) (lf 7084252365015470014480) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1130533262801600592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424565) (lf 129756331606096) (lf 3424565) (lf 3424565))) (node (node (lf 31337759285257) (lf 8264852997332330070040) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922748) (lf 85221547114508) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181)) (node (lf 3162487) (lf 1153035866970128452) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 155659) (lf 107214463729699) (lf 1044949469739286608) (lf 155659)) (node (lf 10478164998020038606860) (lf 100065759117336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 1130511268139532302) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205138888510980100) (lf 819744752982736926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15570616484) (lf 7896161312436369653788) (lf 15570616484) (lf 15570616484)) (node (lf 16040730827) (lf 16845946950) (lf 16040730827) (lf 16040730827)) (node (lf 7986913395) (lf 134150351650836) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745239183) (lf 900827140743299136) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 109962706092076) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 138004547862584) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 11006574628) (lf 3326211) (lf 3326211))) (node (node (lf 7822230220957885309074) (lf 7822194185559232315408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466523) (lf 8265105220901695832128) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 1108013062084804712) (lf 1843423) (lf 1843423)) (node (lf 3342661) (lf 135256305746036) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 13087408144) (lf 140753326932056) (lf 1597587)) (node (lf 122606218043535) (lf 6420178592157042720796) (lf 122606218043535) (lf 122606218043535)) (node (lf 118210990497927) (lf 1130493676355878932) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 738667310608580620) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 819749693805658147) (lf 13490069641) (lf 13490069641)) (node (lf 7315234859) (lf 8264925058224903012382) (lf 7315234859) (lf 7315234859)) (node (lf 1071978771065127054) (lf 2097179) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443662517) (lf 936830092259754004) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140957193) (lf 963880284506996808) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 7896026214343152943150) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 1130534361507938372) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 17181229094) (lf 3277077) (lf 3277077))) (node (node (lf 100615582834835) (lf 7379517363785671557136) (lf 100615582834835) (lf 100615582834835)) (node (lf 499741) (lf 137997836550152) (lf 499741) (lf 499741)) (node (lf 140752589668560) (lf 81372987424776) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408215) (lf 936839987864404006) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 900803493190197272) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 7895981168451274506268) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874309) (lf 1130538756333289492) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888517) (lf 864786796906020910) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 8265006123018195828766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 1130537657895387172) (lf 14295916691) (lf 14295916691)) (node (lf 1112522164304265398) (lf 738672806019235862) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161191059) (lf 6420151563962208682000) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 1130534361642156102) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 134153572876356) (lf 3227941) (lf 3227941))) (node (node (lf 7895918115861830975622) (lf 6346382606463792283672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516143) (lf 698139315498287116) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887)) (node (lf 3228003) (lf 17180590136) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4764917767) (lf 878297595318222876) (lf 4764917767) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 7084369465202851627036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035269) (lf 1130537656955863062) (lf 128107132035269) (lf 128107132035269)) (node (lf 909419) (lf 1062927584633487374) (lf 909419) (lf 909419))) (node (node (lf 1171471) (lf 954862087988478004) (lf 1171471) (lf 1171471)) (node (lf 4362461229) (lf 8264925065921484406828) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319253) (lf 1062940781927301158) (lf 134704470319253) (lf 134704470319253)) (node (lf 1711431637323710524) (lf 891795195497594902) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99516071190675) (lf 8264843985735028801552) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 8265006136212335362102) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 1130537660848177232) (lf 6510321693) (lf 6510321693)) (node (lf 3211577) (lf 17181573200) (lf 3211577) (lf 3211577))) (node (node (lf 84122774184073) (lf 7084324427007554584600) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 1071941932861472780) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1153029265873731592) (lf 7315693605) (lf 7315693605)) (node (lf 3342711) (lf 8707908145663846449220) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 140751447720016) (lf 1138821)) (node (lf 846763051944411276) (lf 105563317338136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954873085387358340) (lf 137998239465486) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986864231) (lf 90169349013516) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432583) (lf 878307491057238046) (lf 84122371432583) (lf 84122371432583)) (node (lf 15570600072) (lf 6715389548831227346974) (lf 15570600072) (lf 15570600072)) (node (lf 14027382927) (lf 1269848) (lf 14027382927) (lf 14027382927)) (node (lf 16443662515) (lf 7231871355800711905300) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 13087801408) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 7896161321232462676012) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 138005219033144) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 134151425392676) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 7379481334988652527632) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 117661971955796) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 1130534364192292972) (lf 1826975) (lf 1826975)) (node (lf 3260743) (lf 140748494667812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 1008895936393117712) (lf 1153051262549065832) (lf 1409359877)) (node (lf 999903581552459918) (lf 7379409283991684235292) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 882790749048438804) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 6124994650483552600078) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 864785690951942188) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 98966650126366) (lf 7315234829) (lf 7315234829)) (node (lf 53331750363153) (lf 90170355810340) (lf 53331750363153) (lf 53331750363153)) (node (lf 1103514964915290292) (lf 140747421188116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114908697059469) (lf 14362001475) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675319574692) (lf 7896071250339426730030) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348761) (lf 1130538759554515012) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375389) (lf 720952) (lf 3375389) (lf 3375389))) (node (node (lf 118208171548823) (lf 8264961079325340647440) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 1130512367248523272) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 7305586267904576503816) (lf 827459) (lf 827459)) (node (lf 3359067) (lf 891820483057057848) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 7084333436405832597532) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 747682760361295894) (lf 57729259970569) (lf 57729259970569)) (node (lf 893035) (lf 738668410120208398) (lf 893035) (lf 893035))) (node (node (lf 95117487743115) (lf 900827139535339566) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468967) (lf 117658348077086) (lf 7449468967) (lf 7449468967)) (node (lf 8929188018558074372242) (lf 140754334023716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985321) (lf 747680007421476886) (lf 17248985321) (lf 17248985321))) (node (node (lf 1220629) (lf 7379382255796850196496) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 109963242962996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 13288276038) (lf 3162407) (lf 3162407))) (node (node (lf 7896026205551422750854) (lf 7084252369413516525592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 738675560435449868) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1153011673687425032) (lf 1925315) (lf 1925315)) (node (lf 3178857) (lf 8707755023276515573828) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208302727) (lf 878307490923020316) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 7379562406379015110684) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 11007123492) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911023) (lf 1153055654555844622) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750411) (lf 1008905283517022260) (lf 25840603750411) (lf 25840603750411)) (node (lf 532527) (lf 7822230229749414133804) (lf 532527) (lf 532527)) (node (lf 1098999269653364932) (lf 1130537658029604902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 210014103650366) (lf 1153035863883120662) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117110136283283) (lf 6715326490739862650896) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 123157516910646) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 138004547862616) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 16375513176) (lf 3506491) (lf 3506491))) (node (node (lf 84122707067016) (lf 8264916047727113371672) (lf 84122707067016) (lf 84122707067016)) (node (lf 680003) (lf 140747891376140) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8707754990291166740488) (lf 15906709733) (lf 15906709733)) (node (lf 3375485) (lf 936857580050448454) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 810737552788455440) (lf 8781713142954398154832) (lf 1138823)) (node (lf 8117414155484147122316) (lf 109961363914776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1071941932995690510) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 108861046964236) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004103) (lf 954852741804097566) (lf 13490004103) (lf 13490004103)) (node (lf 11745468587) (lf 8264916051025648255006) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 15838961772) (lf 16040681671) (lf 16040681671)) (node (lf 9224480056519836713138) (lf 936830091722686484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6420178585566483398790) (lf 954870336271843392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 1130517868833275972) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 107763280150566) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 8264925050528321617936) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575917) (lf 698134917183275016) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1108016360619688046) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457353) (lf 1062939679261392932) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 774708756306296856) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 8264852999531353325596) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 936833944576983060) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 90169483231246) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 11544059948) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 7084369466302363254814) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399313) (lf 1130512369127571492) (lf 14027399313) (lf 14027399313)) (node (lf 7986798679) (lf 108861718052886) (lf 7986798679) (lf 7986798679))) (node (node (lf 936828446616682632) (lf 15033983072) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098981675319459988) (lf 8265042160611307880494) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48933972287513) (lf 1130517868967493702) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522845) (lf 16375513144) (lf 3522845) (lf 3522845))) (node (node (lf 100615985488019) (lf 8265006115321614434320) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 1062934733338279944) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 1153003977105915912) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 1107993268392067128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 963853888912908312) (lf 1006706695) (lf 1006706695)) (node (lf 15369412773) (lf 7895990175650529263644) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 936833944711200790) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 936826793187803150) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 963865988708352046) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 8265105202209998159902) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 891803996086911014) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181868264) (lf 936831191234314262) (lf 17181868264) (lf 17181868264))) (node (node (lf 29139004497941) (lf 6346382602065745772560) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 117659824472116) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403)) (node (lf 3309863) (lf 135253218738246) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346069) (lf 6420178589958019465240) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144030826654) (lf 882790748511567884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8929278100447367282850) (lf 936823494652919816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 8560226106682844512324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 8265006121918684200988) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249747592) (lf 458779) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909421) (lf 91269397528596) (lf 909421) (lf 909421))) (node (node (lf 87420906365067) (lf 864791188510081078) (lf 87420906365067) (lf 87420906365067)) (node (lf 368657) (lf 7822239236948668891180) (lf 368657) (lf 368657)) (node (lf 9003002017000365523092) (lf 138001863180344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 1153049058022850582) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190661) (lf 7822131135164449013776) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548459) (lf 7822320312737077985344) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 138005219033176) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 135255500439656) (lf 3408193) (lf 3408193))) (node (node (lf 253979) (lf 95667712540696) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 10403037198) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1153035862943596552) (lf 16443613413) (lf 16443613413)) (node (lf 3506557) (lf 1044943972181147718) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 1153051260267364422) (lf 155653)) (node (lf 1286173) (lf 7822230218754297856024) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 85221681070094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1153051256106614792) (lf 15369543845) (lf 15369543845))) (node (node (lf 40133852274697) (lf 783715955963707422) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637733513) (lf 116558702215196) (lf 15637733513) (lf 15637733513)) (node (lf 1663115) (lf 16845930564) (lf 1663115) (lf 1663115)) (node (lf 893033) (lf 9932832788) (lf 893033) (lf 893033))) (node (node (lf 9731956871) (lf 954863182198366262) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 7822284272944942678060) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 10402594872) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 107763145932836) (lf 3260675) (lf 3260675))) (node (node (lf 117110136348821) (lf 7084324422609508073488) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 123158187999296) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1071984265065775208) (lf 6376054815) (lf 6376054815)) (node (lf 3195205) (lf 17181802604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 9663963152) (lf 140753058463832) (lf 1335435)) (node (lf 10551960982613777399822) (lf 8265096191712208519192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821732469624815622) (lf 10403086356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 134149814779916) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004101) (lf 878297596391964716) (lf 13490004101) (lf 13490004101)) (node (lf 15771984011) (lf 95668115193886) (lf 15771984011) (lf 15771984011)) (node (lf 999913480043151502) (lf 16846323828) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852433461) (lf 9076680871163843870740) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973577) (lf 954873083104755784) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 7379517380278345973806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 1062957274601717828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244301) (lf 130853024677926) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 7822230214356251344912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499765) (lf 738675560167014408) (lf 499765) (lf 499765)) (node (lf 1153045214564942032) (lf 1152998479547695112) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375445) (lf 8707745999584586399782) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 864780748853870616) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 1071941933398343700) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 114358739402766) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 810743601377476654) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 105563719991326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102158438002440724053245970) (lf 1071946881670430756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 135249997512726) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 5756068777307456864272) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 8265096203806836424750) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 1062958374113345606) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522847) (lf 13154058308) (lf 3522847) (lf 3522847))) (node (node (lf 118209782210711) (lf 117657408552976) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 1130538755527983112) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 1062963868517138488) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 774708756574732316) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 7822230220953321111580) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1130533258909286422) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 936826793724870670) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 774704907479523466) (lf 900818886352986164) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 95669054717996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 137999850078246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 208914994790460) (lf 882787996242837526) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 46732801187861) (lf 7379400270195359711248) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 1071971070926241872) (lf 1810525) (lf 1810525)) (node (lf 3359031) (lf 130855843250256) (lf 3359031) (lf 3359031))) (node (node (lf 48929945329673) (lf 6420241640352802766872) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441922748) (lf 137998105247756) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 882780299661443080) (lf 7047258149) (lf 7047258149)) (node (lf 3211639) (lf 1044942872669519940) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 286739) (lf 1597475) (lf 1062963868517204048) (lf 286739)) (node (lf 85837127663780156267462668) (lf 7896026202248525037592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 891797947900542990) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 1153002877862707212) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205143286557491204) (lf 819741998096760862) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127554490237064) (lf 8265105201110486532124) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027415695) (lf 13959913552) (lf 14027415695) (lf 14027415695)) (node (lf 7986896979) (lf 135249863294996) (lf 7986896979) (lf 7986896979))) (node (node (lf 96217938911371) (lf 12885426211) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 116559775957036) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 130852286480440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935))) (node (node (lf 7822230218758660702340) (lf 6641611572038928285712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 116561655005256) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1130538761970434152) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 17181868148) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 954842291477176336) (lf 140753461166168) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 6641539521041959993372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503909063) (lf 1130494775867523092) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1153035863212032012) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490135177) (lf 819749701120606252) (lf 13490135177) (lf 13490135177)) (node (lf 59926403964965) (lf 6715425577628246376478) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770662473870) (lf 2097307) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443547861) (lf 8560226080294565445652) (lf 16443547861) (lf 16443547861))) (node (node (lf 5435957261) (lf 14228414548) (lf 5435957261) (lf 5435957261)) (node (lf 134702859460757) (lf 8264961095818015064110) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603593) (lf 1098986071620747332) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 13153894456) (lf 3162391) (lf 3162391))) (node (node (lf 118207768879251) (lf 100065222246416) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 882790748243132424) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 1153002877594271752) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424599) (lf 1153035864956862502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 900827138058944536) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 8264916049926136627228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 16845553686) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 134149948997646) (lf 16040943819) (lf 16040943819))) (node (node (lf 80999653353768227677749252) (lf 900815587817930787) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 109961766567966) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1107975678689460260) (lf 16309215443) (lf 16309215443)) (node (lf 17249001717) (lf 738672808166719510) (lf 17249001717) (lf 17249001717))) (node (node (lf 12013723795) (lf 6641512492847125954576) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 8264961099116549947444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 1098987171132375110) (lf 2056413) (lf 2056413)) (node (lf 3260709) (lf 135253084520516) (lf 3260709) (lf 3260709))) (node (node (lf 7896026205551489900690) (lf 6420169582758764707864) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516127) (lf 698140415009931276) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547)) (node (lf 3260771) (lf 7674737355146901635140) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4765048839) (lf 810737553593761820) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 100066027552796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 1130538756467507222) (lf 114912455598217) (lf 114912455598217)) (node (lf 909415) (lf 1098956382189322254) (lf 909415) (lf 909415))) (node (node (lf 17043571204107) (lf 954862082686738484) (lf 17043571204107) (lf 17043571204107)) (node (lf 3154485265) (lf 7084360466799689891884) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206597) (lf 1130533259983028262) (lf 134705007206597) (lf 134705007206597)) (node (lf 210014640652382) (lf 1153030366324899862) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108257235091) (lf 6346391609265000529936) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405154423445291032) (lf 109963377180726) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761941) (lf 1130538760359821392) (lf 761941) (lf 761941)) (node (lf 3277113) (lf 15570108504) (lf 3277113) (lf 3277113))) (node (node (lf 84122707067016) (lf 94568200896536) (lf 84122707067016) (lf 84122707067016)) (node (lf 565315) (lf 1098963530625744908) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 7674737322161552801800) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 1153051260133146692) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 774708755769425936) (lf 8707908152260916215888) (lf 1204357)) (node (lf 990878240020267148) (lf 7822284261949826400280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 1044920335231418382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 91268860657676) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907719) (lf 900806791725080606) (lf 9731907719) (lf 9731907719)) (node (lf 1400875) (lf 7084324430306089467934) (lf 1400875) (lf 1400875)) (node (lf 16040845521) (lf 2056280) (lf 16040845521) (lf 16040845521)) (node (lf 16577880275) (lf 747678907909849108) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 954868679756480547) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 8265105209906579554348) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 891820488761327684) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567))) (node (node (lf 17044108140563) (lf 95667175669776) (lf 17044108140563) (lf 17044108140563)) (node (lf 9224227824150015983770) (lf 123159530176596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1130537662727225452) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 7305793448880598712356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 1008913528579162128) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 86871887822876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 1130511268542185492) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 675618015336906766) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2885787659) (lf 900814494413422636) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 7822230222052832739358) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 137999715598372) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 14362894422) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675319574676) (lf 8265006131814288850990) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106505241) (lf 140750642962500) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391773) (lf 15570108472) (lf 3391773) (lf 3391773))) (node (node (lf 100615582834823) (lf 7379562399781945344016) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685058205) (lf 936833943771676680) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 7674521149379438624776) (lf 827427) (lf 827427)) (node (lf 3391835) (lf 936856480001851448) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 7379481341585722294300) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 137998776074262) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 1153011674090078222) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049483) (lf 11677319203) (lf 95118293049483) (lf 95118293049483)) (node (lf 7449468943) (lf 123155906297886) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 137999849816102) (lf 1744981) (lf 1744981)) (node (lf 17181884660) (lf 8781397859094644441110) (lf 17181884660) (lf 17181884660))) (node (node (lf 15944596496403) (lf 83572547584016) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418967) (lf 7822320306140008218676) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 140750777180230) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 127556637229126) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 7379400274593406222360) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 747682759690207244) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283)) (node (lf 3211625) (lf 9076689904751377694788) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355786375) (lf 900827138327379996) (lf 13355786375) (lf 13355786375)) (node (lf 12282290311) (lf 105563585773596) (lf 12282290311) (lf 12282290311)) (node (lf 936859236700815496) (lf 16845668388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877742) (lf 82473304375316) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603750407) (lf 1008913530995081268) (lf 25840603750407) (lf 25840603750407)) (node (lf 385041) (lf 8264952087519248678956) (lf 385041) (lf 385041)) (node (lf 990909030104334484) (lf 1130538757541249062) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720439936224313406) (lf 1062931982679998486) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 86321931657349) (lf 7084261372214724771856) (lf 86321931657349) (lf 86321931657349)) (node (lf 11584834534455200006170) (lf 8265096208204882935862) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101304989) (lf 130852286480472) (lf 15101304989) (lf 15101304989)) (node (lf 3522875) (lf 16509747288) (lf 3522875) (lf 3522875))) (node (node (lf 10268885128) (lf 6641611576436974796824) (lf 10268885128) (lf 10268885128)) (node (lf 1614019) (lf 698139315632504846) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1153030365385375752) (lf 16443580645) (lf 16443580645)) (node (lf 3391869) (lf 8560226107782356140102) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 810727102260609040) (lf 1153051260938453072) (lf 1204359)) (node (lf 1302559) (lf 7822320290746845429784) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 1130534357884059662) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 114358605185036) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 954849988058832926) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 6641611579735509680158) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 16846258284) (lf 13624729743) (lf 13624729743)) (node (lf 2007157) (lf 7305793440084505690132) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 963875879145463872) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 7822230230848925761582) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 107762542116932) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 108862791794726) (lf 3293449) (lf 3293449))) (node (node (lf 30238650327059) (lf 6715425569931664982032) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575901) (lf 698136016694919176) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 1130538762373087342) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244363) (lf 140748494929956) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 810737553325326360) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 6420241642551826022428) (lf 417827) (lf 417827)) (node (lf 48933703852103) (lf 85222083985428) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908965) (lf 91268994875406) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 90170356072484) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 10067050518) (lf 7986667575) (lf 7986667575))) (node (node (lf 936828446616682632) (lf 963886879429279828) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 108862053744710) (lf 53332287234073) (lf 53332287234073)) (node (lf 3359007) (lf 16509747256) (lf 3359007) (lf 3359007))) (node (node (lf 118208171532435) (lf 109960827043856) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 1130533257969762312) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375457) (lf 140750642249784) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 1008895936929988632) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 8264925057125391384604) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135164195684672269221896) (lf 85222218203158) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906717924) (lf 78071231610894) (lf 15906717924) (lf 15906717924))) (node (node (lf 95118293049477) (lf 1008901984982138926) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458745999) (lf 6641611587432091074604) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1130512369261789222) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056435) (lf 82469278122006) (lf 2056435) (lf 2056435))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 123157382692916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667)) (node (lf 3326247) (lf 17181491270) (lf 3326247) (lf 3326247))) (node (node (lf 31337759301641) (lf 6641539518842936737816) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 1130511268005314572) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1062924286098341896) (lf 1876069) (lf 1876069)) (node (lf 3178869) (lf 8707800059272789360708) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11208417415) (lf 954852741669879836) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 109961632350236) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 1269816) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449944145) (lf 9932570644) (lf 7449944145) (lf 7449944145))) (node (node (lf 96216999387275) (lf 900819985864613942) (lf 96216999387275) (lf 96216999387275)) (node (lf 532497) (lf 7896026213243641315372) (lf 532497) (lf 532497)) (node (lf 1098999269653250196) (lf 108862053597240) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3187075) (lf 1153051257046138902) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 8264852992934283558928) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548443) (lf 7896107289032050409536) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 17181139032) (lf 6510338135) (lf 6510338135)) (node (lf 3440961) (lf 17181769832) (lf 3440961) (lf 3440961))) (node (node (lf 1286299) (lf 7822203197156533583896) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 738675560569667598) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1044909887320686600) (lf 15906676933) (lf 15906676933)) (node (lf 3539325) (lf 1062958370959065158) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 1153052359779008582) (lf 90119)) (node (lf 10478164980977407000588) (lf 8264952076524132401176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 137998239203342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041038983332) (lf 1153055654153191432) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9739988966106397196292) (lf 810737553727979550) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 117658213859356) (lf 15637717129) (lf 15637717129)) (node (lf 15772246155) (lf 13288128539) (lf 15772246155) (lf 15772246155)) (node (lf 893009) (lf 127553281785876) (lf 893009) (lf 893009))) (node (node (lf 96217938927759) (lf 963870386754863158) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 7896071249239915102252) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 16845045816) (lf 65426915254295) (lf 65426915254295)) (node (lf 3285391) (lf 108862657576996) (lf 3285391) (lf 3285391))) (node (node (lf 6641530511650192507012) (lf 7379472327789397770256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056383) (lf 7896161332227578953792) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 1130534363923857512) (lf 778271) (lf 778271)) (node (lf 3227973) (lf 135255903092846) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 10939924496) (lf 1071986461069115480) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 8265105198911463276568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430052551) (lf 16845537300) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 135249326424076) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268844169) (lf 810742494416699427) (lf 10268844169) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 7822203200455068467230) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071971074081079438) (lf 16510050422) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13724904574675183108148) (lf 891794095985967124) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898505) (lf 954873077803057219) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 100067235512366) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 1130533261996294212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162383) (lf 134151559610406) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 8264952072126085890064) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 1130493675550572552) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 78074452492296) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424597) (lf 1153029267886997542) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 864774695835664408) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1130534358286712852) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 9530179598) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 819750800632234030) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 7822284265248361283614) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 1130534359360454692) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 17181098006) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 5829855753602429288464) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 8265105211006091182126) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1130533262130511942) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 127556503011396) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145159) (lf 123154966773776) (lf 118209782145159) (lf 118209782145159)) (node (lf 516151) (lf 140754333794312) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 114358336749576) (lf 1876131) (lf 1876131)) (node (lf 3539297) (lf 1071971067906097208) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764852231) (lf 878296495806578716) (lf 4764852231) (lf 4764852231)) (node (lf 10846928735012479320070) (lf 7896017197248293535772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 1071941933532561430) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906668716) (lf 9002947934765865107470) (lf 15906668716) (lf 15906668716))) (node (node (lf 774704907278172292) (lf 12080930868) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 7822203208151649861676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 1044926383417786406) (lf 134704470319301) (lf 134704470319301)) (node (lf 208914994659388) (lf 8560172038198548529174) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 83418980840614172431630340) (lf 85771570872336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 7822284278442500816950) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 1130534362313244752) (lf 6510321749) (lf 6510321749)) (node (lf 3424567) (lf 134154378182736) (lf 3424567) (lf 3424567))) (node (node (lf 48932092846101) (lf 6641602569237720039448) (lf 48932092846101) (lf 48932092846101)) (node (lf 17181450430) (lf 1044920335097200652) (lf 17181450430) (lf 17181450430)) (node (lf 7852630117) (lf 8560172030501967134728) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 1062957271447437380) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 734170311808974864) (lf 1098992666073038928) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 8264961083723387158552) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182341) (lf 936833944174329870) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 82472767504396) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205143287027277830) (lf 864780749256523806) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127554490237064) (lf 6420241643651337650206) (lf 127554490237064) (lf 127554490237064)) (node (lf 14966988999) (lf 16846028880) (lf 14966988999) (lf 14966988999)) (node (lf 16577896691) (lf 17181081620) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 12886237248) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 117659287601196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 138004682096696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3416479) (lf 129753378816036) (lf 3416479) (lf 3416479))) (node (node (lf 7822230220957683957892) (lf 6715398548333900709904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 123158724870216) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 1071986461069115419) (lf 1827031) (lf 1827031)) (node (lf 3211591) (lf 17181884534) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 954852740864573456) (lf 140753863868504) (lf 1089541)) (node (lf 999886538786652302) (lf 6715326497336932417564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14430036103) (lf 85222083723284) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 1062926485121859596) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 864785690750451747) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020201997) (lf 7084360459103108497438) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 2097403) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 1153035863748902932) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957257) (lf 14227767363) (lf 5435957257) (lf 5435957257)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 1130537660042870852) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 13288128568) (lf 3277079) (lf 3277079))) (node (node (lf 87421443301511) (lf 7822239221555506102288) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559213) (lf 1130511267736879112) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 82472499068936) (lf 843877) (lf 843877)) (node (lf 3490135) (lf 1062940778773020710) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 6641611578635998052380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 738675561106538518) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 135249460641806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652990688889487364) (lf 900815593925050414) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 7822320294045380313118) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1130538757407031332) (lf 14430134419) (lf 14430134419)) (node (lf 16577896681) (lf 9076536757075279380502) (lf 16577896681) (lf 16577896681))) (node (node (lf 14161207443) (lf 6715299469142098378768) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 105565196386356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 17181474884) (lf 3309861) (lf 3309861))) (node (node (lf 7896026202252887867526) (lf 6641530511643681980440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575607) (lf 10403020812) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 135249057988616) (lf 1892515) (lf 1892515)) (node (lf 3309923) (lf 891820484265033796) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 819744752848519196) (lf 9597689991) (lf 9597689991)) (node (lf 12282355879) (lf 7822239228152575868956) (lf 12282355879) (lf 12282355879)) (node (lf 128106595131529) (lf 140747891458070) (lf 128106595131529) (lf 128106595131529)) (node (lf 909359) (lf 1107963581578280974) (lf 909359) (lf 909359))) (node (node (lf 17043571204103) (lf 963869287243235380) (lf 17043571204103) (lf 17043571204103)) (node (lf 385069) (lf 7379508371979579588652) (lf 385069) (lf 385069)) (node (lf 121510330671253) (lf 1071947981182058534) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652350) (lf 936831191771381782) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516339626131) (lf 6420178585559972954128) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405158271937331224) (lf 116560447045686) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6241820701) (lf 127553751547992) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 15838576728) (lf 3359035) (lf 3359035))) (node (node (lf 84122707067016) (lf 7822194189957278826520) (lf 84122707067016) (lf 84122707067016)) (node (lf 581699) (lf 1130537656284774412) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 891787498916200456) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 1153052359644790852) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 783705503086960656) (lf 8781695128555888640080) (lf 1335429)) (node (lf 990895282651873428) (lf 7896071238244798824472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670170696942895236) (lf 1130531059349127182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 9395699724) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268778631) (lf 10603749406) (lf 10268778631) (lf 10268778631)) (node (lf 3154485291) (lf 94568603549726) (lf 3154485291) (lf 3154485291)) (node (lf 14966988943) (lf 15570526312) (lf 14966988943) (lf 14966988943)) (node (lf 16577880243) (lf 9002758786880050085908) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 954868685058244672) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 6715425586424339398702) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 1130512371275055172) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 17181212708) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 7822203192758487072784) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 1099009161364930670) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342663) (lf 1153029267752779812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 734172511369134104) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 7822131141761518780444) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 891797948303196180) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 8781325797102559870990) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033287691) (lf 900827139401121836) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 7896017198347805163550) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223377) (lf 882795697320525860) (lf 6510223377) (lf 6510223377)) (node (lf 7986896983) (lf 10066788374) (lf 7986896983) (lf 7986896983))) (node (node (lf 114908697043081) (lf 15033720928) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098977826827436180) (lf 109962840309806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332425) (lf 140754334285892) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 15838576696) (lf 3440925) (lf 3440925))) (node (node (lf 118207768879239) (lf 105562780467216) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 137997836812296) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 675614716802023432) (lf 942183) (lf 942183)) (node (lf 3490139) (lf 1044942872669356088) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 954852741401444376) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 95667980976156) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 1130511268676403222) (lf 48933703852041) (lf 48933703852041)) (node (lf 893029) (lf 7674593210272011567118) (lf 893029) (lf 893029))) (node (node (lf 86321394720901) (lf 13087653934) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841409253391) (lf 7896161313535881281566) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 882796796832153638) (lf 64327135158293) (lf 64327135158293)) (node (lf 16510779624) (lf 882787994900561942) (lf 16510779624) (lf 16510779624))) (node (node (lf 29139004465171) (lf 7822104113566684741648) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 7896107282434980642868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 140754334302278) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 129755660517446) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 85772107743256) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 85221546852364) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1153012773199069192) (lf 1990851) (lf 1990851)) (node (lf 3309929) (lf 1153030369411907652) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (node (lf 15503646887) (lf 7822284264148849655836) (lf 15503646887) (lf 15503646887)) (node (lf 8560226109437932765320) (lf 11141341222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976937) (lf 1153003977911222292) (lf 7449976937) (lf 7449976937))) (node (node (lf 81604190059559036492267526) (lf 864791188308672547) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362444817) (lf 7084369473998944649260) (lf 4362444817) (lf 4362444817)) (node (lf 1098999269653364884) (lf 140748629696550) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248821441) (lf 1098960780235833366) (lf 17248821441) (lf 17248821441))) (node (node (lf 99516339658901) (lf 7379409277394614468624) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 8265105215404137693238) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 138004682096728) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 2097240) (lf 3350935) (lf 3350935))) (node (node (lf 10268868744) (lf 6715398552731947221016) (lf 10268868744) (lf 10268868744)) (node (lf 1630403) (lf 698140415144149006) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 936823495189987336) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 8707800060372300988486) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 864780748316999696) (lf 9003083079038570184784) (lf 1335431)) (node (lf 10551816850382935736334) (lf 116558433779736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12027736550504451858498) (lf 1098963530759962638) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 9395961868) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 963859941058854942) (lf 9731907717) (lf 9731907717)) (node (lf 15772000427) (lf 6715398556030482104350) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 15973179502) (lf 14966907023) (lf 14966907023)) (node (lf 7852679253) (lf 7674728321559367811092) (lf 7852679253) (lf 7852679253))) (node (node (lf 9346855575561) (lf 963877535526600768) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 7896017207143898185774) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 138001863344196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326217) (lf 114360350015526) (lf 3326217) (lf 3326217))) (node (node (lf 47830836371475) (lf 7084360451406527102992) (lf 47830836371475) (lf 47830836371475)) (node (lf 532541) (lf 698139315229851656) (lf 532541) (lf 532541)) (node (lf 1585320401323098192) (lf 140753461534830) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293515) (lf 882796790993584166) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 810731500307120152) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 137998642118676) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908937) (lf 9529917454) (lf 1908937) (lf 1908937))) (node (node (lf 13624270987) (lf 954857684640038947) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 7822239229252087496734) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085524113) (lf 137999715860516) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798700558169410289718) (lf 127553416003606) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 114358941237388) (lf 963886874261880899) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691760790363645214744) (lf 138001997561926) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408159) (lf 2097208) (lf 3408159) (lf 3408159))) (node (node (lf 118209782145171) (lf 7822320286348798918672) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 1071941932593037320) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 108857557303352) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 1008913529116033048) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 6715425576528734748700) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 137998776336406) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233580) (lf 882783598196326414) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6346382602072256233604) (lf 819754099167117364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 6715398563727063498796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 936839992360697894) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 1062931982679736342) (lf 2056427) (lf 2056427))) (node (node (lf 46732801155093) (lf 6641530507245635469328) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 7896161325630509187124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 1130531063778312272) (lf 2056395) (lf 2056395)) (node (lf 3162411) (lf 13959364688) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346057) (lf 7084261376612771282968) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702584) (lf 891797947766325260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 140746615619592) (lf 7315726437) (lf 7315726437)) (node (lf 3195253) (lf 9002947964452679057476) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13355901063) (lf 954848888547205148) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 7822320292945868685340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 2056248) (lf 1663051) (lf 1663051)) (node (lf 909417) (lf 107762072190996) (lf 909417) (lf 909417))) (node (node (lf 9731956875) (lf 900827140072210486) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 138001997414456) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1153055655092715542) (lf 3195139) (lf 3195139))) (node (node (lf 117110136316053) (lf 6420241635954756255760) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056381) (lf 8265042170506912530496) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 17181925464) (lf 794719) (lf 794719)) (node (lf 3506497) (lf 130857722298476) (lf 3506497) (lf 3506497))) (node (node (lf 1302683) (lf 8264925054926368129048) (lf 1302683) (lf 1302683)) (node (lf 55531042054213) (lf 1130493675953225742) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 1062924286098604040) (lf 15906676901) (lf 15906676901)) (node (lf 3359103) (lf 140750776631366) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 1153055658313941062) (lf 548871)) (node (lf 10478164998020038606868) (lf 7084369463003828371480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 882790748645785614) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 78074720927756) (lf 1892455) (lf 1892455))) (node (node (lf 79791760533807327459983364) (lf 810734798842003486) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11141415048) (lf 123155772080156) (lf 11141415048) (lf 11141415048)) (node (lf 14027415751) (lf 13288824902) (lf 14027415751) (lf 14027415751)) (node (lf 860241) (lf 130851816718356) (lf 860241) (lf 860241))) (node (node (lf 10671497359) (lf 900825483422752832) (lf 10671497359) (lf 10671497359)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 138004279394360) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293443) (lf 114360215797796) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 94567664025616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466539) (lf 8265096213702441074752) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1099005862830047336) (lf 15101321431) (lf 15101321431)) (node (lf 3293509) (lf 17181818990) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 9664225296) (lf 1099008059235991640) (lf 1335443)) (node (lf 105014031999119) (lf 6346391615862070296604) (lf 105014031999119) (lf 105014031999119)) (node (lf 13490512007) (lf 738675560972320788) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 17181016076) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 810742501865848876) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 16846340214) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443662549) (lf 8560181044298291658772) (lf 16443662549) (lf 16443662549))) (node (node (lf 5435957263) (lf 954873085252239432) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573461) (lf 7822239238048180518958) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 1071964473856475204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 135251071254566) (lf 3244303) (lf 3244303))) (node (node (lf 87421443301523) (lf 7084369458605781860368) (lf 87421443301523) (lf 87421443301523)) (node (lf 499757) (lf 1130494775062216712) (lf 499757) (lf 499757)) (node (lf 140752589668572) (lf 639585917635510280) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359063) (lf 1153030367398641702) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 7822194192156302082076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 1130537656821645332) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 129751902421006) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 864786790262095907) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 7896071241543333707806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 1098968479434702884) (lf 16309199059) (lf 16309199059)) (node (lf 16577650871) (lf 6125057705276382412822) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 6346364587667236257808) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 7379517383576880857140) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 1071965573368102982) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 129755526299716) (lf 3195173) (lf 3195173))) (node (node (lf 6715326495144419672198) (lf 8265096187314162008080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243487) (lf 698136016963354636) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 9127526408) (lf 1925351) (lf 1925351)) (node (lf 3195235) (lf 129749620555832) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617434119) (lf 783715955829489692) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912193109418018) (lf 8264952078723155656732) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595147913) (lf 1130534358420930582) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 9076734911060837531662) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 12080144436) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 7895990184446622285868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1130531060959739942) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914457788476) (lf 1153029266813255702) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 86321931657363) (lf 7822122127965194256400) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 7896071254737473241142) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 1098992668690514000) (lf 794717) (lf 794717)) (node (lf 3178809) (lf 135253889826896) (lf 3178809) (lf 3178809))) (node (node (lf 48932092846089) (lf 6715389545532692463640) (lf 48932092846089) (lf 48932092846089)) (node (lf 17181450428) (lf 1062934733606715404) (lf 17181450428) (lf 17181450428)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637)) (node (lf 3277175) (lf 140750642413636) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1106053) (lf 878285499884830736) (lf 1107999865461997648) (lf 1106053)) (node (lf 121506572181645) (lf 7379562404179991855128) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404162) (lf 85221681332238) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 675616915825278988) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205143287027277828) (lf 864777994370547742) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15570616456) (lf 6641602572536254922782) (lf 15570616456) (lf 15570616456)) (node (lf 16040730823) (lf 720923) (lf 16040730823) (lf 16040730823)) (node (lf 16443662547) (lf 7231862348601457147924) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 12885450816) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 138005084799032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 130852890460196) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957885309060) (lf 7084333429808762830864) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056363) (lf 7896161336625625464904) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1071986464089030764) (lf 14967038111) (lf 14967038111)) (node (lf 3227975) (lf 1107975676205924388) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 963859940119330832) (lf 8781713156148537688168) (lf 872488965)) (node (lf 999903581552459926) (lf 7084261378811794538524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 137998641856532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 81373390077966) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 864785697394393132) (lf 1138699) (lf 1138699)) (node (lf 7315234853) (lf 7379508364282998194206) (lf 7315234853) (lf 7315234853)) (node (lf 6510223433) (lf 747687708499165220) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 1044916484390453268) (lf 16443416757) (lf 16443416757))) (node (node (lf 79724190736521) (lf 14228676692) (lf 79724190736521) (lf 79724190736521)) (node (lf 846776247694688404) (lf 7822284274044454305838) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348809) (lf 1107993270875504708) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 13959299128) (lf 3326231) (lf 3326231))) (node (node (lf 100615985504407) (lf 7896026197850478526480) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559197) (lf 891797947497889800) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 7231799291609604079624) (lf 942181) (lf 942181)) (node (lf 3277145) (lf 140748629147686) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 6715398554930970476572) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 1130493676490096662) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 17181032462) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 900815587818102830) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154436111) (lf 116558836432926) (lf 3154436111) (lf 3154436111)) (node (lf 16309182611) (lf 140748495478820) (lf 16309182611) (lf 16309182611)) (node (lf 17249001705) (lf 1153011674626949142) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 1107994370387132486) (lf 1827027) (lf 1827027)) (node (lf 3326245) (lf 114362497499206) (lf 3326245) (lf 3326245))) (node (node (lf 7896026205551489900678) (lf 6715317487938654404632) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575599) (lf 16845471756) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 17180983304) (lf 1990891) (lf 1990891)) (node (lf 3342691) (lf 8560181070686570725444) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134560903) (lf 864780749122306076) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 8264961085922410414108) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035209) (lf 140754333909014) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943791) (lf 140747018534926) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603766799) (lf 1008905279020367907) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362461201) (lf 98967589650476) (lf 4362461201) (lf 4362461201)) (node (lf 134704470204565) (lf 1130534359494672422) (lf 134704470204565) (lf 134704470204565)) (node (lf 210014640521278) (lf 8560226081394077073430) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670547) (lf 6641539514444890226704) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 117659958689846) (lf 516157) (lf 516157)) (node (lf 761885) (lf 138004279394392) (lf 761885) (lf 761885)) (node (lf 3391803) (lf 15972810840) (lf 3391803) (lf 3391803))) (node (node (lf 10268885140) (lf 7895981166252251250712) (lf 10268885140) (lf 10268885140)) (node (lf 614467) (lf 1107970729880502284) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 8560181037701221892104) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 1153055658179723332) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 783715955024183312) (lf 9003056057440805912656) (lf 1597573)) (node (lf 990895282651873420) (lf 8265006119719660945432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 1062934733740933134) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370119) (lf 13087522846) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 7895981169550786134046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730767) (lf 16846225512) (lf 16040730767) (lf 16040730767)) (node (lf 16309182643) (lf 882786895388934164) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745353871) (lf 954868679756505152) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412501) (lf 7084360467899201519662) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 936856485035114564) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211529) (lf 11140530214) (lf 3211529) (lf 3211529))) (node (node (lf 47830836387863) (lf 7895990169053459496976) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575925) (lf 16845045787) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 1130537662861443182) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375433) (lf 1153030367264423972) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1409392645) (lf 702645109250031640) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 7895918118056491204636) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 1130512368053829652) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 1153003977508569102) (lf 1908967) (lf 1908967))) (node (node (lf 9597722763) (lf 11543085091) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 8264952079822667284510) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 891802896575283236) (lf 15101206729) (lf 15101206729)) (node (lf 7986896951) (lf 107762206408726) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724123619464) (lf 15033172035) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 7896107279136445759534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 936857584546742342) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 15972810808) (lf 3490077) (lf 3490077))) (node (node (lf 118209782161559) (lf 7822284257551779889168) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 8707538817509052563464) (lf 843843) (lf 843843)) (node (lf 3539291) (lf 1062957271447273528) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 954846689523949592) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 7822203199355556839452) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 1130512368188047382) (lf 57729796874249) (lf 57729796874249)) (node (lf 892973) (lf 747675609374965774) (lf 892973) (lf 892973))) (node (node (lf 95117487743109) (lf 954858789453594670) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 8265096195010743402526) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 1130511269750145062) (lf 64327403610181) (lf 64327403610181)) (node (lf 17181884648) (lf 891795194289520662) (lf 17181884648) (lf 17181884648))) (node (node (lf 46731190509587) (lf 5829873768000938803216) (lf 46731190509587) (lf 46731190509587)) (node (lf 855784546461073558) (lf 116560312827956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 114359611883600) (lf 1728715) (lf 1728715)) (node (lf 3260711) (lf 134153707094086) (lf 3260711) (lf 3260711))) (node (node (lf 31337759301653) (lf 8264843990133075312664) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226783) (lf 137998104985612) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 891787497708126216) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 936856480538820676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (node (lf 15503515783) (lf 7896071240443822080028) (lf 15503515783) (lf 15503515783)) (node (lf 1044945627757707400) (lf 16845684774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976913) (lf 90169885884436) (lf 7449976913) (lf 7449976913))) (node (node (lf 9961448974183116652550) (lf 864791194952532022) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 532525) (lf 100067101294636) (lf 532525) (lf 532525)) (node (lf 1098995421161226388) (lf 107762541953080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248813248) (lf 140747555405846) (lf 17248813248) (lf 17248813248))) (node (node (lf 117108525703317) (lf 86871082516496) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548467) (lf 109964048269376) (lf 1548467) (lf 1548467)) (node (lf 123160135106716) (lf 138005084799064) (lf 123160135106716) (lf 123160135106716)) (node (lf 3375425) (lf 130857453863016) (lf 3375425) (lf 3375425))) (node (node (lf 237595) (lf 7084333434206809341976) (lf 237595) (lf 237595)) (node (lf 1663171) (lf 1130485979371716622) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445)) (node (lf 3441021) (lf 1153035867104346182) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 864770297789153296) (lf 1153055658985029712) (lf 1597575)) (node (lf 10551960965571011592206) (lf 117657945423896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027664485213765386246) (lf 1130537656418992142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778629) (lf 783720896249823267) (lf 10268778629) (lf 10268778629)) (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 16846274670) (lf 16040648847) (lf 16040648847)) (node (lf 7852564565) (lf 882786896731209748) (lf 7852564565) (lf 7852564565))) (node (node (lf 1140973581) (lf 13422362691) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 1044942876092203076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178765) (lf 11140792358) (lf 3178765) (lf 3178765))) (node (node (lf 47830836371463) (lf 7379508356586416799760) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074925) (lf 9127026696) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 140754334679156) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342667) (lf 7305793449980110340134) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 819744752580083736) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 6715389547731715719196) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 1044920335634071572) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 107761669537806) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 963864889196724268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 8264961087021922041886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123159329702032) (lf 1044925283906158628) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880279) (lf 129752439291926) (lf 16577880279) (lf 16577880279))) (node (node (lf 114358941237384) (lf 1008922875703066708) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772796951) (lf 123156980039726) (lf 31339772796951) (lf 31339772796951)) (node (lf 778333) (lf 1044943975603830854) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 108864805060676) (lf 3440927) (lf 3440927))) (node (node (lf 100615985488007) (lf 7896107262643771342864) (lf 100615985488007) (lf 100615985488007)) (node (lf 532543) (lf 1098963530357309448) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 9127264264) (lf 1925349) (lf 1925349)) (node (lf 3473761) (lf 114355115524152) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764803079) (lf 734173611149213724) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 7379508363183486566428) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 1044920335768289302) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 1153029266276384782) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 702640716170477700) (lf 864790095440904244) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 7084333445201925619756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 1130517866820010022) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852630077) (lf 140747555143702) (lf 7852630077) (lf 7852630077))) (node (node (lf 29139004465157) (lf 6715317483540607893520) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989974220062870) (lf 8265096207105371308084) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 1062963871671484496) (lf 1663131) (lf 1663131)) (node (lf 3309867) (lf 127557308317776) (lf 3309867) (lf 3309867))) (node (node (lf 48932092846103) (lf 86871619387416) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953567420) (lf 936833944040112140) (lf 12953567420) (lf 12953567420)) (node (lf 7852597349) (lf 7305793433487435923464) (lf 7852597349) (lf 7852597349)) (node (lf 3277173) (lf 9076734940747651481668) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13356032135) (lf 963859940924637212) (lf 13356032135) (lf 13356032135)) (node (lf 11208532105) (lf 7896107269240841109532) (lf 11208532105) (lf 11208532105)) (node (lf 1486246156182241290) (lf 13153894427) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 909393) (lf 108861583835156) (lf 909393) (lf 909393))) (node (node (lf 87420906365063) (lf 12214362166) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 7379562415175108132908) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254355) (lf 114359611818040) (lf 65426915254355) (lf 65426915254355)) (node (lf 3219847) (lf 91270471270436) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 6641602564839673528336) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 116561118134336) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1062977065811017832) (lf 6510338079) (lf 6510338079)) (node (lf 3522881) (lf 134156257230956) (lf 3522881) (lf 3522881))) (node (node (lf 1269907) (lf 7379508360984463310872) (lf 1269907) (lf 1269907)) (node (lf 11953940565910847266882) (lf 747682759824424974) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547845) (lf 140746615881736) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 8707908146763358076998) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p32941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c8d051b78eea1fa28dac7ef0f8e16ea3edc7db0fc31fb43f0400380060692898c23700ba023e30c9130811b0234000808ea3670fac01a8402a363186c88b51af8e661cf288ec2a107251e0e88e8782a35b00d48c951ab846e18641a4826aa35308dc30d826aa34f0b3c13451a58e3a468e3ba8795225d46861f686170a02108a8cfc05303e146763dc8758a337173c33951998bba18ca8cbc63322121f428cac2d104d1464e1f585eb09ae100a3f9c63d08f114961fa84610fe5148e291854f0a4946462628520a31f1a342ff85d8a31b1364201505787e6415a8c5c6170a12108a8c4d16900be1f548c3c08b0e371ee438d435f8c5601cc217435d86ba0dfc1af5185808604bc8a550fd846a43f28c1c1cd0396004c08380aca3031d54393c7e50e4d45fe009800f038d45f600781c8a2f708dc0a181d7068209ac0d287570e5b1f5c3964339897643fa19ac33906ee0cd28bcc1f90afa0f2c3779043044145de2c684250a3945d62b891738b0e16928b8c1b10b1e14828b7c1770aea13d20e7c1cf1cf6078c79841cf83c2079c74141cb839e006c0e5516da2da3a0c79881d71d7545b68b68e7b03be39ca8b6c1e503b23ad2332c145030919862b885a48b7f19942df8660a2d712a425080bd023145a63068632a2cf180c130516589ce15828b1c6450ce508c61bd83750b1608c28b0c10d005509f61ea83d704f9457e1e98356a2bb16f42df8672a2b71bd42d451598bf642428abc60f00d6455631986fb8df61f42125c23500720acc1255153828a062a8a8c1830665453e05b8118a29b16342b0514b816e038289ec16f2279452611f91478c5a09f28a2c3cf21e116ae2a285aaa28716242d285ab8a92128220bc3f30ae2105a2d4c5ab0a8a16a23b9c80706e61e043b95141869e44fe40187658fd61d9289ec575206944ee16082c90536037a852c3d72149280e26d8a02842f07ec10b51398b16169289bc0b701bd44d610081fb01bd131e26386988fbb1fbc3ee513384820a6c015511780be445a898c34304d51e2e38a86fb8df61e2c210512f8c3610861f68420a25b0fb40358422a2571d2c3efc7d70fbd44a61808392a24f0dec1c682bea24b08fc31485d8a247414c38a512180da43e288fc0890e8f1d1c88ec7ef0e2d446e82987d0a23304ac711511787da108488ac08922271e2c3f68714a223343c18c8c468f4b1fac3d247f380921052349c5d90db61a4c2b0470d8fe61c343de8596a21f0e6c1ee440187d61002886c3ed0839442e3a291098fda1e2a883c2350495441603780ac8d1f1b6c347510387d617842248400a2031c8c3a450ff8b121692347c68f0ac143f618c85e3007a093287dc5e1089a18ca3a8c36b0ea21fb43b350f9853202ec08c50f7a1ee04ac08f8e42a1ef381c0938e1a81cf05140c340e381c60044073505987aa416287ac1f90786065411050f38f821f0c3be422f83fa08ba878c29905c50f9e2b285350b29063e0fb859709b6081a0c4c1890026063a1f2c3e706ea0f92877c05308211bfe26684910a3d1bf600686ff0df943b605c80e0a1d71664874c6f121cf1ff43dd50e58bea103a860c5e3049513ae1ad8521060213140c644e589ca13ac2b04007800e000486050e386120e4a870c6af0da9437e1fa84630c4210ba86ec30106b1436e029818a8f5f43143b447058e0a1ebc29e476b8fae1daa86cc4911c75435e1f98416a1ab0fcc11e80550055434e269853ca1a317ec20750cf8bf6105a864d0c90c654336243848d0a2a1582865cc1b18321582864d0c50fa5431e301805508251e1e3dc8786a18b1fbc3a350c389b2286a3a7c14707251c2e385874e817f080405f50c18bc218cc8498402a17f1f5c3d750bd84a600aa857c491091e0b8a389c7430b321c4c3e2473ba15e1cea85dc66705c542e63dd8598a16f08fc13e50b58296071a859c145038d40de2b99036a1630ed410a50af8ffe1eea856c18102de00aa855c16b02f600aa10ac575042942a60b9802aa14f1eb42cc50a58b2207f408b8230a14708fc317827c8f0b1e14391c7e50e4542760fd909c8e531f5c39450a18fde1e0a3d3c7ff0f4d427e39987bc8f5b41243de47ab8f861eb2387c70f0f5542761d78216a1371e1c3dc874ca1330eb483e50978c7a11ea84ac00700021784200863321271e0c3f787d2a123191432e508f8ec21fac3fb508d85320b7a845c7110ff14226060864f20f941be1d2906ea10f1ff43f85085875a0f7a841c36121030e1c173507f8482090c1c9507d85320b1283dc1b703d9417e1dc905ea0f341941ee50778ef21cce3fa87328ebb1bec3ae8296a0eb09441d882bea0e70fdc1fc8560a0e31304287506f8ade41b632b86e6a0d70c04834c29907620e4a833c1f70ade081a832d0490ef1418e1d981752069418610b82130766062a82fc2ff069d41762b786e4a0b705f40fa505983fa06bc11750578bfe105282ac74520a71fb43a8477f8e261dfa828c1450055413e0fe8230a09b131427a504b84ae0a32824c7f50fe5411e3bb90458ffe1cea821c8050e831f0c3a047fd8ffe1ff2820c0c1058940fe1ef837706b140f61d583dea0770ec416050398ffa1ffc3bb5037876a085a388c7110e6d08560fd8177042940d60fd8214a06707dc2b4839b040d16760fc857f077a08822cdc0ab03e914fe2ce853f0b35) (ReplayFast.packedGroup 6 0x47c8605277808210dc93b824ca5030c041e9835aa4ff1514290527d8356053a93dc3cf207949e68d3911b21f549de86287d322d14536262914ca413131490452758a9e16923c4c0410bde49cc18c87890e160932939c4d9080549c602382c2a4df17bc883909b080526fe4df8951032e25d2936c3ad07be0e0416246ed8ee61bb2382d1f50a061c143c850c9a1fa178c86451e1807e0fac0a187ff23c149ae2c6851ca42b0104201824d09a64852934c61b00d60b443ad526785b2499631490b6a4c7077c1b65253a4a644328fac06923e90f861e683e0a4c3165c3b887bca3ab01948de82d323a9497e15085d8a4bb15542af84a2a4b717c48f5525989de435a92bc5c70cb51e162f380b100760ac4066878508014956278818aa4a742fc3c852518e6640ca927c57109e549362c986f687ff135c1ff524ba21244ba924c5e10c65491e32287c2a48b178413552438bbe18ca920c03b220548fe2f584028e031c0407b523d809248ca860c2cf218148ee1d79034a4730f5411552378682468a91ac303029d48ce2fa84128e031c9c38052318aa21692917c58b04593ace7828f090a063aca82bc4ef20ad48b603987ea997332dc65c8560a1070f4c841522b89de1b527c7c59104593b2676483491f1d3b361a083431d991fd603787f4a3e7018c8f952298c1e09a2913c627085d486603290608eb71d6c89751ef8bf6104a8eec1450fe946762a785570945463e1e98358a31b033c015518b8dea0f928c4c801209241ba8c1c58b209d46062b98212a18303dc8c08268a0c344bc30d82cf0eb71e543ad8268a0bf43fc2c4921e8fff1ca400647f5839207341ea8591209d1fbe36883e48fdb18bc21747eb8c4210ba3f4d0ff0b1248620c7c569031d1f9e1f987e88fcb01d48c147d9888a46223ebc1fb20c11f3e035919c8f9b11048f747cb80b247ca3e4c05d234d16ce03385b28f870fcc8c747c187da462a3dcc06b23b91ede11a90c0840f07dc103421d83f20872111c1f90445092611a8248849f08d41274247846a091a126c235049908260fb8208841707dc105420583ee08121ffc3eb07fd10161f584048f6b0d8c82f422583f20892110c1f90441087e0fc821e84cb08dc132442387da108a134c23704d1099e11b82668f0311348c647438f021d0a39cc7810e711e6e3e1879a8eeb1f0c3e047098eea1c2238ec7750e391d7e3dc875e8e0f1ee438347938f721e4a3ccc7d90f311d863f587608ee31fd43b847038fea1c0a3cec7ff0f391d8e3ff87628f671f5c3f3476f8fca1dba261c7ef09851c863f787208df31fb437c45bb8f9e16ea3d8c7cd0b751e863e585ba8f3f1f242dd45438f6e150a3cec7b10a851e6e3da85428ee31ecc2a144c38f42130a23fc79f08fd1dbe3cd847e8ebf1e7423f43738ee20dca381c76f06e50a5e3af8296801b1c0c00647018e02003237cc6f900191c1e383800c8e131c2400651d383f6474a8dec065237946a603591a886bf0fd41af51b9888646e213ec23f04f9459e11e9166898f1b6c263424b8bd2092a897c06b225d43be1f990eea44b0f3c84250d187e64342867c3f3219d43961f990e4a06f07ec81b414f83fe053a34cc6db0d310a9612082a4842307ec108421383f6084a10cc1fb0431098611e826088230fcc208464d8dba1932217c3f5085d0c36121830c89a30fe4268422d83fa08b2119c1fd046508ae0fe822aa0bb0ea482e441387e6104a207c3f3081d479e31591e6a14701fc85150c787e6431a8cbc38707020d6220ec60d07da465c20e5223898a1472910c1a70055483e226920ea41b15d40c5426b8c1e08dc906826a85930c9c1c942c385860de4164521f8a92129a90ec6c70a41463601f918ca437151490cc5490945485e2fd91c6a0d70f4c83547378e6e0dcc3e18770a42b0c3c0c5475b8eea1d6a909c5470a39484630686faa41f00fc87d90932319483688d8632a2ab17843069154a417155c29352098b1a14828c6c3eb0bc24632903c23f051947d61f691f4a40b05242b0516589da4592901c23705ae09a2201c3eb0805480611b826aa3ff0474044514780f608fc1aa9146a3fb183421051fb8062078c04551f98c620a428fbc10f005547d62818422a32b08dc8ca51f38c1e469a8f8c0b90ac147be2ef9168a3db191c2b051eb8c8a196a8f4c783011546fe89180848a3314648df449d893a15828f3c3f500fa146c217517b80ce45ea875c7e70fae1d5c04747e980a6104a3e3c3bf0e5f15f4875400b8c22190435e87e30fd21fbc3ba87c70e5e16ec00581a489530f341ad44a5894a154425451e586861d4404747258fda1c923b6c7ff0eda0dca8f1c63b0bb147860a181d909b200fc0b251a7846e469a8cec5032339477e2f89090883f0fb420f519d87da186c8ce91dd868246a28edc0450159476631e80aca34701ac8d191a8a36f1af48db875a89f71b1c1ae44f789ee151c27d51c580d647128d1d1a30eb5475e3638522882b0fcc20a519da33a108a8eac0f70e4e1e3a8e9c575042547462ab85510a39473e1bc82dc8e571fb439551cd868a1af22d9c5b30b5a0d0413551cb894647262ab851ca38f0fcc0278412a38b46848ce808ea34b4694045408f846e023a8e1c5cb0b9a00aa8ced19d0f2547061fa85f1009e117c20951bf8a2615828dec613084146ee0db81f2a373)) (q (ReplayFast.packedGroup 6 0x4fca60bc67919392ee60ff82011772305c11e802b27ee33a41588cc099d30e341c18d8f1afe0b7c67482d111a935fe140867d1afd305e1bd838d058a2f9c60b53e797de1b345f54cc18cf22fa25f3ccc127ce2f9a660c2ad05623302830d06105a60b3c67650618abe15542a6855b17fe0b448654bb986f60e3416281ff04024fac5dc93ed27f208f486a802b07ea4fd45e98bc717b22f740319061086e10e45f2828517314fe61c1837b071a0b149f593ed05ba2ee49fa93f8a7f733541678c06a7f32f4c5e38bd1059e0abc45153f786f60e341628c16a7db2ee41bd838d058a4fb49fac2b1182d4fb624b8d5f8d0a2f7a6a1d1230111348e1de83dc982f07fc10088b9117600aa5dcc37b071a0b140ff8201177200ac11e8cc117ce0ab445c4bb986f60e3416293eb17ce2ee49f68cc0977333a41fa8d430c360fcc691803b182e35fc1428bb9025210e488b4c1799d20fd46a1806b0c360fcc691843727e2305c3c98420982f01ac30d820103fa1d648f982690d0e305c1658d5f27e704cc08c53f18c620a3a9f5c1ff040208fc01583f307ea4fac5f38d231a8600ec9f68cc104fe0a045dc8d7f025211449f7c60d222d4fb615688baa7d74fac15788baa7d74fac15888baa7d72f44140868317c94fa633e8be8914707fc10088a3114200aa9f3c2af17a14f9604592e900be2f1c2488bdca7c709b414753e18bf617e427853df8ace41e437353dd8b1e1b1c0e185208ef70ee41a583dd0eca1dea325c6dd0c9615829edc241047e0b729ecc575017a02dc2b0837d042d4f5e2b4908ea7ab06ec0e0802aa7a715f40fb85690ee14eae19693aaa7a30a7c17153cf87aa163c0e1822ea79b15a49d953cb87aa06bc11553c98b1e06c411653c78b1e06c411753c587aa06fc11553c38ad24ecc84f8596a78315a49d9909f0b314efe2ab85510a414ef611193bb8e76165a9dcc7fd208a0f2c9c682230cce03a4255520b8b1a482c25553b7898a163421291770a3e4ed6359819122f14ece1d280c704114ec67ec8df708723fca9d7c17506694eb62e786b0a757180413042e584de0a1a170c2e507020b829d4c58d035614829d3c17723a54e1e1d99386a74b09b41ae53a3a6ae1b9a9d0c19101d208929cfc17709e54e76136939ba32e0b7a9ccc1b503e54e5e2fb8260a72b15cc83153938dea4c229c8c3cf075e1bd41f153838b0a0f2c35d9382a6eb4dd43fb538f8cda4e361e585850de14e2e24180bea7130f3c1ef538782ea084299ec1512679466e2e4919aa70b15cc19c538383421bcc8218224a17703a485d538187560f829bfc57126114df613682dea6f70424171537985fe1a8c191537784c2180436a50a9814a07cc09b81f5028a01d407d90a8a6eb1e94271535f89064d7a9b9c27922bd4dc634d905ca6df0efc377536d879a0f7a9b5c10905b94da61d186a30dc9143e3d5850ea6cf0944181832ea6c3035c9b0536584a20cba9b1c66d0de14d86068802aa6bf03f405f535d84a20a1a9adc0a503e94d661808332a6af1e6c3fc5355869e44fe89f86eea6a715cc99653518ae640dc81a804b01a6059c015432387460c8c372534f8bfe104a9a5c3b526954d36264814ea69715cc9805349812a07ca9a3c1b5216d4d161d4856f0c9e1b9a9a1c25106614d06262851ea67f10ac2ec533d8d360cca99dc0d904214ce625d85a8a66f05f419953358ae20ce2999c07700554cc6268820ea5f3170497c532f8ae61bd4996c5890b4d4cae1ef838120e94ca63fc87750b294c9e03e90b2a64b162c82c53118d760bfc988530587ae4c12991c3cb0dde4c868218222a11f05641034323a11e0c8a98fc38705814c761ef838105814c6e060820aa633060c81a53178f561bca98ad0870dc94c4e3cd8804a6231dcc379530f879e0b8a986c6bb0ddd4c2e37a9302a613161c2d3530782c6082a982c10523054c0e2b885a68f571eac402530181b2085a97fc2bf25fb0a7432d52fb80a647ba97cc5cf0cb54bde1e6903ca5eb0644979c6b306b54bc613682dca5df15cc10b511380ba110c30d808b2226108a976c5ef251548b6233922ca5d74a7418d9296a5d301640918084a5cf0784944874701194b96020929d2136464a107c04b031a07ec1078560a5c717d43f3505180ea4142970c12d01194b7e30d8268a5bb4a2c094911ea5b71c6c046526780ee499a96cc14903094b5e0198129223e4aca96ac58f045d4b4e0f392d1825202328f4c03503ce47a48c9523f89ba48fa967c60f0c654b3630790faa59702c413292c981ea4b1e0cd86fca58b00c42279272a5870c6412344158c061052960c5ed063e021495fc747049948562f79214a57b04fc07146918d220c3238cc7190ed60daa95dc71b01094ae63d4850aa56f013c20852b58246445a959c5e325154ac6301805521ad4abe0179116a55b00d404552ab829213428ffc02f00b247fa20ac05508294aa62f79272a54f17bc88382a722954a962fa8469238d415e0299056a54717b4945449d8bea4a4a24dc49b0939465630a9194a54318543e4529d86364a7294fc7fb0dd14a762f6824ca53717bc200529986020d6a94bc7af06d549be26c926ea52b1854134529388be104a948c059237a444c043528f8df21c7c066528d80c64a0a945c039055a441a944c03f250f0c64126528580ce0d0490052838162) (ReplayFast.packedGroup 6 0x157c2aa868727562f92a00c5d30cc54ffe1568cb4a7fb032c002820103fe08f4023802b0ba24fb62fe865aa7cf0fd464353e588322e6a042c08525854eae8ef84a0a5a74b4c68d844b1aad4b4e22784551a2d47e615f85bea3ab33dc0f38d1aa37f1b1c1ad51ad863227fa88ac08922464652880c67f1a2d305e02e91bf2329032e0658c171929353e5e98ced19b22e645ff4c17840207fc1bd838d1a9e0afc11e80050be2094c60b802aa1ab2f645ee8be1235a46849f34d95805e00d45ec4d4b9a960bc417689829a9725f417b898e983b352c6ca91bd1839430630991169b3b2f5467d8cf71962017c2f792dc9a5f12e408c4ccb97de34bc9768cca9b33018c8604d4f8b7e00125e8d10101992f265e484430872346a5e4cd13089e34ea5dec033005e2f425d9c05127552ebe02f91152371032e002838d03fe0dec10080cb0e422f245d590d5057e45625d5c48f175611442228bbe97572ebc21b8baa97470afc33148099012114422b8d1690132ecc2248baa8e4319f464e460ba7de054a065c0cb0c161bf633e8d728d1b016460741538cfa351a065c68d179247e40a98129005e08040ff90d5000a17f411e81fb0c8a2e8c5df83eb0bc2125c2478c0b016201648ff871721421c8420184d30cbe0a9c1298251019600ac0c68c3502ae058c40486fc97471a345e491f902a604a45de4153840207fc86a8bd90cfa2fa401a848f17ba4fbc0a98ba299eb1a1c5ef4bc9a3f200142fe91eb0d0e19f46b14bbd805e4fba5d1c12302522f1a5cdc55f0aaa1282346c68d0cfa2ef25ccc0b1023e4752346c68d17562e643438bb29733123c5d7849722aa01945cd468d973207fc1008ba28c1707fc100860b0d1a2e645d58ba3a1aa2e8c959867d218a2ef43e9820103fe43545d185e322d233d2346c68d19012efe2478d128d1b00141c681ff06f607ec10090d5057e1a345e885e30066353c3e987d5218a1c6c1268bbf061e074c0ee81e317962f246b3c0530cc9353e10081ff21aa2f442f1867d22d21a1c5f48bdd091e2f7a346c5fb0d1a08040ff90d50bf619f48488cc2977f4f945df468da5664b5c33e874d00be1c6c343865f0d1a19146a34bbf811a4b440968bde8c17182c0024b9d80be108a305c60b18f51a363468bdf1ac647fc24f8c0c8d1b123c2488be923fe3062305c5e103fe07ec3058633241e1f4c3ea90a1218a1c6c6a78b99173a00ec976840323262e8c2698bbf00a20cb40c6460b8c12183430587170d1a353c67acbaf0d0e33d2305d0a10c15353e01a81e7011a4b4409693e517bd1a365de92d317d1182e307860d0c16182434393fd0d1a2ef45d78cf5891e2eca346d1ad1a9e1a346ca848f1acd1a362fc868d23d63662346c5f90d1a1b2c6ce8cf51aa719148924d4f9a9e4fb46a953fd87ea2ebc6a78d53235a4fb63658d4aa38708f411f82889aff12e40a04d7b87e60fd423b4d5f8c1618ca61fc0050b86305e2e8865a97e317c432d4beb80be2ee60f3808a8f0b17c432e474983fe08048e140858e8e021227cc12b130d001664c8bb906f60e341628c17000a1d24051855b0a9a012402284f309f20ac45f58b0916162fc461d8785088e30d42478c3897e313646484beb809232025f3c0b1023e03323c2c43516111d265dc8c17000a0dec1c682c509f21d2415884971736047c09b89868e930ac41bd838d058a2ecc0958d7a8e47415412545e7813a261c0958c8a89f32e640248047008a2f9c3418be509f21b445f844f997922f445ec837b0a9a0e242ad8beb066e13e49f64005982e00142f38bdd091e357a2f3c005182e2ee43a48bc70bce110c5f045e7805a048c02f80890e2e428486285e717a217a439145e783fe080486a805117b22f242f392c517c11d2601681530d062f9424b8bdf087e017c04491170e2e16b430d90c517a60a04391cbe7220e2f420a9c12d092e2f7a002cc17177200146bf93fd02a61a0c24b8c1282a7017c1f68129056200b405886830f0a347c02a8053197e30fc11a824b0e8a1d243a686f90e461c6c065815301091e1609484390f094ff624786831a7d4fe622b849f1a7d35fe09482b101020dec1c682c51af705044c340058562305c5dc802d06f60e3416283891afe09142f48d7b27fa001402f92dd087210fc68b8d6700a60cdc61c831f15dd00166bd812905620204016837b071a0b1400289870276127c9fc40058bd24a2c3a4872302520ac496e800501994ff66bf85e925161d3438d8c17177200b424793fd25ba47fc02f849718154ff66bd85e925161d3438d8129005a4fe402f84390886021468d80531876078468153f986f60ac41c682c51a9609141bd854d0712156c69d844f1a26014c19b8c3509ea0c7c26d8af09af717a4945874d0e361d243918129056200b4066800501624b7404286d11af6110c0f38cfb093e300a9fbd3f71a6e115469d53f7887e110c6ab4d7f85622ee41bd838d058a07fc1008d7f27ee4354028825703f62914577854d0ab64fe40b184f316154fe6618863d1612113c61d53f781020a1a9f9c4010f0602226bfd3f3182e04a41588bb9005a0a049fc8bfb01624fdc6bf53f9892e1a147834d7f805a35fc97453f78e2e1c8406653f5999e1b4466353f3850232c29f6c4dd063e2bc29f5c4911ac5363e2bf93bc9aff079c65d4ce980ba4652660c20103fa))) (q (q (ReplayFast.packedGroup 6 0x1e2e0fd820117f609de15d80e481eb001413b80770f164f9c002827700ee1e2c64c80f517322f645f2802f27d12f9600280570076022438a905324520b44307803b222e351a5ecc00500ae00ec5f28ce51b0600bc88a4b99a23e2e646b68d3e973311145cc478b84ee125c002827700ee03d401d878b17b234fc5f28ce5005e46c25ecc0f504ee1e2c01d8bd90c1a445c0178cf497b303d43438d368f172f646ad84451a6d09de07a800500ae00ec64c82770bfa1e2c69f8c0b17ba02c45cc91ff0e2a1c9407b82d3182747ac6a34b99886211448638d128f17001402b803b1732111430692af0c1a11145e3878b27fd2ef630d87c8973332646098be51ada2e646c182770f8317f48f5427781ea001402b803b19322ef488f80890e2e431413b87c098bf09bc16e47c19a7e4eac3db8cb684ef00ec5de8c9901ea447c9f7800501020a2c13b807b0076015c5de8c9901ea447c044871522121c5c862801d197e2f946098c5f25da4b745cc87c11a3e17b46c18d89248e361a88fd1271ada34fc2288d1322b2054a6b6c445088635b260ccbfb237a330a07ac005010201fc07a828a901f11748f740f5800a01e403f80f5091e203c88f8c190cfa304a88fd3ff0e2a414c9f387cb2542360a407c431218e203c62ccd1f089e35b207ac005007603d462c845708b2355a62ccd5b08aa35b207ac07900fa01fc02b80f517ca317c6098ce52812447a07ac05700fe01f403c8687181a31645ef8cdd27fe00bc05882cf01e94ffe8ff8bcca7fb19143138672a7f7429c37353f98f5a1b9a941ccdd059e3032869c42708e531362fd83f31976116411f855f03fe15542a6855b0402014c657802b197201ec3068c4d03ba140c8fa8791217e434c86b5241836e07ba8fdc12f000924260ff8201121147e60ff82010ba2174c01547838f0647ea88fc02f23fe02c407ac0f50e2944061a092ea9ac70b3c0ed834125d2448c1324cc188721082657c1ff040208fc03f802a846f17bc020911f220d03d611b872520a609a413280f50b6e066c37c4c7b859e264a61fc58504452f6621f93f89747358c8ca8cdc973715bc1d486e69043411c1ee480f88a2116468d47ff8a66065c62d472186922ca227cc7ff02c9032e22187ce807700145e6811f02522fe40368ba0800b0014065803b09f211bc5e68721023e125c5fc4005819613e405480a3071a07fc1bd8201000a00ac11e82bf195e204a002c03b019613e423280050f0e02ac054846f0862203c5e68c81192a321c2f08b9b06f60e0c13f8c7507be31ec035882106ce09aa5cdcc711902100602085ef08024bb2390c721192913e6002837b071a032c27c804723f1179e5cd85e7086e113469d4b9b9a26347c2208d1a8bcf179c69f44f983fe080427c89098b86171401544f9800a032c1c681ff06f608045cd802b0ba213e41428ba289f308040ff8b9b00561744002865f179a08040ff8b9b00560fd400280cb00761e1c2af838d06f615541c182bf04fe2f644848d1319aa183403584f90f0e335424b9283180d2f661fa8ce51a7e186c0358bd9092e4a0c6094bd987ea157c1c68555070613e2484c3f5071a0e0c48482df19824184468843702a524261fa838d0706125c16e8909086e3364605860f251924261bd838311a20bc41ef8908973700141c6837b047a174c5d147878bf6012423584128bcf10d46b644f985be3304255403b81961e1c11f803b17be00148808645071a07fc1bd820104fe0afc5ec85e70056170c32f403b81961e1c11f940b071a07fc1bd81fb0712080461f812b050609fc15f803b07ea00ac022809d0146027c19789bb09f211245cd8c3112b2251c0ac897e89f332fc15684f880771a1c68f8cbf1a7e00ec15685ef220e10cc200d09b080146fe01583f5094530fe0658787050630fa880d1bf22024fa45f2510181961e1c8df827f27f60dec1c682bf0abe1554250812b04fe08fca0581ff04020fd4015809d014626ec88084f9089249029fdcd630cfa356a880d1011a4d49061568cbea37f032c141878697b32f7c1568f0697374ffc5ec48a3836e46fa3c3c0cb071a0dec1c1820103fa4ff415f878724822e6c16f81190236228c657d4071799228ea0688a297371e1c6458b9b280632ba9d5c55f0aaa15342ad8bdd055a32e2920c7871736322c9d5940324814eae65793ab27cf339433e8ceca7570b443438d82a48331d41688c9c995f127c3438d3e8f0f0dec1c693fd057e322c00293ab27ce41848ef8caf28124acc3a6878722b249049fd540998260b3c6724caf995e0b3c5fd53e7871a0dec9fe82bf000a4f9ca00c5c52801501665791f3197d4f9e64593ab02560e0c1c682dd17360dec9fe82bf019600140ff8201281650249f3802b280a50341568cb5089232faa06c09d12f950162af85552809502e0ff820107e60124015540999164eac0958b9b019607fc10093e7281600aaa02d1df094d4eae1c6837b27fa0afc64580050abe155425391df187f1a1c5f24b9b987e10641bd838d27fa0afc64580cb000a4eac5cd9403280a502421e84331a3d502609594092817028c04e89baa81304ac0ff8201281200aaa02c12b03fe0804024802b280a5026a04940b055a02a4409540b8d0e32faa04c8b3280f0ab46385405887a10ec6b65403800a19141bd838d27fa0afc3c253ab8832) (ReplayFast.packedGroup 6 0xb743c086fd17320e2402b8463089e349c8ea8c1688c7316c6b18d028713301c2278c0e84ef32641fa8153195e02040fd820101ca0aec143423782a6326407a838d03fe07ec1c18201046e1bf45cc827707ea32bc231849105ba123c83088cd0056015c03e8389226a039408d82a705762eba1c4c383071a0b7483088cb119e0e2401d80890e2e1c5482987250e3246545e98bff18a22eac1ab8b228e33157c2aa854d0ab62fa467690cb2596319211bc23704ef1c64643423782a608dc8fc80f517e2326211bc78b01ea32648e083f502a632bc1c681fb0706080402b807905ba1e0413b82368f0318848b142378f0208dc33f8d17174600d46a1423783f608046618d2717ca08da3c5c78b0e32001401d8057193203d42f88bdd005e022438a905324ba01dc66c919518251e2e0a980050076015c00f8c9901ea17c4040838d070632bc03e807925260b7409d8d9501121c5c3c58bd317962f1c6b18bd48f170e241c1835703fa1e2c66a8c5117fe0fac058882312ee4b1c4d5478b977e1e2c63d8bf4977f31ec601478b87060e241a0835713551c660a980f51932106402f8719005e2e645df800500762f7c5f08bd503ce023438a910923422fbc30f867f0f162fa25dfc719006631c464c815303f6080413b4b99806600d40fd82010dfa365413b8cb48e33017c0a980f5193207ec1008b990e322efc37e91350262039408d82a70576022438a9109183208dc60391bd1a4d2efe38c93e48f0304b43c04baf990208dc6384bab81624b225ccc005083203d464c875b27ca326407a8419000a1d6c02f803b01121c5482981530dfa2e645d5805f01121c54884828118321c5c86290a10832367494e8c1d0d9a435466592ed175e346a5d5c4191a9e418496f4b9980be00ec044871520a6001403b8c9d232a31d23adc38d0706191430e86730eb6125c62f475b8abe15543ad86728f17157c2aa91630eb7045425146fd88d247ba0a9c00f000a0134025804f005a054c38c875b0f162e6402f8bbf0dfa07845f9808b17561c548848c1897e7349c603812325211bf60078005009600b462186fd21812efe6858c030c264ad25d5c80903c2461c3a64b999a2630d465b8c0b19f617bc09192e68f1707ec0078005009e012c0a987190eb61e2c07182a7009a00b46488c2318e249bc640478b8abe155409884a08eb7003c002804f17911c6664c925b01e91a3630d875a82a702040a982630d19054e07a800f000a0134025804f071a0dec2aa83830a9a0e242ad815318ea1c6423190df092242bc85186c7065e148427981b717321e2c65a8cf723aa46b25ccc00f000a012c611478b8f162e640918c0e8f17078c861471982a6003c002804d0096013c3c5812d0e311e2e07a800f000a01340a9804f005a1e2c5cc81e3011a1c5c85090c5175633dc9548cb09757003c002804f009a00b45d58cb5247e4fd25d5c809253a34ac3688d329733346c65d8d0313e717bc97348098bde4a223e5c7cb1296056c4ae47cb82c605744a1478b801e00140a9804b187630b40078005009a012c613804f186217bc61c802d01ea32640f3808d0e2e431488382a723be19fc62147199a2e30e47838cff0f12355a346c00f000a0134143415382a6113c670844f01ea003c21887eb000a0134025804f071a0dec1c1838925a6123c24890af21461b1c197835b181e32ec61d8d731a0606dc169831903c227ca0a9c00f000a012c0278c3119aa054c0f18d1a82a7003c002804d009e32d40258c31005a0e341c192d3092242bc67b8c0721460c64974833b0e3103d60408c9901ea054c21892170d1a11444048bab0f151a360a980f5193210c490b8c588c1708f4026802a82a73254040815307ea182c0168caf051d182e343815301ea1a3430587cb07ea1064657804f177e345a305c0f502a61a341fa860b195e013c3c5c67d1a4d1a36346868702a61e2c3e5c48f19ba0174247849f181a048c6a187ca8f171a34305c68702a61e2c830860b00b22e645ecc12301112e6638a905324524f9a3c5c0e90c151a3634381530d1a1e2c091860a8f17127c24787818246303237ec12317e51a3607a815307ea32bc02586870d1a30e433e848f18851a360a983f5195e03d40268687010207ec3468717214243143c086fd093e123c78387b7054e4af2346c089011a01640f1868d093e182e33e855f0aaa15342ad93eb2195054e07a80811932054c305802d006a00cc0188bd90f1612b40fd820101ca0aec65a8479242d1e2e64c81fb04021e2c07282bb196a309c2fd90d709de32ec6268cc7280a446c3e6460b83f608043058b990236037a5ccc6870c164fbc64c81fb040234dc89a813101ca302c15382bb00b232dc04487470f6d182e64c86450c16013400782a701ae2e6486287b718e12e665cc878d23fa321a5ccc20103fa017c02e805919b2302c16c81188c170134025804f03f6038c08d860b0e2e022402f8d13186a32dc2f092e719f5182e64c90c50c1630c465a85e3049a197c18f85f91a55182e85093ef186a1e0469d415381ea182c08d81fb02a6017c306867d226a038c016804d054e330c3db910b0841182e07a8b990c152f9615380e48f1707ec100878b01be039409882bb1e0d2e6664c802d006619f45cc4bd98abe07ec2aa854d0ab6080413b8cb8973307ec10082771985)) (q (ReplayFast.packedGroup 6 0x3a433392df187d4bd612e87d8a087410c64a52f180e24522932c07124c94bb60228334a5cf19b46a792dfa0864e3296ec4db0dc94b4e2c08c94a597036c15f52c9832a0d3a963d075070e0cba961c58521e94a868ce851ea3f30c048fc906b0db64a82960c3b906ce0f7219bd06720ba054419b52bd8606051419752b5873a1b92957c37f0606458482752a98322330a950c30120d60f4c36e8ceca53706c40f752938b1a1fb2948c6af06694a26357817d06694a0e0d39160a4f31ab412c833485430a846c44d839b06147a93bc42508e549ce036807503d949be69d8806a4bf10942525259836a10a4291524797fe49168218220a47f2ffc97a8220a47b090c6c351d5877e475285dd38d217630fa91cc1b10eb548a6845878aa4434124399906720ba054434d90c2a42b05d49b251ff8ac6418a8fdc6dd053a0e4a8fcc3b104ba1ab419851f7a30e1b926a7c5851a9d47563f887fb23832fc469d51bf835a48828decae919ea296a8d6c69b04a24eba8d3c9390055468612e86ad0669461e34d8c58a2c3044c8b0516784a2193c34d87d8a2c713148b751598ade1b9a8aac3c70445454682486e6a26b04548fb506983fe0c0c83441118ade0ea489a820682170444085514584b605e419a4d1781de0f1c68b5135a1164172893c25b226d447e2bb8560a23705b40bf802aa22b06bc3ad510b8156437e0c881f0a1ab451c0f94d43961e350c5c950cb81821e2a861c251066935b61c38379071a35b2512ca2503422782847c38706f20cc2085c10b005541c60b4802a96eb28345ba8197157d41b62b586e68dd315ac3745061860a1a626cec657161d36562b78a869b1312043264d87860600aa19bc69b066d360e2ab84a09ae740d46ad82169adb41fc92f83929ac70bbc17a8ae89aaf0eec6ab4d5b809603826abc3b91655353e077822299cb339419b4d47904243d2152c04f21ad02ee05d82a49a8715ac8364c0b8aea302a69fc3b920f134ee3bf83dc9a6f4174699c1510d3613da695d0552401349e20386049a2f160c1114d13832207ba613c3b3184d342e0d085830441340e0be84f699ff15bc9d94cfb860209b41ac4cf5a0de15bc84593b299db1764362827b06b133961c382c699c30c941634cdd8c7a1b6266cc69d23691b1636086c50bb133561d99034999709441484cc78b1a129a661c4250a45330601e92c0997f183c93c4691886e1a4265dc05d1ac532de0fd93d8996b0e749ef4bb980ba2ee25f5c44317d532c62f79276995f11349224c9d886e4552601c6af180532662ff840e992b0f249b14ba38af62e8a63ac05f198131c626693a898cb13149cf4c5f8b0a4c8a62dc3a1211d31661d8934298a300f4961403f807e49ca626c063234d130e1f884c2852f08e414b475d84721d723b7c3ef0edd11fe1f7847e8ebf0fbc3af4bff8b0a2ffa5f9c3c517e51e2e1d4878a9887010494d4c3b8c4a458a61cc06b25bd30d62b59368986300fc91f4c2d876a4c02613c5752631308e1e8918297df0ebc10a475b8b222fba193c5fd0eb5051e19381468abf17fc2af4c1d87ea32ba60cc46d24791fb603f87ec982f01548b34c0f879641143fe8c0e98270f449e34c0f8b0a30365ff82210d6606442904c0ba06a085c05b90ac980f060410c4c03860245425ffc3cb0ddd2fee1d4856f0e664124103933d20b92fe62b5815b0752081a5fac26d22bd2fce2c0930c97e3161482287fd04420d143774bef87ae045c1194be98afa165a5f2c3b526a12f8e06c938697c315ec2b4859697bf2f8c5f0856097bb070c91c4bd58766085227cc0b1006e13e25e9c583032e08825e5c10702712f262bf85990e5e1eec3339045228a03a41114bc78b222efe083904e975f165c5d5d0e70ddd2e8e294907097330f4c97849bfa1e616624cbc1af07aa0d5a467c38706ee094416048cb85be0b8c05b93328fb30ec43ec47ff876209443ecd31f26851e2e2b782088f0301dc8a4475b809a0aec1304691806a17843ec860d0bc245a401a87d30fa2428488484030a5a2e7213ec27d045d051e0a386908e330174914460ba142431490a455f80a649622aac4672479118e037814503d207321c1c1ff0402182a135c34104d509de03a81d082a729ec0638b0881eb03d45d0815304ee01b48fd42779932054c2af80930862118c0ff85550a9a08040028277242e169438c83f5195e00ac6458c8107060e3416e8447181e338416784af11b51c6638c8d3b1a6e111c68947198e32346c21d8d168e3310d42198d568d1b32046488435190d157e0a984630abe07fc2aa82010126001413b80a9237e2fe41c1823f27b623341678c7482a7118c0a985e7a26a00120a9c0990d1a001401d838300e20e3403682dd0e32054c03985550ab601bc28f8c9903fa50242f3875b012a26fa3adcc51059e2fd22f3c5e70f0e4a0c21e84531a751c6603985550ab601bc28f81fd1322265c4b680950ffe25220a9c68d000a01cc64c875b00e6054a346d13508c7003c0218004871301ac3464277826a44d211bc0410bde441a0a9c55f0aaa01b425540f5993203d40a9823704ee2f2437e93f684ef054c07a8c990abe0e342aa838307ea32bc13b800500f20b743c084a707ea054c6578c9901ea08dc37e838919aa113c670438981ea08dc1fa8153195e09dc01d800500fa01e464c8383071a) (q (ReplayFast.packedGroup 6 0x1b40f95475875a0f3ca3a4c078aea0ed406d8c069a9f0f246a754d180a20afaa5cc2fb2971533e2c68c0ea99b06bc0f754cb963e0d8c59554c9873a1b9aa63c04f2295531635f84cb0a39530e2ba914ca98351349d75415a2c2505401546938c561a4aa5fc295073e1c0a964c2ff06ca4b22a5ec5bd0bfa50c2a2ac58d28aa331aa5dc0110042062aa5cc3e517054f661e9826d079616145fa93d906b152de34786b0a96b199ca5354679e02419ea339066a967095414447c18f820afaa58c023003a04621a7c365069d52be32782c2a95b42243bc46978d2e1334186544987965122a55c30906b152a613683d325bd487e2a2921ea94f09b41e9908ca87f0efca1f54a588ca02b2267c4cf0d31528e70a812b1e5d1dee17f877a9c57524c3784da39c5604ac0968da2a3b347641434e2b9c5604a46fc477b86c61deaa50c0210026037aa4fc02101bd527682287fd21750c8e351856b02ba0c8aa4dc3ad26d952662128478a8ff419c82e815128fd51be82e86b328dd525ea32908b1869524e1d49492a92b0da4a0f8c5aa92720044038d3ba8d634eaa48c6c70dad523e02180dea91b16f4339548b87a20f7aa44c3d12109521e0cc9140a90b0c1c1ad47b58d761ed2173d0450ffa30fc9c680e90cce0b9a155c2ab0ee5520e31085d8a90318f4147539b87a609b4a408741100a2ffc9c686b30cce4e6aa40c3cb0b0a30fc11080e9032251f6a3e8b98a8ff1a6c826547d870e2fd2a3bc3d328ed51ae1d4946aa6230c1c5fa43c1878219b42c09310a8f709b41e8903ea2830f1435d914117e551e613c82dc898f1a9c2635477a08a1ff491f8387217551d614c908910021cf485d54738bee0b0aa38c6770dcd51be34d86d2a8db06dc904546b8e6641248339469863a4172a33c31f20b951961d0856d02c6081aa31c77928c30ee41ee5089875215bc3999049211142ee1e590baa8bf01140c24d0b8786342a844c78b21121b9aa2ec61f0d911d86399820686431cd43b08320a8b71aac2ec529f8ade0ea494f878aa8b30fe41f984f0a8af0134025832ea8ab12ac21284bea8a7191c2555451801e061aa27c33300a20cc2a26c019001e0382a25c585079608825f8c3cb17e130fe1e58c3ea8930f7482392c28dc31b8498654478dee1b8e2df8f828dc31b841d993890dc51b863709447207a1b8c37083cf288f0bec5838cf514f1511621292a18b1a4a82a21c199032a2b6212fc17f04be0cd2a20c07b05c150fe93786f0a87b0a7c9c5543b848208fc16f543789024532990d38d0796161499054218bfa19729b2c3010d5a1aa4676511d8dba44729a1c66f0ce21762171c7fd05c64cfe333938c85c70f0c0fc90450ffa30fc1a380e90eda0a4c17151bd837e06e40154347878a16145ff83470441358e26685608dc7358c8de86e30dee0f441d983dea34f129c2528481267d24d649a91a6a0db160435d8bf30a5a13040cc850e83071abc2ba81828dc71b84a1082eb0dc5350e3f886e68dc71b84a108d630dee46f41d98aa9074e195c3718301079a300c91f8b430fe241b2371cd6315521b84a10865707960e9c37b91bd268616346a1936528761b8c39e869b286d350e5f790631a86151c60787f0a8772aa44fe92c3165548fe2c283cb208a1ff491f5439865e18041994d6387ca1b846b154338d66149a957c591255d50bea198d4e9ac7358ca178b32a86f412437385630ad62d0c0c1c18320991b8e1d385850796195c37187f1208a1ff4961822117fe2caca1ac1910d6612a2a10d42115d150ce3a08372a8630a241488071216d50be17782eb160d50b62fe9090a85701d40e351bd85e61b848de54298b1e08ca832d06520b9509e1e8904ea84b164482c44a9860212a2a11c7f10ffa4b4aa10d33315314a7e39c929ea83f41dc1ee541d897e3da2a0dc299058150667ae8f6509ae3d02a0bd14f001e44daa0ac1ad1f1d504e2b6839b02b6081aa08c06d00e20b729b9c1b326e54d969b289fca8170f441f146298c5219ca9a8d35125854f6e2c283cb06020d64a0193d98d66064492346e1a7b64f641e782fb07a62da41eb8ac907020dfc1d8825118b20cbc160869b0c9e502c50b92c30e7a41243578b870ad61b82a07c551280f034c05f53d985f6501c9ec540b82fa05d4a058b8714f21ce42b583a90ff61b92a06d1611f1d502e0a8817514f250261d49066a80f4f6c1e6838106fe0ec4a03825118b20b042fc83e50da20a440389257216d418626586bf0d524182a03d3db06fe094462c87ef05114f6e9ed930ca48b0f2c2c292452719501621b8deaa5bf0f2c96f53dba44a4f6aa01c30106ad0cde1d48336a7ff07646d553f7845e01d482753f5876205fc06d8210a7df1fc43fe8bf2a7d715142a484aaa7d301bc0e353e78bf20b0a376d0f9229e0b1219ec33d0dd94f96212858d09414f7e1c382bea7b70bec9ed52c784a20ec40228043258d4f6e1d883df27b30bcc59953af808602b26c1c58d1b054eae0778e3aa75320045f95369802204629b2d2e713c14d8e2688560a6a31d044028bfea6872cac5a28aa9267b160c1e58bf303424912999c3c725cd3db67b68f6f0cea3daa192c32507251bb61e0834305aa1bb2991c29d1b114c7e0a881f0a50716441179283209d4c6631e828ca61b0bec5c1522187524882980c6b30de54b7e14c82dd211a) (ReplayFast.packedGroup 6 0x479cae095a303be1da422a90c71e0d1da62aa86cf0d9a56dcacf87dd0862479cae095a31ba2105426985b3063a4b8c6d545b386820dac3b3876920a616caacfd02d203e11542aa8e048fbb1b3cadb843123ce56fcae047698ed21d9c3ee90532b3d57067788ef708aa15546dc55bfab460d04adf55b5ab6a07c42578a04ab7f568c218863b0d9e1554209802d00a656d497555bd802a104aadbc4312b6e48ca19ec66d067956deadb85550862124495286cd0c3e003c029842f21ca563c09b84beab6f3064adb55b99cde077c71b55b7ab7256daaddce6f092e40aaadcc6cf1eea110c7ad55b78d9e373a3a8c75123513fdeadb8ff71ffa10fc8084ff7888611547fb55b79bfe37e421d8df2ab6b56d46ff81e51b5556d60f381e11d615686ad08ff71faa111c7fe55b3889e00d47d78cbb1ded56c67ea844f1ff956be737844f1cbd56b6ad68de91bfe111c6fc55adab5a11542278fe0ab5b3f9c2259010ab5756ac6ff84391fcd56ae21a84431bd15686ad08fe708664042ad0c419087656827cbcf971f3556a682a87b8ab4f01b405655a580660222ad1c6cf1e7944b630d912cab433f8421a8ff69f773eec7f78f951dce3e940ef834106360daaacfc6a50b6a4a12895d12b0499101602084049d330c7c74c424f8082093aacec52917c155aeab5936eab3715c427850e78afe16648738bfeab330ebca7855978b0e4d025d5c57d1755565625784b51375514600d94509bbb37740f3844f1f7537766f48ddd086a077c6f991e71b71426e21c81db1ffa479c77b4405a1361012ac9c3ab2ad20f8a7cbcf97086a3e52ac8c19507864eeaac7c57120994f86008800f014252ba8f6d3e10cb61b748f651afa81246bc110558d98b646bc5e9548785fe521aac5c4b721fd56262be839d0b321eec3de87fd20924dbc37286b30d361b5299bc301266d1dce14a8773192950f661a86a326e950ee1d08206a7af1f8c35e539f8aea4e7a5f5c03317d508961e182249b2b159c6ca4c038766300a267c3a127ad0e36087943c86170c2c26742a18cde0a821bdc38d01ea193c1bd82c4a7f700cc7834bc987962f22953c041254d232ea1d88caa7470e749d153b98b0a4ee2509c56727f5283e5098b790a6e283a509c53b0a6a284a590c3c5164155ee1cd957aa5eb17cc97a55878aca43a62be90e90b2d198e2e185d10cc556166f184491bf5560e82b832eab030e9c372557f874a08229fcd3f90b2d55f60bc825b065d55eea0f8208a4fb05a493e55798ace165aabbc5ff21ad5436077950caaeb0ef45e9504197f61e2c1c39040a21f0ef4887515581de4552a85c58d0a3d153e2a7950aaae701f4217473b8e761662ab8c62f0bb155be57a933d160955462bf87310e6641143de8223024e1662a84d5512a1154b6a968da5025a390aab6c2a30c9933966728410aad7544c4024bab97561662ab4c37f06ea0cc2ab3c17503e947268e484aaaacb008400980e0aac705240c35557847a555a893c3b10582449c16255618a021072aafc5530aba1282aaec4511fad5426a848950aab71c4c61f555987360822aabc241058155562b28b7eaaa7479c36a55518a7614d44aa554f8a6e2e2aaa6c05f1939552e4a78537136d552632780f4a4fb133493e5547aa8e29041778a3aaa8f0bd41758a50aa8b15944e05543a18e103c87785ff0669550612b8053066944fe1e2913f06a154fe1e683cf214554f62b485651505339602a8ce4aa77251429b8978975f15f45d75539876605fc0278210aa6f0ecc91e8333066208f488d5535873a348aa99d1470a39481e11e920684fb18b48a3827caa5308f4a945531882600542ec4817aa62205c1748812aa630bd417788a0aa5f454439e527d860649f2a96c123024e371208cc011001e0462a95cf5d0d0e3daa838c04b20e154a611f8286aa4f3fc480484451be9549678082b31e69548e7b5860d1ea10a962fd82a49b4306849dd4121824204946d0473b8e7608829ddc57f27760882880cf091e3e38747b88f311d7600e4880426b80ce09aaa90c17902d24582672c3b1009e014c6724e1baa42386c0948dc4aa4304ac0968da0aa3f05a40bc9134aa3b06c428f551b80ea01dca015519898a4534243851ea98f531c2795517876607ec6c3d07f1b0e0e4aa8ac2d3059e3c8aa89c7750b3154462bf83bd2a1f166439d8222aa1b0f1c6c753bd8afe0ef49de550b8aae12aa29fc7750a7d542629b89bcaa0f14ec04184b108b54af612892bca1771ff4822829907a642eaa82c5751859540e08393c8aa03006c007818ca8b7041c9e542258b06068411246a78d4e516aa7fc0a5027d53f61ea8bc6a95f42ac0fa515987521ccc824878b22b20304a574bbf8b220f445df54fb84da4daaa7cd0870dcd53de2fc93ada75a196aa5fc2ff297d53d60d9827906b92dd60bb8218944b28945ba4c658aea3192a79c08b0e8e441aa78c575042d4da60369369015953be1369197173153b603d90b6a88712fc2524277a9ce09daa15d4e728552896a218a24a597094c96554eb81b60d4e0b9821082970d4c0a554e9808644daa73c02100360462a72c49f092e11c2a71c243004e00740e48360a9c317fc35854df84c201440fa414b8296537634a830ca9b704541705307874215b498354d98a8e45da988c1a92621535e3579336a9ab06848a054d3836a))))) (q (q (q (ReplayFast.packedGroup 6 0xffe142827f04b20fd471490531a0e339c36e855d0722154c2a5823d093e361430a82d104ce0ffc1a186931b150ffe6c285fd0cf2360213bc0670f720d048ca8d4104ca203c6c242599c524424829827f070a0e2c2ee87d3214209641ab82770c1e47cc1ff8067250a46546028d0d1a0a47d424f8cfc87ff1b6c2a9855918a62fdc62e846518d60ffc62b851f00d61b248ca862518cd0ffe36e855d0722154c2a5823d07ea18ac3498ceb0bfa180462a8c6307fe31a2232cc5d068647141338c5705a2127c633427784fe31da12cc27f0bba1f4c85082770c0e183c12c8e5e84ef38a482986db04ee11948f9920106763004604862b1823146c3644c09a212414c8ca920106761b6c60486c90c4a44bc6a44c0989fa108c6444c019c52414c8ca8c01180a343424f924b19f930067149053232a44240478c211b36127c8978d5088cb09dc13f8e29221211942108cda88cb09fc2ee87d3214209643138c0084b309fc1fa80470dba1b6c2a58559047a33ac2ec8cd70c0209646788c31185607a40a2925484ef0a1413f8e290bba1f4c85090530dba157436d83910aa6152c11e800104ee11941fa862b0a36479c3498ceb0d92180419d8c0919c6335c8c98cf0981347cc13382d1183630446049193183d306ea728c9e88cb09fc23247e585e6253a13bc27f04ee1196644806b18ed09de13f82770fca1192600c67d19dd1f962488e0509221f94591c6871a011f961a186871ad5119613b827f1c52414c63b91f318420d0c602427787160e1413f83591c52414c1c7827705ba11943f291f305a2306c3138ceb212a30223f2cc0105a633bc3138ceb212a335a232c2671646300423280a919be049c4c6427784fe38a4829827704ce31da13bc27f18ee09fc168838b070a0d642ac827708c245dc24f84631aea34a49078c4484ef0a1413f82cb07160e141ac83f5008e1b7436d823d0daa18042ec83f508561f94052928304ed38a63e8827f050a177464b4ceb8dba1b6c11e83f30c0617621ffc5e507fd203e167849f1829177602386dd0db608f42ee83f519d6180c2ec86270d0619f43438d91101e3592675c3f50dba1b6c11e8ceb0bb2181c31392491af319f46944ceb8bfa18046bc860f0d0633aa6bcc6832486364a2eec38f070a38a42ee8d7905960b747378687092e337a737c3891a2a4b3469e4d799af233f466986871a02125c90c8c049cbf18343078cda9af31b746bc8e538c4a19ca6bcce531cbe34c49668d789cbf0d0c96785e123463452729ccdb1b56335a2eec6dd0db608f41f986030bb218942ee868319d61e1c702c68719bd177672985dd0d061a1c70291c51a8a1e1c69c4e059f021e1c6b545dd9a22357c2ee86871c09394e34186871bf138a67148e378cfa3522714c67d0d0636446d58d290f0e1a1c6b24e059a121e1c6804df99ae21e1c6ac4df38c3631346f4d055046d377615791069bab0abc7144dd18bfe563a6d5c5e1086e45a26d1c3af0421334626b85eb0d49333e28086170d793306243914c940719b439747dd896a03bc3ee49f5874e195c50947dd8afe159ca8747698afe284a3b3c3ad21111cae39990490eea063e0c7905c8b6b056ca04909f2b3916ce2c583d1045d123615794f280071b3c001848d05063ca2246c7690862568c367848d1bba3f9c84d8dfe891b1b3c3b4848d0a2756acad88df2891b1b3c36695a30ed2000cad595ad091a12446e78035089e56bc8168faf25d20a0438b8f9b218a4a72246cfef1f4a37a47ea828109223e5472f803325d21d1c94e40038d9e1da47a686cf0d9a568c3b480030e5610c421a848d23ce3d6a246c6cf0d9a568c3b480030e56113c289848d050a373a289c6cf0d9a568c3b480030e5610d42278263200e407c77e8e0509220d0403381df245a39c424786c7059e0b8413289f50eae02943b5898d05f60db2246c6cf0d9a568c3b480030e5610d426b848d1f2e3bac18d85b2891b1b3c36695a30ed2000c39584d70bd6113c246804106364a742d987450e963bc482987df09221a9471b85b51899123636786cd2b461da4001872b04c633447678ccf1e0e37441a081df092212349168e53091e1b1c28982cf090e0b84593856113ea15c405294548e57098c2188fe7205a404439595ab1bfe3ff48f384912b6656ba395c2851f36010494e874520a61cac8f38ffd0c3601ac62691952b751cae94e874520a63bdc3dc834100ce3ff4975826509220b3cadc4003886212b4ad695a1050a0a0c91691e709fa1f740018fe7205a3e6c77b80410682019c94e874520a64654132902b059e127c7374003888e3fbc7ca8fbb1dce1d9c1a0806703be1cac00192ea8fbb3e942238fae8ed310c4ad186cd0d9e56dc3b487dd140640b47d7828305023fdc6ff8f9b23ce570424e81db025a016c0298cc11d61280e3ee8431087611546d1959f1b56479cae081df140536ae14282811ba9368e7fb82831f4d280e2aa8455086237546e887ed093a0c6caa080532b6a36ac0f8958f14051f762189011203e3eac14182811fee37e49fd8f0723ce12740f3929d2b82013c3a6805b1b464aea3b4d5b70d9e1da47b445b383be16ca3b4c6cf1eea1b3c3b4843b1eb51da636786cd2b6e567c3ee843123ce5704ad185550ed237fc7cd81db082a134c2d9831d25c63ac23b4c6cf0d9a56dcacf87dd0862) (ReplayFast.packedGroup 6 0x30ce49c84350872000c3688dc71ee23dcc7988617050a0a0c7848f1f008201ac1a18d2b253924e61fa83f31e9a3cfc36880031e923d2c7a18f2b0d12185c2218dc105063c640358343127248024a0cf3f08763d0a49cc7570f66333a42ec451280920ce6309408901708e411d87028fbb0f1c3ee43e9924231ac1f4880b127230cc4a09497184220cc62b894104060fd4014801707e611cc053885d030e056c7544c57901630cc49c8941292e20cc25c8920986724e41f48c6b1866315c610892e98af3d742d08f7498670fa46198c21192632442c49072986724bc49ccc33127131561808bfa927324e4405cc6b0ade337c1f483f30f7a315c63b43e998d624841d4856f03ee0fa460f8c8d0972336c405882918ce15e42c6859118aa16645098933112e1eec32a865121ce0f2c29484c10d6a1ae46c7879d0f3e03ac3b74c6798d6307c66d856f04060fcc66f87bd0e664124633940920ba15dc49784db197d337e2be859899b700a400f8017004a24d266bc3f507e6334631e80ab08ed32fe68e8d1b20e531561f9857918d615bc2a28c550b321ef463bcc67125d31566468c6b183e24841f983f9097220cca4b894118aa516260fcc77183e0fcc2cf85a1190632048394c9f82a25022646cc6b18ef0fcc7a04c6b98d6248239ac7350f4a138263ac3bf07b931ae25683f307ea23ce31e8470906720cc37088f298cf1ccc8248d37281131868458b9a98af1ccc824940909ba4172619c3f307f215c46198c5589e6311634d8151022130ce1f983f92b3530c60608c2ba4522e6a610c4d709b2044260fc3f31e9912362f4848c983717b4020912b19a1304602c812508ae022202dc05b0066076c0454bf7874e195c2b386e6976f2edc7b58f5d087a3d425edcbdb1d7214147ac4bdb8a0614047614bd797ae39f426b8e8897af136c26c8f48978b13cc9a784f4978717a46ee4bb7976e3d7c2208f4e976f114c21d8f5291fb1914a46865a880701042014705a3ea314a37dc3a920f22e6a340c6af0665180603291fc8a4b077c3824463867613f423143898fa244243068c74864f017c01881e1011509de69e8d6f087a37e212cc25904ee0a041938bc30c5e33ac1c486010a4a2eda300c451089a2ed21c4cbad1a42116468e4327978608f413b8ba70bfa0c9c14086810c020e22340cd5d0d063582300c6830cfa123c6c84327864e09dc140823d0d0218045d386871a811a0637d82770502096411e88fd178618bc5d38ceb0bb62f143408d2118c204b401a805b27e52f16256847b2aa52f0e1938c88974f1b7436d83f52ae123f6343832704ee0a0436d8d411b0219fc1fa85fd1aa6361237dc32704ee0a0412c86dd0db608f45db8bb107ea18bc2ec85fd0d062eea1fdc5672b110c9e12c832704ee0a045db86dd0d064fb45dd4327864e0e2613b8281192d0c9e13b86dd0db61834222832707e6180c8928c110dba466433e865b1b210c9e222805f07f60c9c67c8d0f0712095c1288dab006a1f5438d8089023604a40918bd722963012193c05f193a0c9a1c4c6010db61ac42698dab21260e22193c32703ce3472193c3fb1a5a1114306805f08421e5438e808b25a21a0c0188bdb1a4a30cc19683268d271b6c31683550d910fee222860d00be1bea1c4c5e108a246ca13bc2770d26325a13bc637047a17dc60a83fb17ee096436e86db19d617641c48d15006a09dc47e86cf1aa923f666d8d5122621d6438d8bb91a790e262a98385071615645d3843917860d641c4863d11fa1aec28e8928871333cc1c783850c7a0e2416f8d9b05a223425e1cba70872152c2ac86cf0d9a18f427889271afa135c6cf4ba7974e34c43678d34974f335c89887590f2646e468e43fb8d262fdc12c823d176e17dc31b8ceb175a30541fd8bc30d9e2f121fdcbb1174e0d0c8d183fb04ed305636e86db07ea520a608c44500be484237dc6fb24852fde5fb8cf919d61a4c31b8d0697ef334c5fb8cfd1822341c12c8ba900ba3272608c25917522fdc67e843919a6305430e8c10982b334c1c48c11a4d234321c4c6dd0ce60b2c1c44bf78dba1b6c11e83f50d26341c2fb94828d2709649f845dd88a24ab2292c44f1add11966b78445176909de13b8bb51a7a10e468e427784ee2eb42218d1484ef10d42278bb084b31b742ae83910aa6152c11e827f04b209dc29284650bba0fd4315869319d617f4600848f17ed30260318cbe9803300468e84491ab12fde5fb844d0d0634922eec38b070a0d5c36d85530ab2147c36486251c6e11045fb44658a4a09dc12c827f050a177472f843107fe119469e841519fa336c62b8d510a0a45ec9158c36980311342298d188bbb09dc2ee86871919177613b848f0cfa327a292c52504b210c42ee91e707ea09dc14286dd0db608f436a86010bb2189c6bc844d17ed14962ee827719d6189c2928bf78cfa35d2292c38f0bba33ac31382590862011c301852523ce09dc142837d08a630043c391c7058a2fda600c67d1ac92fde87082608bbb09642ee8276901f1b0c28e45dd87fe10c4023860308251196220843d0d0637e21ffc3ff086e110468e43ff9a7a113468a4277850a325a12cc28504b20ffc13b8d4087ff09641428e2904fe492c673427784b20a1471490531a0e09fc673827718c21b6c1ff8c15059e018c6268265011e181c19d8c111b15)) (q (ReplayFast.packedGroup 6 0xe2c1be8631071e0e1433a8bbb159a01248578bb7183e50c2629c5ff0bf2349260fc8a3015930561b19460980b0d6c318825905112ede1ef84bb0ded2b366b884531ac126be682831b1aed247648e8c7c9273353418d8cfc9253195c577435b992e0d6c36d86dd11e7005ca9488f286b7325c656825906fa0e2c1ad86d106610d6e6568c9718321b441ad85590a9613c46418ca31926135c5a988e9086a322431d8c148e430d9ca24435b861e1b4448c80450a961564367835b03d205140c58c1909e10d6e368838506fa0f7c2a9854b0dee1694141838506fa0f7c12c835b123a31ca1adc5590aa614841c5838506b634146298cd31a221c841a4850502662d9c17d89ae923b0c6c651491984b224646598cc9063a30a248cd11106360c7c6174911a92e2b32479c63723c5238612c8ccd06323122390c38f070a0b746888c051a0a334c28282cf0e412356ad4929c919f19dc5cd48b580ba5692448c67d0d0635d46c8844d0f0e34a2439c25918e521c615385be90d3171432d4861826a4eba429c04500de07a4056484786d23812414c4c509e1175600b82c5058202dc85e4509802e0f4c14c830120d641a4100837b28ae00aca8d947889430e1c1bc832e87ef005c06a918c87eb033c0c24383802e17f46a94005802e0e0c00243f3802645f200bcd01002d0fa62848f50804b12b4a8940179d720fa449c8017004a0fcc439402587ee38b400b84a1004a0fce2b3863d07ea0fcc23884ad2b110fde34d80170ace4ad43f887f90ffa1dd42be8017094224e41fa83f30b3212b463588f31251005e25083e9002e211c43885310a6e247448c81831c5a15f4470869b0746159c37287f10ff241143ba83f70b31128600b882912210fde42983f507ee12b4250858d0b221752414c3bf0ace0e745f490e90f7a412433c86e68d1b15a45f490f3003d197e92887bc8bcf04141eb90f08ba30e5c2e845d5802e211c4488cd7123917461b483dc8b87163c5db402981020a4200fc39b18e9005e00b868d19b6214c2ea857d003e212c014865f0bcd00a600b80290ba2170c06c865b24d9179e4308869208630fa2eacbbf005320a42ea85e70051175645a81fb00521a3466d8d490afa159c2cc87bb0ffa325446a4029802e0eb442985d10b8600a42ea83cf0532196c44b8393294e233c18648b58d1a336c25a85670b9621a2432c57d1929172e1e48a02803f005c1d69389002e172c00f8cbe90970f3c84642d79e4e3e1416b8e4c8cbf214ca8a886887f3036415f401787d21a3466d801710ca197c2568f94804b24e442540179a560ebc32f80170972307a00bc3f9075e22d432f8029003e005c0128f191b46062c93d83df07a234ba1fcc65f1a1e15d484e813507e60fe469584f10fde35ea687c575075e00946b94cd787962f4a60fc85307ea00949f58d72916b22d432f868d19ae12fa3b9c3c90ee524860fc83cb285d2346a4e90b8916b214c45a83cf27120de49bd48b599ae24e445a82ed11a122ee08482e08cc70ebc9b6465f8d1a336c32f8663095e2482331c8bb0cc63d8232fc5d10b86197c687868d19b635241fa83f3183d3e562be89f49e33005c012813101c133ce1c78cf29dfb10f422b8dde9d9f15ac260815d28793ae63468cda924f14a42ca484b924e14dc4254e7183160862375c57d0dd539be1e2872e9cbf09841484bb7820a2eda71bd4f92719343e45d8f6099e709641604c33879643a2499c0a7027d08160a880c1040924be1d282b10411225e12c838f06fa0b0243cc3af2711214e33385d10b9619cc43c90a519e620143a087750d1a336c2be83f507e60fe444b83cb04420644a85893317a6214c9cf892f0aca343a43cc68d19b634ac6198d490ba2172c33990a50cce21e439783cb112d38b62ba94589c530ebc1ef4e05aaea411c6914929909614c4494486987d221a2430c3e910c137e62228de09bbb43cc1ee48798ad221e2681c6af1a05367e13682889b371a8c7444d8b97ae3a0a6c2c3ab26b1360605281ea9afb3cb46df84451e6535e621c8dc89adf163ca8e4d6b814e07d26b2d077040d35561ce92c09a9312d44144d41879243a269bc4b50b3134d67b88f3106363c22698cf751e9a13647464d2b9272248268dc7bd1a2b412461a4d0f8a52165a683c6f70da5340649c8cd7124131ae9b786b318d533e62be936e99e74e3444b45e7803e005c2f348bb8cae22ea678cbdb1d7532fea4d90b6927332fc679844119e20fcc49c8f4499e70fcc67883f51e7d33c665f8435089a0fd449c8f5299df0abc11b4ceb8a8a40d265fccbf12723daa673c6f71ee932fe65f83f319c710dc7a14cbf87ea3d42646c2ad1c5931de08494ee98d70fd41fc926a98cf3d0c7a884391b8d1cee2bf83c30e75318691b8f3a98670fd41f984b9183f02a42394bb787ae413a346c3e90d1a15cc43c468d8d1a43fa4a0c57321fd1a3625b892107ea0fcc4a08c1f0d1a2eda60fc3f5191210dc49c8c96976f307c61983f512722eda619c3f707f2167c2d08560983f25041fa8f5b086a3dd24a0cc1f07ea0fcc4a043e987e630cc1fa8f3f07d224e47a284411e8530ce1f48939186610d421b8f6a98670fa41fa89391ea611347a8493987ea24e46198f5b0da2000c7ab8f591ea23cb4344844f1b860a14782831b183530ce49c843518663dd262bd0552539) (q (ReplayFast.packedGroup 6 0xc461cf885f023608fc121823d22be52c443380ef052a38e418889209257333406093a7270e2394351892a999b03049c385c50bae4e9c35885d3047a3c44159865d1efd33261e683af20fd0d3e17f834e998b027c1298286997f01d403e921a997b195c4c34cb98032003c06f4cb38d8e53ba410c8210441325e68190c7251131a600c800f18d1324e98586b0991315ac3b84c83832e14c49dd4c7d820e3e3a63ac3d7020a08aa635d2a1094a0644333924498d3162c48c80ff0459318e298859698470ebc2b992ef184640d262ec59118a7413c9fb8690989f15ec5da4c4b899a06ec2904c498a622f82611c5b31782308a386c57d0aca1c3461a4c47884a542a1c1c29905ba41f41c182be98830a64069810f271530f61cd8d65003d30de399904928fd30be0a88733281113d627a8d6709e130a608494fe984b41142ce4c1f877e302e1cb856f29291f463e987d1218a414c8838001240130162c59183002e08ba600d3691c652ff61df8bae856b0ad415c83928fc34a7434487450fc21af25f6c0a1012e00aa5f2d19d22ed2f7e36381b70a452f6601a844b00ba4fca5e0c0b70096005a5ddd04f06ea085a316c5c7060217242de862c8d1f01645ec46278c8a189c1fa44e58d1e13943584bb7877e160498b8510824b3d9c72681251b992ed62b2859689f3502427c878a9763161c91141318262452a5d6c43f25c1005e00b90509753005c9f04ba7802e54c25d2c0172a6d2e7600b923c972f005ca904b51802e547a5a3c017295d2c8e00b8d8695db005ca8b4acd802e41c24d7c01722351a9e00b86a69273005c8de491d802e505248cc017237d238600b940c9197005c9b24891802e4d0a439c017234d1f0e00b92828f07005c9574705802e44d236fc01722c1042e00b810a8d8b005c6b64693802e47e2348c017181519d600b88ca8c5f005c5f2462d802e33b2303c0170d89176600b93d48aa7005c8554501802e42b2211c01726c1100e00b90a887ff005c89943f5802e1762015c01700550e2e024846108250d6e3c192c4867f0cfc6e184351b810cfe22784431e7d0aae2b3857d27f109de26082758ad650f2126c0490821015e1ff8c05047e015c5d385ff04b20e2c1be833104ee2d4411f8ba70bfe24744394057802e0aac1ff8277180a08fc1ad863104b21b742ae86db0aa6152c2ac824d1972183413a833f061e0fd431685d90f86176c48c916900a61f4488491f5173a108c6278ba500ae01948a38355028a07a45fe810b21650fd62ac855d04b2154c2a58cb904ea32cc36d86d50bfe415c3588c2909a60794929853c867f3014155824d0ab2157412c85530a9632e413a835b07fe09dc318837d07160cfc359851d16aa560c36a433f802e3014155824d0ab2157412c85530a9632e413a835b04ee08fc36e86db199a18b42ec85db083909d612c84fd0a02140c6668693189d093600b835b180a0ffc13b823f04b21b7436d837d0aa60e2c2ac85e3067e17fc82b85d9065e181c31686330a3a1f4c86283f516aa093413a803d168e1aec62443f5802e0d6c2f18c0504ee1b6c36e823f07fe0cfc2ff85d920ae18b415583f52ac233f418c8c3687eb2384688433f802e0d6c60283ff047e18c436e86db067e17ec2ec862d0da90cfe1ad85e3180a0aac13b8631067e34246a28d930c1a45a418d87d30fa2431488486d5049a47d40008c63084613f4349433f84b20e2c1be833106b6178c60282ab07fe09dc19f8939123218348b480530fa61f443ea90c522121c6c12591f518fa005c11f831b17d62fb46348bc100f605140f4802b07ea02b219fc25907160df419882770cae33cc57642ab87fe09dc1ad82590aba154c2a58559197a34142f182ab1a7a45a43e990c521fa30f482b8d77135e4a74124803917be485c1578d7085570d6c12c8cbd1a0a2e5c1ff8277180a08fc318837d07162e9c3f685fb0bfe35c41988d77135e1b7c36a86c70d66479c8518b4718ba1d6ca0d83c5067e2abc57682ab17fd0ffe13b835b07fe3474201867d1aea123c3438d588807096465e85e3112234f21ffc27706b632b41ff88731906100c67e860d0bc61a448b4920f17521f4c3e88c2f0c16442438244038bc64b942018acd0d22353433a862e959b178c5d88891a2d21f4c33ad0a11885100e2018c888c5f1f4c6af86cb1aa1100e3c492e50bc61b6c3068cb122d20c3c3e987d12142442420191f509a618bc62386b10bf22242317cc4b0c1705140f480450c150ffe1ad825907fe19f43438cc5091e3c1a232c12701ed0ffe602835b0dba0ffc232867d0c523432232c38f070a42bc59143ff86b618c412c829106b6301411f8ba70bb61fb43178277195a0ffc2328041159a093486287d321f618245d686ad0ce92eb66cb8687091e35a2566c35b04ee301411f8ba707fe11943f6862f195a0c3c65186758f1217e400b86dd0aa6156436586a70a4219d4448804522a522463418c408ceb15642a9852103d23092232cd2d0d06314a1ffd2e5190509de1ad827718020ffc247846508b211344488bac88cb0ffc600848f1a3a11444488bb484ef32b41ad8c05047e19d413b8ba70bf61a0c6b842778c6234f4232868304ed19d622c844108a619d45d88d390f0e1a0c6a24675847e2e9c2fd86750d0636442478acc8ceb08fc5d385fb00fe1fb4317845904b2) (ReplayFast.packedGroup 6 0xdd44828d73193524162e985c51209001e08d89210c1e072463985cd1942175c2e985c5174e015c44e8015003a02b40fe802707aa001c83f83b51937061464d84f69943562c307c5c5002a105c2b885730c1d31ce44e8015004e008c0c58c730fae40d41da80e097eb20a43658bb08393171400a81c9082e562c0e485c52b7907260e4811b002a008c06f8bcd01c1072644e8015004e16245fa81fb0ae61f5c81b92ef21fe0df408d801d004e001c0e39519121a213c0e488e499371b449034bf59242046c44e8015003a009c0c2860f0ae213dcac586d117e9183e013889d002a06142e285d70c1d2fd605692068c1f1ac4233860f17e9248608d89210b1215cc98481fb113a005401385d72606062c3eb84d1206a0df41da90ed0ac124864908c73804e227400a81850b8a175c358846717ea435c3074bf5922a1c8c474460f86da362a233c89d08ce215218ccf151e7a0c643074bcf8e664124a359466979b174c2e283b5120b196caab489d913a0bec4824aeda19a4722495c23f0486463a490c589260524168c5890c917f3a4c74a84d71d212276412886d814a54a2433d44b0322217e05281f2905f06441ae86b317fd205e689944a8c87190c14b47d1a2b2518a3e7d0490e660e8ca3590671f211d4611f8015003a08f48ec91c28e47307c43d41c983a6009c00e81c9047e0e5c1b483bf07ba1ddc82287fd0e4622749c68c3f28922ffc33380e9120a1acc841882f05de2362391c3bf072e0da41ee87770ffa074c11f8847290e1604969888926de220c35983d329c50d8611f824307aa070c36383608de70efc1758c348c1f0c6c08844ef847e119c277856d292e237c44283bd0b0a30f48d7828d0322065c46e84fb11d913be435886f10be30d41cb836928920bdc17887f110da218c85d886688cf20eca4b883486db056c0ae886a86af06dc27d431387425252188c51d0a3e1acc0c8935485d71fec3bf85d0851b0a341b2836310850a3641d836711bd023e00a8027048608f4198832f0d5e061a003c11b0ba6171400a801d048608f4011808f000e1a6c1468331174a0eac06e8e110cba38841578310851b0a3445382eb051a229c8528243110a4f64175c2eb11850a36003808f0236005411e802301c2384418d8e14800f08fc11e82870626023c1468007079a0f541e9811b29620dd42e685c5047e005400e85d7004602b41ab835d03de13ec3669057085e0db423380dd02ea1ac2233ce131c2a387470c8e0d1c3e385c22687ce86af0c4c08d8015003a02b40e9833b011e001c1ea83d306ea1734121823d03d206dc197842f06ae119c70a8e091c32384418c875088cf005401180e086af046ca58823f047a3c5c77f8e3b06ae39e21b6c23f002a007401180ad042a0374709836d1c0d0d5e18c8466800f0a34047811b047e0054120824300460cec1ac8357000e03745e78bcd0726385411e8e11002a1b3470e92071c3e13bc704832b03d21992277c31921fa079494b4007847e090c1ab8359011e046c2e28015048200742eb8023067607ec36692070de62bb41c986b10aea001c0708212800f134c11f8015003a08340f484ef1c26387470f80ad1c2e183c2188007195d1bce011854b06fa35ca146c08f02360054120801d048608f40118e2319423ce46518f1101ba0a345d286f3072608347448319114e0bd446f46f3847e3c941ea83d329620db47254467910a03bc461436d902e0b3c46442b3914e20e40ac8862851b07ec664411d823a373a047c28d011e08f4a009524851b023c08d828d11420acc1ea8881296203bc71e42b3851a08fc0478f17047a3c042e985c504860cec1ac835705661d1482991a91e5a479c32e87d0856700e488387b70bda3ccc3668f38851b08f40478f01047e3c5c2e985c504860cec16583d317ea0d641468753218a092c32e8f34851b46a41338f2d0c1e04a48f38f3308ce36fa047d401056608fc1218921047e023c11e828d01564c62146c2b3047e090c047899711021b1c45f85830d66046c11e828d1dfe3c84125874b0ed60db445094b127550db611f8243132e22040e9824106760f4c5fa836d03220ef41108741100a0b7c33386f2851b090c159833b047e023c4cb801d0b9a1b1c217828d1102090c9ec428d9102046c11e88a1296203bc7238e411c721c8c8d4408f8566046c11f8015003a08f419d8839062602b4459828d0106372c6dd8dbd04961d1482991a91b861fac9e7808f23ce03ce6d681df1b8d023e440823f1b7a090c1ac8dcd07a6023c45094b101e63692490c359076e0f541e9888125ce22823e8c8a10862174c2e6823f047a0cec31e86730cda3df47878f231eee17a430787d10c650c4e31e91c286230bec45742b386220c4c159487f85620ab478642b38566031c120824310fe0e4c43a884f07660ebc4728369121921fe0fd887489cf139c24d42b38ba6171411e8c730cba0acc64d43138182046c11f8015003a08f41ea83d329620a1c8e190f708de02b2188c0c7047e090c49583110626500c8af83cd10ce0bbc4374313818e08fc121899710be08f4189832f03d254a2189c23f06ea4f6a188c92b018e08fc121899710be21aca948311032207a40db887f0b060c4c1ac86b310be0f2c9234313862206441cf885f03f2046c1db83d3044252c4433873d01de0a5438183131c5d)))) (q (q (ReplayFast.packedGroup 6 0x736009800f03990dee0ff842306f50ee61dc84ce91930efc2be8e2a91730a645cc4897814e07ca444c73d208a41243dd8875a9921a142cc455187361ddc3bc90450e6616740ec82068933154424c42b584b20ad2423c397108d21ce1d5940a90bb112442e486986ca521a2d1c5710b4520c62c78c4a90530f3486e480d8ae220a2300c43d0c01093e2f7824e8fa3161410f428d87020a323c1c3d311951dee2c688728ea3434467246c5872e1dea2dac5f129790eee2f892f486c30f0c964431584861e0a146c38f0d89023e2628c46804737742cb401586ea2f1a003c8b9051a005445c8241047a21a4aab82c320760e541da890d11ca030443a8007011e0eec01181f7018208fc11e878b0e621ce43fd905d062a0c6c3b682cd1dfd023e00385b511b5005600a890d011e22e2146c3ad1209023e4068869112d005645c88310ea2090411e83f910ea08f41cd801511920e6c11e824110221f444628888802b08f412083f907b6005401391c32a52023c146818512560d84366885b983213da047c3b1011d20c641888b88047005400e8027004655ec2b48934906321b45e6800710ea216c17d85b5106121a62e988689193348c8ac877887f30ed41fc48b981ba22e2462c3d329f5230e61f82d3271923062208f7a91730acc45748b3891e3d6a455c03917a2441a453c4bd2271226621784a4910b545472482d11c7520361e7880c8933155c24c851c90ab10945f2483b9c3a385c2268e1e903312d450147cf8cda49122dac8e510ea0efc2be800707b608f42da87790dee1f3a2dad4930de215a41cd83dd28d61ef433f859887731ccc3de8c4886db14bc5f0436190ea229c1dc88e910320db441d90330b6a1ccc47687790f7a355430788dd0afe0d84442481985f621b440c43b9804e00540c69497115615a41b6885520660c4c39983bd07721ef444c890118920d8449d48aba92e08fc12188ab28d60d8c39e87bd12020d5c4cb893b11322f84297859d2216248a455d497073608fc12188ab1a46518444c8997120122ae1cd823d179e1de2453c00710ea23c4a4b893e90271a6c409485b8762216a450c23f0482119c9b585cc800f001c43a489d820e220625d905e800f0f6c003885b07620aca42dc243047a213e1988c45065d175e1b1839d1a7e1b9218fc0070ded0ace06e82b310da1732159c7510bae0054013823d0046213c0c2831f1e2a3a3415982ad01ca389a18fc5d7109e470c42d831e90f71b448e1486b8e66133a18fc0dd051a009c00a8185003a08f436884671022071c73d916d1e023ce418f883a90b703748e186cf1256119a427c5d7011e0dd406e823f04824dac233478590fe220c71045d781ba005400e823d00461e148e18ba50da21b34a00846712563cf478a8f83055e175a3c2c0dd000e08f4427885b118223c41b48f01055e174c8e187851e69213e435887b1102213a441c2b1110522061b485d30b8a197444091c291070abc7084881847a18f479a8f01055e22cc29d8d3490f70bdc453432385fe0c8a435c0dd23861b443668f3d08ce24ac146483f8ace4ad241cd06507b920b61cd941f282520766ff8ef703aa3ac22d1c5870b45204e0a8958e902308fc12083d710211fbe2be86f08c1f14dc5da436d86da183c42a436d86da20b447445cd8b9a0bec17b88128b9b207417c88ae851b0a342e645d7915e20e41b388aa8b9b237447b8369107d119e23388a105ee2322233c2ed05e222ba06ec243047a03741ba846706621fbc8e144678b9a175c23391c30b0a18f443582ed114e23041d18c950ace4c52435c0dd079e228446d88cd10c70e9c32b84af142520d62b39580904b15fc8aa45cd906a03741e783cd07a22214444857d110622042e985cd0b8a197433988250cda195c6c645d781ba0f3c1e885d711020bb444145d79172037441a83cf0bae0bb446145d7874e15fc0fc869b01ba0f3c1e686a30bae235c48082ff0ee5175e06e83cf079a175c17688c48baf15fc0fc80dd079e0f341e883b70ba617342e2801d004e175c4128bf70fe21ff43778bf30d662364262858d22ee1b542908ba7038e23cc0f484f6906b119c06e83cf11820bb446d482585fe0e8c3b940dd81ba0df41ef40dd81ba0f7c1ca83ab075e209445391c307ca218c11f8243047a1bd436788c106b222ac1e2857d0ade2f3c40087bd0de219dc2cc48258cae0372408c10505b9037607a907f2a520ebc1d585d3047e0054120823d0046470c1f288110da21e1406e812f1e6a3c347908f7f05ba391c18d82cf118520462e98785047a388479a83e51e1a21fc36888a706363dfa406c24104860eb4aab954907251c8e1b182ff2281183e41d8163106913be2c4930a88cf462c003c89d000e119c40e93351086237c2e28015004e175c358818b0c1e2452233c467000e2092233c007113a171400a80270bae061440686b108ce2044391886b11d2056c277930505e2230a391c72302ba20b60ac887a8e473a24351872290232064408882d02b2366a406c007113a4cd440c880d183e2042412c57306722092307c15d1b350cfe19f8c66839315ccac540078392162c0fe89210236183c2d28ca1000e015c30785d30b9a17142eb8ba718e633045fa4007913a046c00a801d194202b40e4858b1242183c2e985cd0b8a009c2eb8023174e31cc00381cd045e) (ReplayFast.packedGroup 6 0x5c7a582831b9a1e1c00b8f4b0506373401a8f3b05023c4c0148717218a4a747c486d11f1900a60148e8b002e3d2c1418dcd006a3cec1408f13047e1a3c02d8e4d1d862f042008e248053005c7a582831b9a00d479d82811e260784404874d0e364ba4726802f1eb212447b38029089627ca017c439064d00a67b3812d1b99005e00b8dcd00523de401782831e4d00be0148f79002e0b646e64029802e373401e8268802f00a47bc80331e26005c2468f58802f00c40148f7900663c4c79d8ca500a6021c76182811e4e05147b981e7047a329c221808d1c9a01d45e080171c4a02f401792d122261c5427e905323520cec0e8822922ca4ac2046c0331e2600a47bc82811e4e3dcc2218f3b03ce2ef409192db0eb1021e0148f791ee600cc7898f3b010e3d6406582811e4d021e0148f79010e00ce01880291ef23dcc029849d1eb2157c7c48f3b0bda00cc5f5831b257d02165dc8f72805300a43188081051d00a60428631005102160428f590c1a08fc13484311e760234712802f0252445a046cf590c1a09a4218808d1d863dcc29284d3256102360188bc11c9a048c7b98f590c1a09a4218803103ce023438d855f0faa490c7c44085810a09a6318803120ae1b52125c67b1f09017e8978f26806300c4726805f00d73de43438f670cfa092a018c05f1ef201ac0188dcd007b11ac30d403180d610c40188f1300be3de4745803d0d1e09a438b8f81218a17ec3db82a721220c2a134c05f0d063de2035c0311e26017c7bc806b1b9a01643418f81242e389496b86870cfa11147b38f85091e3d62035c0490d0609a2018c05f1ef23a2c301806b006e00c47128dcd04fe3c9c8f987590f26117c7ac86011ece11ac8e3406b80d6373413f806b1b9a017c7bc8f2723e61d643c9845f1eb218047b3846b218d117e301838a80d7017c7bc8e8b0c16431c0358f59010b117430d406ba18e10c49748715221201648fe405f9d160214726805f00d63d62043c48d1e2501ae2aa8dcd00621274246804f1e2638941568f3b055e31443a392e880bf3a2c0438f67254a11a4712806b1e4e431c02f8f1280d711a403590c71e25021e043842185063c9c16cc06b050a3c4a043ce8b010a39340328127010e0214256813f1b9a3a2c22f8f72810f10c42368dcd1ee600c48d881e31e4e021c38b8715218a442421085ad05023cec9438f12810b3dcc0428f13091a0b647ac448d80aa127216cc0851e260a146e682811e4e3a2c0f1803100ba110c8d240859d1601ac79382d91ece4a942488e251eb2017e156803d05063734094805f1e760abc04242d99ee63a2c0358f27091a0b6438c845f810204b422a81e303ea254216cce8b091a00f4218846d08be37347ac812d03c62eb486087171f0a431416c859b1e7625241768c50891b00f42fa811b1ee6189c218846d08be37347ac81e300be43042468f8523d63e02313cf730c4e1c661418dcc8c4f046c256803d010211540f18141011a485c38b8f81218a2f0a305c1e31ee50abe0f38f7284d347bc7c0406b80d63d641348dcd055e3d2c2aa860b1ef1186e3438f66861719f47c242af855e0c2c7b342af855e39340358f590cfe127c7c2430b855e393403584911eb10abe0358f5900c60abc0938f67091e3e148ca8753218a0be411b42af84d2373430d8e250086018c167806b1eb201cc3c48f670d0e3de443882af046e1d143928465015e1a147c08f8d000e17c43688627061600aa157c2a7055e1c62438cf670cfe3e123c4c2691b9a186c712804300c601ac7ac848f026a3e1430a91950ea6431411b82a701c202bc6cc461b8bde0ab408f80b1115509a61348f4b0bde00cc0358f590c3639342488f67025a2f6238cd1df1f01186e091861a8c1701ac7ac84638cfa1a1c3058f8484d301740358f5904d23de4231919523e63e1424f8e4c88c700cc3a99053218a23749598bc30862389490b8f8084d300cc02e806b1eb2117c23187191c9a0b3c34787170e2a43148298bc304d23e042d692172516389238cc06b1eb2124424f8f6711ae3e12231cf7308aa118c7b3461b859e01ac7ac861b178608dc7c082a70e321e247bc471980ba114438c905311b91e268ef8f85116a1e1e2278f728c3701743a2874d20a61c6c8ca868f1f0a112c305c48f1ecd118e0358f59092239349528e2508c617a62478f8488c71854946406b80d6118c6e684431ee5118e03584631e9610d47b9446398321e22125c4971f0901ae3c4861b00d609144388dcd0bd23d9c305846f08c63d2c3c392a51f020b0c7128883049626143a2905305e609a2231c8711b9a106446d84631e7521c601988df1ece21c471281292361237e019812d236121c60198789254a3d2c2f7924b0e8a2f0c88388711f011e267bc87891ef211047b948dd8066178c38a874501120be488347898bc6455a2f4c5e90d0e3de22f4d2191c9a1e247128043249604bc3a292a71e9611b490b8f810bd22f0c1578f3b007a0924745831b20ae3e223c4c6871ef23e34368924b1f121d14951460b8c3604d40998e251c9a0ab401c8c4d1be61d4c7a590c518321edc7bc446388c63a2c3c48f7288c7186c035860b0ea61e3490084632259236e7ac8c611d85236624882e091af04b445ac8b5224633a23e9ce8b0c161f4a271c56d02c6138a466c6d300061b62465c44f23d1)) (q (ReplayFast.packedGroup 6 0x1dc43cd88010ff251bc377474d81ba162c985892c8a1b160428647178e2e037606e890e8e2f1bd425e83eb1eea3d349bf840f21de24b42ff8e8d09b63e2a349c92d17de2142347c89518262142286c3f107da14322d8d0490e665024409905c8aa7161c8c840dd8e2e16c49c284bd09760ce42a4868f0aa6540c06e45b18e2e214425d9385097a247c43b85b1112a162c3308693125916c69c288770b0a07e41f883ef0ade1e742d8873128251c5638a87478a0a2ffa3a2c26f245d1d0e02b85608e2f0bec41345b98ade1c5a2dbc413101916c61ce83ef07e207e43cd87f90dca0efc3b8873d0efa16e42d88bd30ba216dc3ed86a48e6b1dfc00f471d8c164ae238dc19118f91be60b384028dbf0fc41f7858126262fca349c5390e391a3e44a868f077a07e434944bd8dbe225425e871b0df231f4a7e8191113a199c1f883ed176e1aec47f44bd8e3624c425e8107084a1fa2392c573076a40dc2aa90348e3b0fac1f8856d02b61cd4a09471b904e0bec37c47198a8e542a38bc3bf073a30f440988388a1b182c3d4850c8a230fc41f686bb0a211c560fc83f107de150c3a182208e0b1974074822318be1d043598805267e12dc380c42523a24f9236fc6df0df312dc8ad890e8b6f0ef42dc85b710021cf43bc8bff0442473469146df877a07e4ac585630d251aa605381388d4f07e41f883ef0b0a31ac64480e90e7a30fa349c5850cf51a4605381f08d1f15bc43b467b87e20fbc3cd93a3100a19e4378465d884a31aa319c5712b1518c62c793408c5f0c04a1c82af253118b61e9826d05be0e1c9ec4627a08a1ff4461460d80be15d40fd84250c19186e02f858d0aea07ec262851d22ee18362168057229a120424180068c170fbc1f887708c130f4c9ce46078752284a13ac537186a09d43fc85410eea183a300cf2b1e6610dc79643419e620d1475d41a580f21faa033d5692805016e0b383f680130d040ef8067059e016c3a987550eae4314393872d0ed608dc0d2926300120bd407b45e98096527c0c3440d8b16103411743bb8c6e094481d83bb0fb20a74354823e8bbb00ac0c2818b01a653c22ecc3b5042d17561bf90808ba719e450945cd9cf617162e285cd13a6058c50d45cd82b2057453e45c594be27fc0ad8b5284cb1914a29405b859e018c1324007800e016a2d6c00718b90dee003837a8aab001c5e04553800e31a2292c00717d914260038c048a03001c316449d800e314a246c007184511b6003850888d7001c2ea43f7800e0fda234c0071751119e0038b9688cb001c5a84463800e2d1a22fc0071599108e00389ae8843001c353440d800e24e2201c00712391006003891887eb001c4704389800e1e0a1adc00711210c9e003877a863f001c3e1430b800e1c1216cc0070dbd042e003810a85af001c34942b3800e1a42157c0070c0d09be00385d884d7001c2a94269800e1402125c0070845090e00384028483001c317423f800e0fd2015c007005508f603391aa81bb162c44e8107244e128a013c21104260dd400ec545045d001e11f801d000e0374120823d07f220442334007847e037400382a70b99007611f80dd048608f400e831f076621ec198401d8b8a174c11f8bcd0cba037400e802705662234457865708ce1734450886d07a6210c0e388f7032a3bea06ecbcd01b908fe125823f01b9092e1258007054e0aca125c86f0ba6171411e823f115e197432b887f185508fe15380068453483410841298afa032a092c3c9103104761e485671031032e25a89f4817b159c9948c34811b0bfc381408b832250ca044d0450ffa20bca25408783be076c6e3405b8d4e016a042ce4f023a389a035d165081a242202fc4c50b1a10ac407405d84de536a02dc5750a02413202cc25b173900f61478047051100d62ef826a8067123401a80331ec900d61428dc505023c7402e8f2f1eba232c2468f4080673d047ae82850502371478e8f2f089e00d45dc871520a644c43668016805f050c03086f8805301840588700802f00bc00b8f4b00523de42268f72806333ac117402f805e37340148f79002e3d2c01880332a9a3d62018c0311ece005c7a5802f1b9a00d40148f790e2e4284881403380623d9c00b8f4b005e373401a80291ef23044726849f049500c679d80171e9600bc6e680291ef200c43ea83891eb21c6c2488e4d00b20abc2ee4031802e3d2c0148f790bc245a43198f5900523de430485e8805f00a47bc802f1eb218340188f27002e3d2c13f8f131e7600cc6d590c90fa500ce761806900523de400b8c9d1e9500c60178f59006248647264031805201aa017c02908c63de2014c02908423732014cf3b00523c9c00b8f4b006a00c401787590e360212017c0291e4e005c7a5803500b639340178cbb1d8500be0148f2700ba005c7a5803500b602040178f59007a123c09280890e2a1c947b38e4d00663c4c03e8f7300be3a2c1ad85ad0f91017e11e80291e4e01440a2802b015e0b3c232405b805e3d640148f27093e33a47c2402f80663c4c11e80291e4e017400b8f4b006a1ee461c91a91d860b2c19d805b0f2a1c74017808b01123a2c0e9811b00a2051402f86df2855017e0918e4c80b700a402f4033806200cc38b90a1002e310c7a5403d9e4e3e1416b9294806700a479380171e9600c401a80848063005c3c38f4a8053) (q (ReplayFast.packedGroup 6 0x12c1ea840d016e460a00ed3f520c64e1c0ba854701a6100400e837f029e100a3cbc3b104a20c04427453f8a7e1fe238bc6070d1f19e43e3467b80c216ce07885438e6603741d4856f281208240a18037251d0d1e1e581f9208a1ff41a3876c89bf0eac22dc30117f60fb21f8c30127b10fbe2b787310fe224bc5cd43ed8e7a20045ff943528950dbe37a83e086a70fdc1a9431d87364b0206ec31d06de074c22d80dd0ad20fc41f793d30a861ce440083ed040e05442d9868f112a24c4a6684de8b6703741f783f108b615a41f6836f0a861ce4103815127a61cf440b43ed875203721b7c85108b603742b483f107de07dc2be92610a6e150c39c8c5b063a0fb41e583c506de226c33d88eb1206070c3cb436f81ba116c2b485430e720dbc1038151063a16cc3d388e68b670f1447f43ed87e20fbc22d80dd27a620042be86f10ad207dc3de85990f361fe4467431d88b615f406e856907e20fbc9e987bd0b3212b40fb926110020c741f685b3108a1c5c624853b1236241c26293dd11f21b7e1e28700863b0c741f6c5b308b615f406e856907e20fbc9e987bd0b3212b40fb92610e7a2004447938d07da30fca258bff0cce246c07481910d661e0a2d9c5b308b50c7636f94fd0dbe0f540d7845b0afa03742b483f107de4f4c3de8599063a12d440f431d88b615f406e856907e20fbc9e987bd0b3207dc3cd87f90a861ce43bc880107360efc67c83dd20665564359812b2532206c18e883e8dbf1ea422d857d01ba15a41f883ef27a61ef42cc88010dbe0efc33f86f08dbf116c2be80dd0ad20fc41f793d30f7a166425681f7100223e440f83c50dbe12c448d8701120d1ea622d857d01ba15a41f883ef27a61ef42cc84ad0a861ce4400859118fa041c5e383b70de2199c25384830802026c5e580c101ae5564abf88b08f4f1abc6c2454381ba116c2b481f707e20fbc2be85428d7f1b0c35f823e8f471314a6747978d8e12a23cac69b26b11e260b383f48efb1634215880f0a464e842a746318b0250fa1f5c3b501b20862159c20d03021df42aa82b300f218c206ec0dd07d624da3c3c58f04de08ca175c2eb29910fae1f588768cf71e1c29b867a8f0f215c298893c8f074efc6634717922e14dc4224715885a542a349c61b0c1a4ed4a85467b8a522162270c5ff21ae54e435843eb8ace13842be83eb126214c4294867b07da1a4c38a82fb121d1c564968895104e005600a82148cf714c442843ed87e20fbc0fc931307d916ce1ed857d0ace16cc06e86f719510fb61e5871487d70fac2be856707e20fbc1f6821522c60dd41ca869b278e1b943f8879d03f222521f6c3eb09c224b429a867b182606c49e393cf076e1c5c1f684250ace238c48388fb0ef71a8c2eb43ed8afa0fc41f683ef0a461acc3778801190a3222353c0b703da49cc021802a8cf714d433d90630a8a151c44a857d0ace0fc41f781f907961dc4400873d181919ee2be85670cf60fc41f788e3112630d40fc93568cf715f42b3867b0f761fc42cc8c35095a221c21286a68cf70fc41f683ef0ef516ce1df867a89cb05d493e938707ee06d404881ec87d715f42b384e107e20fbc428853b0a6e139449283eb113607e41e5879d0f7616ca1f5c537279e240c1e2853b124a15f42b383eb07e20fb41f785b30f761e743c18c8518fe079c2308b9e8b6715f42b383f107de166425685b30ee22004380c6ef0de21acc33387008b670fb42d9478387e20fbc63c879c8ef71e742d9c425190913962be856707e20fbc27281f907961dc4400877a89cb13941e28895279e084c47d44e589ca16cc61384c50afa221c449858d084a186c363888b06ca0c4617f831089cb15f427287770ffa1dee3a686ee89cb309c3bd821311c6174448342138b1e309c262857503f61e0c826903509e6084c355837506fa1024272822f017209ba3c1c58f098a05bc0c0877d196e09bc01584290c611df62c784c50aea07ec116904f177609bc1c291f08ef7221c2e8888e89c3138422d4759876a4cea3aac3f7271513862b3857d07e20fbc270474d8d66186a38ed3f505b11c5e0d8860b82ea07ba2d9c58f097905b626681bb02da48d22bcc1a903660fda2b6c0ff01f200aa288c3d1063d14361eb810b0455142e33c90e889df03fc9e244e1991e498226fcbf311fd09a613491d2897b0ebc1e8849c88b724dc06ec0dd09de0fac1f887170b02142c0fb856d0e3a1e8c22d84bd0a5614342bc84e109be064435d815102c61a6c2d9888b1b0a221a25ec5810c161ea406e84ef097a224c2d981910a1a144429688fb264a212222dc7170b0213bc285856d03ee182c39e871d0e621d6406e84bd08b6342ca3288fb2702238a22dc50b07961c5c2c084ef0ada07dc305873d17a61c743d1879704061d541f583f107da14ac22d850d0af21384040819103421acc0a881eb0e99142e3bd87170b021d6406e84ef097a247c43b852b0ae61234285477b8eb2158c99647598dea03723aac0dd0dea1d52285c0dd09de0fac1f883ed24760ebc0a883e109c21e8c3d3871d0a1607e435d888a8eab12b42d4474d81ba13bc41b884102c612a441e47178e2e24c238ec3f107de16043ce457987e20fb438e44ef81ba1bd49a9857909de21f22bcc71701ba1d342bc8581261624f23a6c74d01ba13bc44d83cb0dea07dc1f883ef0ade) (ReplayFast.packedGroup 6 0x20940bfc17f0306301c2ba84e1076a084c89e90350bba10a430d857d03061314363858d0d2625cc4b8896f077e0d8c1884213842605fe27085670466552c0bf953b12061acc486d2a90b26512c39e9049107e242634d8d06920715f45ff871d90022014824877510e905fe0bf890309c208ccaa583bf0afa164c35986ef1002412441f869b0dee33720bfc4e10466552c2b3871d02fe241e1df857d0d661bbc482c801209253248b3883e8467164c673417f846609bc1da817f29b20862119c8310b1e0ed41198523277e23fc1c084290f36086405f84229207233c8bb49018f36176247dc8fb18c91ec61da817524fa1ec247fc54724fd23ee9a7916291f31314a8548f7870e3382479d1fb08551d4664c8750864b096419248f1a76221746fc8fca858f19cc47e82c690e30efc1e48b2082ff05fc438426f81a609ba438c1c1037621c224dc2d9099a126ca8546398a8e13347384635a1b6011423b442b8c6a18e411f427588561b0c291415d82ba09d2137c0db04dd23b62588b7691d7152405f42c7853a0b1a34cc4cb0d3123a61da92ca8a9f153ca8548e7836e4a02172c251012a0b92470c42519a123761cb8c148c1b1314306950a913706d444d47b184321e6e069879a8d6f1adc3d848db986a12d48534693898a1a4a270c2fb09c1233e1da8547099a176481a80db031522d62b388dd09fa159c46d44e189c222d42b388cf0e8220143a68bfe919f30fc07488cf095a12c432e8b76919f15fc2cc87a30f7522d646784e12aaa22d43dd90450ffa512c5ff86b311c12396aaa88b511c717843de48e18322233c2c9852319ce109450748df80e65292467c2fb119d23760938c3f0e7a1d048248805299219dc9c648db8afe1f1c2cc95110f761ef43e280ed20921dfc46bc7fd17fe41142ce883f299254d434485e517e2002a467c4e10b26339c44783b5042a2dfc5a6858d0a6a30d45bb87f1084a303c2ab93b88bc341242efcb7f186a2d32270c2fb1586164c27e858f110e12d437b8f69097e10c421294c51eb618f47bd841d0bc2177c7a684e11f15232e2c985670dee172c85289f7165e14dc7ba486d85320afa0b6c58f02da1c741fa886d07024fdc1ff48b58afa165c5bf8537142122c625783e6915f06d49a448a1885a148a44dc1ab005522560d5816703dd223e9fa888e91270ffc1c94891805614949cc488f82ea49f49c3888d81a600ac0da81ee91170afc16185f125f9221e1da85750bb20ace159903486470d94191488382da4fd41fa82d9038221c613783ff0fb121b63ec826e8e3b05b438e484190de4f240d88523106245c403c8547005602dc2ec482590de1e260d8878925351c2e1da92148b771c2c2dd47138afe1c4c412482f868a1cea413c01b001e062a3cdc0db005514360a684d086e70f4c9be411f823e462c286411f823e270c1b982f91625047e28689c306e620bc42083cf1c52209c2be811f0f3521064e18373214a20be17982f915cd0dce28689c306e60bcc9128b4486e714344e1884106e614344e19489105e220c08fc57f0ace0f2caa8878b0256047caad4373972a0dcc28687070a2248941b989c317de21c425a88830afe16643dd904510d9220e1798aa68e6b0e74a358d228a1b270c17d8b8082171ef43e2946b0e6900c61eb8299076a21bc018850d02161004a07904e8063069c0b3803090ff0e84104487d82ee07ba43dc55f03e121de2b9886f076a090481a80190df121c62b58b9090df0ed4a75486d95a2209459e4859956a1a8c56a485787a20c7c0b98851813e07d2427c8651093421c61a484581a6151c2018401029d1d7e3af87b09083159c1e783ad291638a42be8841108742243de8d3690831ee451b483d8e664102317c3b103fa0c040d783d5279647ec233862e906f0f44383831e905f29643ee8a368fbf195c586470782e6036c6d1437393860bec1b946a58d4a1f7c38348138db6438a06ed4a916dd00be06e802e8053037401444f981ba13e23edc0dd19b1003606e800c8e130374384400b81ba002a3cfc0dd0f3d1ec606e87b08f4303748da45bb81ba16ea383c0dd0f41103606e870687070ed42064373943e204c5c089c3150a0e0c41b882f15a203741d481f728ea0f2c3ed87310e721c4482287fd0ff64b0c5ff938d20ba2e6c30886410bca1a2435e87e3236a08e411d8372906f270c5428383167a4ccc568882f8b161bd4439930303123a340ac815b16b9209e17c8a489037056c8d748139026206c5c0481f83ba3b1240dc3832722270c56883af0dea0f840e58ec5032a4ccc5944819a56e43bc8c0481787661032409c383091a2e02408c56f18b516b61da85ac90130d9ca1f47d98906501a1c1cb950fb242941c147db99fe2c323ecc9c3096a2cf43e9c5670b951f261e494be87070e0c5ca47c386ce351a3d4c57f01950e0e4e182fb13860e0c3d487c30afa159c50a84b50196166458287bb05324114a4e92c307a62d9a3e1c2fb158d1ea64e18ad105f61f745984383972a2b442bf89c307061ea42b384b501962f244f747a987062b4491287a88f7312d45e447a98ace15fc4e180cb0f511ede84487bc8707270c1c187b70f7641146a78b3c8707047455342b5a0fa0afc1c1830905691ede2b3857d1a6d1ea62be84b50b321eec82292c328ee2bea3cdc0cb152d10362b992ef206a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb489e8575213a1e6c306861b00f601bc367828e842f00ac3cd80be82bb0a6c3ec4059804a0eb49b6811d004a2cec1d680590e0e22540ae889101a60a6c3ec82171b46151c623917703d21b3c3c0828e82bb08cc29a8b3480b3047425a80591676159c0ae88cf0afe16643dd90450b1a00941d6859307be0e041db88e902fe088407481910a3e10b421284bf015a54b203fc58d00fe0b0485185b504b7099432d415d953605744ec424789961a5c8fd823e821f1afca6e91fa81b7428c367862329da148a03fc289050e1b3c31e8637097e4da403f80ad085a472a03fc0db22fe0b1c3c14059804a0f442c7822f04de368c1d693f7182606ec2ee84bd209e4f3c0fd8593008a0eb470d84bf092201fa01fc459089a3782012c059136a493401284c500b2159c25a803f158618142bf8599188e1eec0c88069a08a512a01fc58f096a493401f8025098a13f49e786051ed210c4212851d1eb6107c3c88793217e1f547ba843109a61abc29e83fb08de568c0f38dce804b009402c89b4804b01a49268025214a0164302857d2a7a12d42cc87bb208a2b0ca25819119861acc87340f7875203da034c059136a01640348ac326662cb2034c059249a12d44658069249a06c447080ab10f63372034c61700d22dda07bc8010e562012034c53516fd0196307909f17f1016602c924d007e32b4655906b05320b2c01282fb0ace0ec427e85930c0a10c4212858d1eb6107c3c6878f218a1c9c03280f700d213149a0917723da1acc2a487cb095a4f9490d8cbf021e0b6c5914069853203dc2c68cad07620c3c2bb824704ba196c323806904c9091e1538f15057e093c1528f4c81ef0c3c153802d04b6091c78a406587620b04162912704b6037c72780af00ca03da034c0a10615016602c924d0c0a238466e855f0b35016601f924d00b2131435784fd0c0a10c421283551eb6107c3c987d50f9901662b3803f120e0bec9268f752a120164486953a80b300fc02c86b30ace01a23e6c63d07f73e2c7ba87cd1ef501a64828cf880b3009417d803f00d249347ba9177098a15f41df858f03fa41842b383b1084a330c8e881c1120a1c0437884ad0cce176c1fd8599095614dc21587bd044e04344a191fb00b24562443c4251b05209626293dc902b18eca5947cb8afa55aa3d8c7bd0f8a1dfc39a4639809247ba1aac4251eb610c419d9177188e0d548d18f28807f00fc26284d3004a13f49268605086210948bb8c470d8e18e47ba8f5b083e1e4485f853d03a645fc39686651d19107e20f912f221a019479486131c9e499c7c3472d8f2242fc29e81e51e7918e626291770d8e311c212843100be134c27e8d6f037607047ba90a51eb642dc794912f0f2242fc29e8f3d03ca079c746945f1b9d18162c986048c2f164c2144605ab2a50722edc5cb132916be2e58990883b10742d784371af116be7a984511b85107679f8f45088a3702205c4452045068e0238604814307fc6b140858092467a01fc069007e00940428c47099a07cc0f780a103190216034858d249a00fc0128593195632b40428517223e06ac212858d298a120424186bf0856149444d840b08ed021601f80690156238431e81f50abe1b52034c593097e56549268f68807f00942c981890c7200942c980690f6210940c4858d09fa1b1ca6287cb002e0cec218924d1eea3d6c30b910d0f1a1e4485087b3007e333a034c0250b261ec421286f71eb606247468f75086213f40428ec502860764034841f0f221cb40d188b511c9021601285930aee1ec421286f71eb632ac656858d298a10c427e80850b5e071c266851d0ac2120435f842b0bb610747bd4085997201d403780848b5f0bec25a88ca807f16bc344803f1f1653847a647b1804a06242c987b10c7318e43e5c6f71d191ec62c986f71eea0bec507471d9afa012430046398f96259c4aa8159134518d644d8c4689c317d486b4219876a00ac3cd8173043110a625f9595202108ce2c984bf2b2a3d72109c3b5206905fe2bf950e80ff531431a830d11e501e60e281bd00550096109802509c2159c0bf807900fe301c47d8575098a08cc34989750a762512119cbe917fa1ef43599049256a1a6c27892330da901fe2b384fd046610a436381b717be0d5c47f807f18e22402214c71d085218e23bdc3bf0f7647043e24639873a0efc2be8be900461dec4814233877e54245f48bfd21d21eec3de861120920e743d882ab256a08cc313833b0c82179434486bd28ee1f8c40a87a080f3221c2c7817f0426009427083b5073a20943638bdd20b24f740e191d7106254242a3807905561e6c32786390586014410c482589c2159c109817f004a20943d8c39d077e15f4a848be90046240c3e2877f0f61240e4d6870d13351ec66aa836312951dee5f887ba842713842b38025030605fc1098429938214d44dd431192ea14d44bc42138b262fa45fe87bd0d66412448492b482ff13844da4025876a05fc10a817f09c2084c01283110ace26d4214890d0e3b25e44b8877b12dd10a6359857d0e3a33e2119c979186a25ba012c17f004a08cc0ba91a10ace1acc35f8cf9053a2004824927d02ea0ed441f94c90d36193c8a282c501a6226c29281f0804b05fc2b38024862310945ef402589c225cc01286b304674964a6c87b0804b15f462f8bff01d22014012865c8427) (ReplayFast.packedGroup 6 0x140243dc3a9186d20f62c6951890730e6c41c4821877a2082236c3b108d9203e5c5866d0a6e561a3edc4af16691f660198107000a1f2a3e9c4af14311f2e17d8d4a8f0700144c346ad90021cf45ff938d289630fc3598667032203a43c140338d3e00cc352c4af16ed00ce50880330b261bdc7ba853715864edc5bf403380661a7a24cc3cb0931149e0ac91ae893310942c690450ffa088c11080e90322497c8ce86672602149a12dcd8f21d203a412d40338b1e12d425689b5095e2ddc08384250066497c251862509311a7e35684fd0fa61a942b387d9101e2a8c2bf83bd0b321f143bf85d11632159c3e587c70c2215fc2cc87bb208a43d43de904909fa060c4698b3b29924ad4320869f0d121f6c9eb480f93b20efc2be87c72a2216643dd87bd0f8a4114824877f0442018446b47d98ace27e4551857f077a16643dd87bd0f8a4114399877f04421f3452a410f8d8e043a3e6c39b2066075c6914729815211e2376ca1121ea2d8a006c72900191bae25c925e8d5b1a9435686eb05f6264a375c2f10d491ab6352810717ba1f4c2b389f9164a15f44df8d548d4b1f4c59645fd8d121a922edc61727ce18122d7c24b20e9157625c93e48a9f0bec2a7455b8cda264a2a7c2f305f22b7a29ec2f916011216827838111d62eea23bd0610d5a08fa16dc4852ad90a9660b8476804b0a2414780470159001e02f8006800b0094912800480ff428c03f950a82db41240b6425b8cce497a123c04921ad05b69a2883c823319b46a040a381ee219203fd0a32a6501de36e9436800b0a9401283ad26da0012019c42524ba05b2002c7d9004a0eb403f800500ee1bb429e90b6800b1f6403f8025000a0eb4019806d2242453c3e69075023210c405584252856023caa282db2562028c25684970a461b2c2ed8bd70dd5028e212858d01450466012807f0fb201b41d687cd050a16342c984bf014656542c984bf093e1d3a019c287051e520401940a3875a1bb41fd916a806709543ec807f023200142c984bf2b2a104c2b385af00660cfa03fc5930ab601fc851926504fe0a0c97880712862091c05187490b1a12949f59455241615745764247a4ca428c2c9944280ff156c2fe80ab08621f6401283ad084a0f7c1c083b7090212b403f80050afa10942c68025075a159c12d85990f7641143fe854f03224fa41238221227a54ea240c425090117f60028593097e56547218c7b1e39156e2fe880f01b6156a407d4810bf905b6212858d24be16d48ce816c8bfb163401283ad0b2612fcaca83df1916203ca9f921b233a17f4252480f897e0a1c147803309011f66a4480248fab0ffc15f46738c8a187433947cda1f2453c15f440d81da03ac206479386363a623c8c07521691bae78f8f5124d23dba2a7c5230a9e1acc33386ea8f1f076c776478d8be251ca091ce59024637623a7cf5f0cfa3d8a314c4c50e4e18a4056472780920114279462980de01cc9a045fd8c9618a22dac425243512062c684a5094647442408e5287f716d48f54247a2fe32e4123430d8b1a08bc0dd82d8848f527c0e341cfa2ba4faa05cc5470a8a203a04cc6bf08421b4a02cc0492aed00160129225000900ee0e78da91b7e07946e340058076001431e80ab0e9d0016012803b00b20eb405c936d004a0c340518099075a1c9c31e85fd0512001412a825104b203a41d6858d084a330c623827526821afc2a384cd2ac6091c2b3829d093611ac1db8c3b22da221c4ef84ad02fd0c361d687270c7a0a3c03b936d0bf902e601d802500b21e3405183ad26da18f405c9431227608ae2de92568173009402c803b0ace10942c694c50b261e340518099075a4db412c8251000a08ac1fd83df095a0e041db825b291e02e4a2a86670e5d08ae1d683d1045606ec18688928f1b18f43a7c28f0ab70a442c6842508ee4ac42629341228e45da12ec55b04b91cae02594d0831f1cf4822873320921eec0c7472787be4db41e8942a89bb362c7b884dd1e851b0e7a88ce31ed500ee012922500751a5e2ac90130cfa40622acc6790d064052119c1ff0e9d00ee0128059075a00ec31d8233050a1564a748617a5fe0b0a2acc03b04660a1431d80250b2612fc02c83ad0ab2027c89d88fd0cb615de3238cc68ab312fc2bb42338b26009425f80590466304c2ac94171c35181612885dda11e41d22acc593097e54b2119c593004a12fc02c83ad0aee0f7c70d83d1282d00ee01295950b2612fc02c8567075a1774609823301d2505ca73803b1c36448483a82bf058a0b1c13f88fd0cb60d5c2e7830d23f60edc0bf8f1d1ec60b445514233804a164caca84bf075a54b41ef82331ebe4db472183810c0a15641604605a18e09fc7a08c091e3917f685191490a45177625f94890aee505c9b48e1a8aef54b487b8cb9275d1566a18853d8b6a495a27dc4890ac10fee212858d07f5096e163825b05890fee42a83fb094a4674361816d8c9619ca02cc02500b20f9203fcf1f1ea2486472240598b26009402c84fb075a0f7c1bf838126da49ec9fa816d111e094462c807f0d9612f227dc3ad265512f68a7807511410fee2a38425188e45dc90d86c728550d562a388ff264e147216dd4e70232062a163c2c50bfa0afa02cc059054b0f940124265898a233a02cc025244a01620e2c279038a13ea12ec5590d2e0e4a02cc02500b2)) (q (ReplayFast.packedGroup 6 0xcc00f8313053203641da82c50c9e0b1c1df8567196a0bac1b3907516910dee4d582f515ed0c4e0c98313000a2c0409489b48627064c01983130066064c00f857f06f62d8c376873f208a1d943dd860f16fe060c5a6874d06c10dee2bf82c716020dc65fb834b93ea412429d43138b862b0a00fc313003e0d2c4b2800505ea29121a5c01f062600cc04790a5000a25dc17a8a948627064c00f8005006626d45808a730ad24ecc39990a5158615fc29d93c0803f00cc261834b07ae04145ee9429032206ec0e0801f14d60d9c1898399148a101c12d8778862729ac14c824b05ba098c83a86c514c1007e261839b0ad20d2c01983d7020a50a40e081bb17ba15f41df83130ce215f41cd8569003e16642be839b05ee19fc4048af6811f0e6c2b4857f077a15442cb8023011e4eea1a5c4c3006615f41df837b14661a4c53590f506ce1c840ca873f06e20e5c1cc92450eca298414c867f069641d47978263026a4d72349c03308631b1c63b437b89860e6c2b4819300660dec218801f17d2154432ec2f7152910c6019819309860dec1df8569062610c43e6890486f7164c37b8cab195a0efc2b483130d8e0dec2df8f83110e24a21bdc3bf0ad20c4c835837b156215445f444c3832629cc01984c307ae04145ee9429037607045b1857d078a1974580906f13ea1fc425684af0ffa1c045bb44c3832629cc561857f00ca130c5bf468b98b62d32261c57f0ad2130c2cc93b70d49007e3de87c50e661dfc819801f06ce079457b892f055519c614c90f10496199c83a943f0cd70d9c5a4465d96c60f142be829921e2092c33390750de22d344358800898713143dd87bd181e151443d4431832600cc2be8431077e0e745f484c314661c8453544c3862615445588abb076252b46aa443194e62b0c376873d0e66422462d83b116990dee1bd83bf06261ef4481922115610dee1e9829914e62b0ca4e92df0e6209e462d837b05ae2d321ccc39907362912203d46107fb0bdc57b425ba0922fda0c9c1930afa096c0028953019627aa194c4b52781096e0c980330b86277c084825b095a19743e9425b832600cc2e189df0ace15f45e489f513d5064e01990a5080e00142be8193152a032c4bb4193880e19c412d8567096a1a4c1e581f90afa001427e859321ce1cbc0bf83290b32199c335866901d2106421287bd0f7e5154218879908fa56449dd877103261a2c35e87e30986032c45b8b090f420ff4a83425b8ace096a338c3cb0066101c2b3825b096a05fc074885484b70f2c33884ad2b2a4edc12d8537138119c67ca87828a7712b43564407806621e401985670212163429d8cb315760f1439684ad083e1bac21286670cde19c4a6290e9085608fc29b8471080e2b3a396cabb1466159c2be83cf0b3239bc3dd87bd0cce411482490f120de246a29dc033079e042429d8855095a12bc35690490e5a199c87886eb161241bc474472da48a06440ca872d16d5215629d85670afa16645e487bb0f7a411482490f5123641bc535453b8ace15f436394770f761fc430785970b3214ec256885511e651d48378b08923b1eb45fb491b952a43d457b49199466316c558434f869e291248bc9eb12a64f044ea491582121972487c3d3225105be0c0816f121b03ec080802a856b0f4c0fd83b50532036415a90f08c8b09b40549480858f0ed414c80d920fa0b1c32d8645294d242617b8a3e920b1f143bf87bd2442007c1b38aaa8aa30e6c48285511a461cc40ef8c248f9b15fc14c87bb0f7a1f14822873320921dfc87a8909077e16742e887cd14ba52741bf839d23ed242614c8a69293a241e1ba9088920b40cc1cd855103ca348a481d0bb0f75240617b8a3c91ef0a6446246eb82121baa472c3af2b3244f41fb48bb8cce22ea09ec13d027e010c072480f832246ba39bc1f70e6e4eca3c8c4b9293100ce0198791132600140948ae28f23159c3c847db824a254a29fc4b50a7e2fda3c8c033024a1a061768782869f316c57740338ace00cc1a789f9177e2a8c3c88b350a7656443408b248f230f2c25c93b704b614dc59d4681977e2a8c2bf87db13ea526c571434f8ace0f240198bbf0b1a203c4ef88650cda172c40190e9095a107c3b28537084a12045678103098a4d04176917703222a5435986c7075a2aec3c890b3069e1a04558480f901e21942e58805095a1f4c3a088e4901f0f24432866d0b9630cc4008805248a12b425787330e8207644729409101e1a4c47448f395064edc53d48eb9632316c52a48e58afe0f1c111822101d20644a2247d9884a022a396c4b928891a7e7b182d11e39197e78f82d11edd18363dd808b8ffa41142c693b92896022c5ff43298afa16643dd90450b1a4ee4873944b0117155c045400783f615d4306832900ee07042418006886314ecaa7441f895e2b2a047c1d70cbd00ce019869f11d6164c3ec86f7006623942c6869f095a13f421884251eb63dd4240853711e6023c26280750a3a1b1c20f90b30e5a3a32479c2f116751f66019869f0fb223ae17887da8fb31a7c3ec84ad090123a62578a7a91cb00cc46bc2f113f1085e1ff821686a7004c1a946f982e61be2469cecd1d9115462b485508ab31a142ac432983f6530a192c3290649233e1d888f691970ec49b348b58a52313a449c52d1d9d223e002811e910f0f4c67d450187a6) (q (ReplayFast.packedGroup 6 0x3e443580f90fb6230c465c0651421230e03281c505e6250a047c959011e2192443cbf712b11f6e3ed80f910d701945df8a108fbf2fcc50347db80ca15a43ed47718ad2049207cc2f101f22c620d6c1070b222f1c63e8375034e06b41fb8353090a100a38dca650a52298a236cbc7070231f45e5935f0ee103e6178846d10d621ec06a80f90cd61f7c52c8a4f14ae1aec5f988030e1e1c6c5d147df81f219ac1ed85930dee2f1c07f837f06ea16fc7c187df17f620043de8bf32b3a2c9a43dc06513f121ae0a7800689df02740a040f9a79606bc27780f881ff0ec45e386a906fe55f206ad063270e035406780fe829f053c0bc814f0362026c0f648558d762fcc3d5c7ab174511b6236885505f6268242ac809111e0ec400e82fb05e2256c0b687bd04a222d4944899490130f6c1a347ffa84a2c52182c6af29ae4cdc36c86d3060a51723f2c16d0f791f8e12892888fa72fcc4d647cda30a07d2236c3db00ca11b23e1c58503421aec89f47bf851e0a1c31d94de8f4f2ecc36a47a183525212374c3a30d4615ac37484c10a564dd2374c6a30dd1117e22f803f8f4200fc24e47a1888e114c22a8de48f333a0c73981dd1b511e1e6fb9527088237aa22fd5851be910060f18dbc839b07343324185801e0612116c0a71afd053e9e4927d0ad903fe20085470a8a08bc116837f01fe15b422f814e8ee3026c200474d90021cf446140fb81f64f42183c30702d64d3239fcc1705210d865ff88030eca0d8239dc7c9100104e625681388e5b143c11f41eb89061e1a07cc0f9014a174c0f5468b814a1a2a394c3b510de0364108860502ce2432381c13704761bb6081802a85370a6c0b488ca8d8b12e449946a9978e31f41c081a7035a1004125935e8d270bfc1b194d48d1731f408381a7035a092c09b4677a74e05dc2bcc57903dd041663a8105034e06b41258604820309b49888101117119c6048802a8203040407d8cc5005519ae64b860f814e416a14dc2990535181605281368ba705a40bc802a8b5f12e435442e583224c7a14dc2e50b5d08ee14d935e847308e411d876c8b7312dc2dc45c38ae64e4a2dcc4250b5716ac8b945ad87520e9c4e4455198fa041c65f921f244e486a2a7c66d1c6d14ee17882ed13d114de0d284a68a1f0f4c13682af2955142ea5695348943094483a8605188a1282280c379053e35ca27cd26f26dd130e17b82fb128d12767ec9009089e37da236c46d13ee0bec4a4446d85e21f92019ca21231600ca046c3a3011910c60a184f887330ed424e4033942200cc508839914424d2c1fec2f713d50e661cc83fd006628421feca1114420bdc4f5843107fa277a218c2f1295227e2211c1910aa50e661cc8a21142200cc1fed30511ad0e665108a1113aa28244ef856f00ee0ea499e89eb23aa287ca6492b50c9e1a6c1cc87ff14010e66a4b83630b7228721c8c3a30e062cb414a8b0086f72fdc571434f896a264a175c5672991097e0ac815b16ad03765fb8b00811f421c5fb40658ace0194003808f0a620dec3dd87bd0ffa41245f980dd05d60d3c1bd87bb0ffa14c43de904910ca07f45fb825f16022cb416b83fc85d7001c032808f06f61eec3fe8bf305d621948528b2485d7198c06ec00700ca023c1bd87bb0ffa2fcc3de90490a620374175834f84be2d8a175d0490e6607f44328bf704be29cc1cc8b2d16020c0483583b104b20baa06ec00700ca023c1bd87bb0ffa2fcc3de90490e660374535878b20de2e6c43280c115ee193c84c8b2481bb001c032808f06f61ef482487bb0ffa07f44328bf701ba0eac62a8a4505ae295206ed04917ee1ccc1a7922511d5023e08f8bbf17020bc48528b3c80cb159c032808f0a62017c1bd87bd20920374561825f877e142ca6440dd80be0dec3dd87fd10ca2a8c3de904917ee2a541da9388811f15f40038ad10796023c5c0839d05e20bdc3e18b3d01ba2c32047c00700ca2b4408f866316de072cac881950e7614dc922867717223afca8285be80cb159c032839100be0dec3dd87bd0ffa1ccc8248bf3123241bc55d825f152901962b3857d000e2a1456883a900ca023c5c88b81080e316ca048b5902a21e9c0e5916c880f15f439887330e721ff43de87fb271a51c42cc41bd97e606640de43fd8552177a1ccc68b14e50e4602f8a3286f715ec63143478a9e352a19bc2f715190c4e0cc819712e10bae8248733066d0b1e14f890e84e70364128907509420a6c211809304e64d72119d049230e20fa0c5c23303150aa61ea85ac84bf0ec462a41c587a238a20dec6bb0a1d064e333921e80bf0f2c64140078326001c5088033000e017c504819314220e742b3857d037a174c73741bd800e12b43e984250c7a1ca203bc3ef073a47541a382a91735017e0c9800714221a4c019c2fb12a5007e16b839108d9001e1898033077e0b1c002839d000e159c2be81bd0a6e0bec4e04007803e0c4c01982c7000a097c2df81fb0aea060c0e2861b00be01dc00395a30d7e108412c8d2700ad06f6011836706f500ce0c985930dee0b1c00285bf0066007c0de83131f0624a41b48f3c858f0c4c01985c3058e10c412fc3bf073a15f412f836707f9097e1ee87770ef241148248bf7123507161b4866a837b1b1c1e981fb0766140418090612502071488e823f037a0e24a1c825f00560cc414f8324858f) (ReplayFast.packedGroup 6 0x30fca25880b0c82184435a85070f3e498405a876e85c70b8c03283fd14210b8e1718c270fca21ec1f6830f0f5a0f3c032877b060248fc3dd88b508e50fb603289de85c71f94032800705c6277a119c23328110b8e1d585ad05c627bc4e4933d08b6279a171c30f0f5a0f3c5fb86570fe2412415590450ffa0fb4a258bff0a0a0b8c50544818ace0ea424043718afe0dc23b8c065000e1dec3b8487b800e1dc243ac56913a9219e3b087bc84e309c431b828e90a310fc7fc4389a23a0e2241fc38706f2513a41bcbf313cd203e12b92ec8fff0e942b482068fe712d44a9417182e200aa3f2c30f214a1eb23e5c5c10b7a1b223d6c0d506f6028c3e580650fca1eb44ef83ab07da31544ea47ad8fca300c2b387ad02311f963bd89de8fc705448d747cb86f601943e547db8c7a0a423e5c2f114211eb62948a1c8ef74cf4504447380ca287207ec0a52acd028e1bd80d508e603f456887cb0ee20eac447903d06fe535c3bd85670afe1eb40518b908f970dec07e82ed16191c3e2b486818afe24742cb40fd800e03f41bd868109ca159c3d6866d271e491438788008f5b19b42e5924511d2064444b470f8e66064464f81ee8d0303f41bd85670e1e1a02240c407040d03f61bd80d5000e1eb42b385cb095a107c24080fd1ad6029c2af92768ce3026c33847ad8ace04944bb47ab8aaa07ca3bdcbe3111d063e1d4818e88e711cc1bd82f117011dc60328a1e894715fc08f886317ee2dec05382e488e70dec17884728903128c64b447386f6035456187710ace11cc35285ca88e7001c21284b9014e1fca081c63b0da903f621284b90902029c239810301fa4ac42e983348ee3159c38789b48ebf0294172c7f10ff24114388822105ca5022389c657074e153a387c4b50e251ade2b483c70afe4eec6c7859700c203c43de90490d6d128e262858d084a12e40538473081218d424180fd09451ade83785428cd30bc41768a92895305446c0437b829e2c62119c7a30e61064e5f986bb03421eaa0b6c5350f99053e43d80d5029e064c1d58aa304662f8c52a816d0e7a219a119caa30ace064c1d5888f0466116c99e870f131908ce447933d075608cc1bd87db14ae0fd618094d686f72fbc3318b2684674cf41e5852927762ebc0c886b30952182c52741939546064c119875f0cd60dec57242338afe064c11983cb0752159c3348407281205441fa8d6b208a2b843dd88b08cd3064c1bd82328af335ac0538151101e07ca1bdc3cb075215fc2b3906f080e1fc4a04904502a20fd2119c57f01ee4e34119834f2782156a119c57f01ee4e345ff861107960ea42b3889f12fa12d420386690b3205fc3b4878b28120ccc32a803702ae08cc20686b683271d7c0c9866b1675064e3af85670ee2418c0ba84e507960dec2568d6b0af2363c87480e903251dc62bf8a3b10c6195c1d389f517ee294c15584ad0fe212642948a588ebf0d3c1bdc57f0ace16643de904906f515e62948535166d08ce56e8cf51319053e43d814f165a15e41198be30afe0e742b38a550d731c5c329c67f0d0a38da119c233076200142c986f7060a1d7a119c6b904662f8c2bf83b10ace2c9452a80f718aa1ef432985988d7315fc1ce85670cb31dec8ea88748467223c3b888b5060208cc3de457981aa21ec0a78b2d0d7215f43d68be3145215e407b85290a6a33e45538aa10d6649f432c47ad85f625b23b8c88f077a159c29488b50f5a4eec3de81a12092293c8d6883e8ebf0bec4ca46b98fc62a9232cd259049612822bcc3b10ee1053e2c98b2d029e1abc2bc417d82fa166c64b45798dee337446682f715c1053e41b814f10f50bae0ba8579270d053e59685670fca1f2c32c87ff116a1ef4824814f05d519662b387e50afe139407c80f70e2e194e33f938c81d7159c2bf83cb03f214a426082ab175e363c93086590ca61ad435c80eb0ebd20de06a8337153d1ffe17b8ae68fcb0bdc57244e189c211e23edd33d149d1f362b38bf7095e4ca23d6c3b10afe1dc62b387e50b2d10c60308431040d0fd611081911b010cce3dd83cd060248fa0a7c6790d0a1f1a07cc2f71475035607c80d50666053c06a80f907ea2c5c4c58c13163a15ec3b88a4d0ad212d42cc87bb0ffa2fcc3ff477181aa03e40a783f5162e20dc07c80d5029e0fd44c58adb0ee233d4526477181aa03e40a783f510ae2c5a1fac3f516591c3e2b3857b096a16643dd87fd17e62c92199cbbf1659053e43d80d581aa2efc19940d5829e03e406a94891699053e06a814e8c5f027c84b433381aa03e45a64315819628f20b4c6570555053e17982ed12fd03feac0905d147903965208a7514ee2fdc3d688b481ab03e43ed8169177e053c2be80d503fa164c33581070b222f1c63e80ff06fe0dd41c281a7062a12b4236945701ca120c253919b09a2447a18ad55517022194402877511d505a63ed83f50fb603e43e68005023e18bc1998771134e219435d88030e1e20048248005023e0ec42c986f7060a41744db869b174645140c8831502d11f36199877113064624432433386660fd6288817910a100768318175270e00742a287cd284d0cce47989612a8e00141d8862f14ee29a45f988050eea29dc2b3857d0b261bdc18284b5124e29d20b4c33302d20fd2479c01d068d23ae2ca852916fd235e3dd88c38ffa21ae5f98b628fb7)))) (q (q (ReplayFast.packedGroup 6 0x49421281af1826429417a857d05f62c0c59793cd27820f2439884ad09621ff43808b7885eb42940d78c13024a0e244ca84e5131106be212812507120bd485280d5094606bc08f83d10b2208bc0c8942505fa2be417f8bf3228251ac40042fd8afa0ca20d7c0d5074215a45978b030afa0f2414a93cd0e6e1cc417e82ff0ffa2d9437781af07aa4bca251d0a501aa10940fb8125071226544e184a313110bd60928389023e181c33582f505de2b92335c607024a0e244ca82e91311181e092800b0c0e0bd4578856d222a2be2303c1250712002c4d1856d222a26b2212ca83024b0494852949701a9049630390a50aca0e242128c1314a204944b04425a14a03541c484250e19196668d88b48c0f42941ed83892a8e137e178895a89b32fcc5344389a9fa137c85284d9177e540c06a838916222d041748b84871307dc1c48b6d0adb2fcc81c88dc89bf429406a84d929fa29b426f95031511137e5f988070efe237430344d9a14a035426c94650e621ccc3fe87790f7a137c45a80d50ada516c32c456d83624f242be936f0d6620c40f9809b0ad9196646e8b2905d22bea26ccbbf214a540ca7e84d91509190e2be80bc87134294a7e8b2f16ca0e249d44607977e29d226fcbbf09be540c5c044dfa9fa31f40c8885516c5136663e819110aa28fc52a82e914e5128ea1289ad0e761f4a212c529023d09de294827687132c0c3e48b6481f30bc407c416d8af605b2199c109026d03ae3dd87bd0ffa41245fb8836801703ac187800b09bd03ae075830f0016035454a42eb8a520462075c2e3066647fc2518425061e0b8c19981750766002c05184fd029e164c26c860701d60bac17483888c0f0ecc27e86f7060903ae29484e51a2e1cf482482e901d61e54ac044d98946109418782e3066605d41d9800b029e0f1c051857b09fa54349dd859703421ef482482e909b22f54175838889b3269c3ca883489470ccc187800b01460b8c26c84a317aa0bac30344a3861e002c05184d90a52109419984fd029e128c601956f05de4cf44c044a389460bbc4c44425861e0ccc005814f0cc60bb421243338ace0cca306c25b0e79139617489b686670c3c005833309bf0bb40a74333884a0c3c005814f014613f419984d90a5e164c37b82f109462bfc3578cdc89b30c3c005814f014615ec2cb87bb08571ff464a433386020c3c171800b01460eaca6b8333116a137c52344298b362612212c30f0016028c0a782e3084a19ac99e933313011096303811887db4cf45b2417d8196255a005c2e302fa4294005865d214a002c215438987122e02075d33d16ca23d44d383a701d50e2699e88d7116a2d92005c2e300161094214838905ee2c3457b82e320c6158c2bf83ec871305d41d981fb06020f4c1c493588853109417b842507b6164c00586f70ace0c3c17184e524fa05d493c8429095a5654055863d293110a61de84290afe164ca8885990f7641142ce819100c207c404f80ab012a091c25f802b1fc23ab405784d9117a4782214c593277606440f880ab08511096171800b02ea4d6c0058425023e183417191ff0afe49ec48e88b50b3212d44db460d823e49ec99e83f115e91096212927b0ace26d42bf84b5123a1662212c60d0ace49ec2bf8b03130612d429a8599084a2bfa306c00b0afe0b8c2b385970f76418c2a38545181d181e294933d15f1128e5818529160910c62bf8599095a12bc3c1891516111096212860c885749ec561408b88561b52005c08b0016429454a400b8afe022c2b3800b24f629041ce83f10cb228fa005c57f0ace0ea435c83a90afe022c0058567059649ec4568b03080e12040c7820902c2055c2d6440d87521ccc82492dd040d022e045856704b61ef45f440e58ace1a02045d0a50116039493d82f7145d039604590a501ca49ec17b8ac481cb4294005808b0a5214d4072927b0862103417b8ac088630bdc563440d85c6029c83086eb097210943cf927681cb14a41718311138615f435a80f713ea25c425686de8117022c93d82f706e203920cdc0a71a0e0b949b8408b8ace49ec18782e3074a074c045906f05ee1fc43fc8913208a1c44218408b85c615fc294906f05ee27d482484ad0d5a0f2c251400b8fca1dbc2bf85670116165c3dd904500160f2c5d7944b0d6606449408341147d002e3b785670116046c005811f0afe165c3de9049096a181c82e83a90bca02d2005c76f05f61f942b3808b05c60b2c27e86b5105e0eac2bf85970f7a412439987bb208a0b8c0e9905d17360ea43c58bfb0bca031406182fd03362be41e58baf21d230fca25869d01da002a0cdc57f0b2e1ef43dd81f907864eec6c7880b0eda066c206864281171dbc2bf85670fca222452385290a6a2924521842501161eec69b4889861e0b8c0e9857f075212d42cc87bb0f7a411439990492812417426d88bd0863512c2188c3e905f164c37b8af51e7a12d441790e68fcb1ea43b7479f88f217d41ad477b8afe0ca23b7d0a502522a5235ac6c711cd16b6a258029187d0a5e20682968a0f0684410432b80ea5102163c201058d0b2619582c885c70b8c18787ad003e01943f2877113bd116e171830f0f5a164c93d845b05ae1bdc655445b85c6223c2bd80650fca1fcc2b385990f7641144ef8d0b14110fb64448d0a816b07e42cb87bb208a1ef41e590e9175e) (ReplayFast.packedGroup 6 0x3969c4866706f203920d4c66701c904e61e3839107920e7c05e8015001606a4a4b85670afe04e42548863171d06a61218a890a5e2fdc0d48a7c848714d42948c3514fe06a63f880a7048635ac82281f3032206a40c6804b0fa203a42d74139814e15fc1218d6b03e605440c881a9031a012c10387310e6641143de821f0b3203a409c4391802a0f2405e8bf70fe21ff42188ad50a5e4b4c5f98391154a191455e44318a522b421e4c0bd002a002c1e483710016005405e83c90e3610c45ae84a997ee126634087f0886315fc29a852916aa10261e5857887932acc29a8529155e2ad46b5889703560634025822c835b15fc4338596817b00341e48879017a002c33183e5014a1efc9ad81ad01b61e9c14843c9817a0f1e006800b077a0f9405287bf10be4d6c0d5818d0096014409b82910212036a1ded1bb036e1b1c1ab8bdf079a4904053809b0f424a4c275416d8cce0a4c072c109261d02f600680e50ace02f40b68295875e4e243898b3c82db159c0068663001a0ebc9c4816d0e262c920b6c3c31b4102f600a800b15622b3c56882770af602f2072c0e5077a05b42b38015001615f414a83911ad6029c0f981a9031a012c5fb87f90eea16542568140877b0054258416d802a002c121816d07222fdc3fb87a50f9a15042bd8a3715aa21642714391922228c214ac57d0f9905b655a8ab302da2aba121cd6b014e54040f9814503a100be25f8898801b00bc580802f002a2b0c2bf800d019626d202dc3cb1b1e141462f400d801600bc5a680151586003402d8b810cb20ef45bf405b80b610a45b1405b879207e41e18b4d05fe0e7c2ef87f10eda0a54596885f04864d6c0da805a805f0bdc01782fb130d00be218800d05ee002c5778567005e029c2048b0b0d46175c8dd8af6805f002c17b8aef005e15fc006839116120f1c585443180160e74017857f05ee00345778b0d0a0e196457b8677161510260bb8c6510fa474c20480cf11350e460bb84c50722474a214c1b710bd0f1e61a8535078e1fe21e4c17718ca474c02780cf11f6226c34843c78eea55e21dec17726b50db632c8978817b02f40a88d6b083d0cde2bd89b30ace14bc2cb4307893241143fe8643023d0b9635986670c11050e2b3865281f302ac39f847a81bb05442cd400d801a005407c814307920424561857f01d22cb41e382230e7a412406e414381f20054517857f1482050c00a80f9145e15fc520800d01d2042452883c70c1a088a07cc2f701f200bc2bf800d01d20ef411190450eee1cf4399903302a21eec17d82e5001625fc46e8981248210a41b6811e85cb03e400682e502120ef42bf80e9044641143bb873d0e6a0bc41bd42e5802a0034084833682fb06a418340f981f20bdc17d8958824315f40be40f9801a042407c4119a71a199c31640c7814a4f8a006c11916020054006811905ca038c561857f136a031c9e08e0711da02ac09043c996022b0c2bf832913690e96400873d0f7a190c2cb42e5802a0464517857f148200340a1c0cb12c1046617d800d01630bdc4c3400d828602c40068431160215fc59683c70232029c17241198d4a27d2064c57f0ad2165c08c80c88287050c21880b1001a0e9428842e585ca2fda1d2cb010ad20b2c2bf811b0192166425686a5276e2e0499e8b630d3a029c2b487ff2afe0544060869103660e341e481a90055050e21880b1001a1c3c58040c98f764114a2587bd0e6615a41d287ff2afe03240a18239a08a07e41e582390b5906ce0d981f0886300345394165836a1c52058c00d002a2b0a006c00d05ee0bc4571400d805e003433582f700c20bdc2b4811b01622c343d88430816314bc584933d0c8a2bda030c00b15dd008e00a8a94801b00340308567077a15fc011859727761ef40c88733095240ca030c015152a0054272400d8a22159c0064023804619a2006c02f09a60032017c0150cb900362bf85970f8a1dfc3de8733077a4eec0c893bd03a60bdc006802311ba40ccaac815f01622f9c38f802f28fa22a2006c0610016240445290332ab200dc0a1816501620032288c59d16fe167400586070a221ce43fd800b0bbd181e2ce8a728a231444303469d8e621a0682287fd0c871d1ca25450786c6141a2cec6430cd61a0417b8b0b28ca1cc439990450ef20bc42ce88dd15c60644a3e8af68d03002c17b8aee8cd70bdc522466980162982321c015096218bca4b8ace8c5f005451943378cd20cda303d46515d514463ff84f396fe058c5a644e585d22a8a258c00b1561128e08c85ac80470ef42bf83972776008c0c8836301f251f44844425831a07fc90243d5a9ea0f4c3d0802a87931024317439182ee15d48b784f30d56471a092c67f1191005609280150b2242941a383d10a224fdc008809f08c506be29787cc802b0054a2d81af002a4294a2d8b2505d22bda1c4c4ad027d005609295030712429400a8a85161a15f40fb80d507460bfc3b98b3c8713429406a8bf310020e2417f83c501aa049400a9049079207dc5df839087932fdc5224389a14a15b406a41af977e2d8a0d6c0a521aa1efa092c12510ae06b40d790a505eb2cec1778b7e835b06bc0d689c0835f06b485281af023e0494013d3c903621e2400981730d4e009a0d7c2f5096a06bc06a42f5a84a035461a87f10ffa2fcc4d541af8a52190a0d6c1ad024b)) (q (ReplayFast.packedGroup 6 0x15f42c9800d035e008c084868b0ad2064c05384b902760304aac87390ff61bdc82e869b19b9064e0118569083e16640c987bc835f00343458ac3001a1a2c1788aa2835b1cc43f894692065064e006873320924564819905d218e34ca0c7c16d0b3105ee5bb852f170105ae074816a82db0e843de8d3b0f8905ae2bf8569044605fc39e84ad0e66432c0a041698d52035c23641638afa15a44684105992e1d42011c105001a0eb401180a501b208443838161826e059c0abc0c30dd9008e0068105293629ac006810500460eb4a458157146602940618567074619b40b08e37150a193c0f9926d01ae226a0b0c66d05fe07e41e087c305aa4e0a0abc15714a9008e0ab837b001a0414a4d83ad07be0dfc0118a5d0146535c2b382eb14d9008e0ab8023020a00341d683df06fe298405194d703262a0a0abc00d244a04120aac4cd0c690416006815514e6050c082800d0d160bc45144105801a04145194143873a159c2bf81430d1e284a011c00d004628ca0aac86f01b20ed41088167014a1c0c006414f8b0206f2094c56b26f104863f9803281ff170428740fb8b160e6207cc06510e903962b3803281bb0dec58f408f854e023a068c30f0f59028e18780a2818b0c3c0a740c381a208ea032c1d300c902f60fe849a806f15a438b40298a8a0d52011c10501a900360478015001a00a45f78023152a15fc072800b130e291457788b7075212d43ee87690b3219443dd87bd0e66412443f943b20ba03140618155062e02f2011c0230afe00a401b800d011e2fbc2048a448047023c01140378236023c006802917de005454a857f01ca002c5228aef16120e842578407090208242cc803702aa03743dd40e58ad2291206ec5cb0471023e07f808f01ca15fc06e80f9279a4f049e18731095a0c1a07cc08f01fe00a407280dd276e047c064cbf709320322047c0ff0f5200a400680dd17de221c3f887fd01ca03fc047895b17fe1acc071838d08d20f544af8bf3023e131431a40dd81ca002c06e40e581fe03e43bd80e501f626ea07cc0e501fe15fc006802917de03e407dc0ff0afe218a07cc0cb12c5039600680ff0afe00a400a800b014a03941ca885f26b606440a880f90ad2081c3988733208a1ef410f859901d20e2207cc029001a029400587bf10be01ec231935b002a03941ca837506ee03fc5f7812102520a4431d86370006131c11f80fb216e0ef45f782ed01f22962094cc1701da0a048f3841c82432fdc0b483710fe21a0453f40ff802a03fc0908cf512ed0486006802917de18ba07fc00b01fe037631e80dc81ff00340148bef002a4d6c0a88bf70ff215f438888630ffe28c207dc66f01f503e62bd81ae81db0a043d340e5a7120f94052936d0f7e217c9ad807b02f605ac0e890b701b616f472f40bda08a07e41e58c3f052e1db2014c0bd00522c2a030c57f0ad2165c3dd9045094500a605e8029001a0ebc9c48061109e2b8a06ec4b901f100a606e80bd005203942bf856511b60482072c00d017a0374014857f292e30d43f887fd192a4e340728a3a805315fc0058a3d031e0ea445281f90aca00a44bf84b50b321da43de86510e664124206878b040e03fc06280c302ae13549308c3f08fe03b438440298016229408d857f01ee063c1d48565090232542038c3f2896055c0b080290f1504864ac812107420d2a090c959130a0e8429a81ac81bb02f400a800d01ba002c547857d186a1fc43fe8c9510f22a3206ec015017a002c5478565144e03744b584b528ca1ccc3de8cde81bb02f4006801500162a3c5138163074207dc61a82770fe22a5c3fe83bd15220bfc1e2857d192a1db43f7816d151902f6094801501ba003409080bd12f2159c38988791329048606e80bd002a0bf43d4812085fb25e42bf856710c62fdc4de87f10ff21dd42cb8681073d048617e8a3481bb0e442bf8121062202f40658315186a1fc43fe90450b2603744e188950156166c0f98173032222449c687d10cce03a4241945481bb037413b4315801a15943898314872302f40908391002a003417c857d186a1fc43fe8c9510f225b21c8c00d002a002c4b782f3062b21e41bd4121817a0c440908391062a30d432c87f1073f1f6408f43158afe002c1948314872302f4188839102410d2e0d694650a520d2c398439197ee1fc43fc8775116a0d2e3ec89c2824302f400a800b07220d2ca4b81208723255ca4b896e86970bf451541ad8aca058c0d64311817a00541c88529023e002c09485350622267c2be834b18690e4605e800b0e1a14fc2be8863133d0ac61c882b11ba90e466468f98862b0c544ae42958f5607d209cc0a70f5635aa05ec015027202f41c880a703e606446b581670ace0f241cf8acf0cae2fdc71b87f10cce41143e884b901d216bc252842707ed02f605e852902720e442b383c7001a35ac0b98167014e0ebc9c4800b052a22448dd80cf213a151c2a2807f0f7d0a5614a800c878f003409c83af27120e446b5816702e6029c00a8bf70fe21ff44328aa7112246ec0678a9d213a0f142a487ef0cce15721c8c015001a04e400580bd075e4e241e3857d0ace0f241cf8391159e0f2c218865717ee38dc3f88667208a1ff45ff86b30efa198c05287bf268e217a218c52f0e262d021e4c00b16ad0f1e29a83918ace2b2c3898b348487217c9ad81910fc5) (q (ReplayFast.packedGroup 6 0x4962be80070746164c2b385970f7a412437286f70d36233466e8a7081ef00dc5f087bd28d63cc2075c94f11ba2532065d115023a2b0a04bd4b521d1023e1d687b717c1022e1df80970029022601b887a805f023c00a400780ca001c08d801501120494044802f0afa03dc003811b096a159c065859913ce1ef407583c52092047c5d58c350d66186c4f64089805e001c08d888f01ee12d42be80e50b321eec3fe8bf3141100be07b8007023600540728121005e1f1c33394a7098500be0b6816b01ee001c00a802f214a277a017c5bf01ca15f408d81210b321eec3fe818f002a0f4c2c983cb02fe2ffc9c68089247e03a4359866704f209ec18482a1005e1084045416d802a0a6407b80e50afa001c08d81210b321eec1e988cb293a07144ef416b81ee001c08d82e3035a2802092d0a502d903e6852801481ef001c07b82fb01f1047625a83bf002a52d439740f9802a0034018808f158503de0038567028600dc99e800d002a03dc25a8bc916c503de01b83cb0af600540068299023600142c983d3096a16640bf8bab0e5e1eec07486b30cce4114173944b04f209ec0c88c41005e1e841ea852502e607c2047d2250019001e030808f01ee001c4e140f7811e005407c808f01ee251c2b3825b014503de047801501ee03e6852894481ef023c07b8015079e4cf496f826d129903de047894f01ee223c07c40f7811e253c07b80f985ee251a07bc08f129e03dc4aa816b0ada253407c82a9128903e60b5856d129a52a400a40f782d615b44a683bf002a1594294809797fa0b94874408f802a00340188977006e00540fd800d006248940478143133a25cc16b933d134d023e00a800d006200dc04783bf01ee159c04b80d38ada26aa04bc00d076a03e40698c0702ee15d400a817d07aa086435981b31756025caca40f7806e0db401b856d001a005432c94a91359023e00a800d006200dc0cd808f12e5016e1b18128806f0034011888e802b019402d8037023a15f40ce80f7291200544f18329139503de02d8bbf023a03dc4a44037806e047406ac2fb165900de0ce857d023a016c06a806112b6263c0928036833b047402d819d13f10476032811d033e016c5df81af001a016ca44819f823a067c0308952833f008c0de40f7a912003202dc06100b503c64ee83b915590316447857b12ae25e445a865901ee1ef44b78bf3076231544b840a38afe0e92047d33d076a03e40698177134e05f43cd81b30a4a01c419b80890f75016e047805b023a2a8a047c97700b7016c06287dd0146023c99e800b05c60ec41fa89aa811f002c15380a3018a0b8c2bf8c950cda200440292450e821dd40c8819f187e22d4078882b0a86182c4b3405b8afe063c02d87dd06f60d3c2b383a3023e16643dd87bd20921b9437386a10d0202d202dc9930afe159c0c789c3035e023c0de89a10ab6208c32c8c95248a2704400805b033e2fbc078854312c906f617889b4835f01944a941ad831e047c32c8472833b04ec006419b8cb226da0c9c2fb05ee26220c7c007000a00320bdc00d13d24f0c4e8416f87d605bc15a416d801a002c4f2894b0f52276a0b5c45b129504ee0b581670df204ec00c879a82d721bc18f837f076a08444229034827716440b981670df20b6424240f98aea2dd2068c3212875032696c84f080c3008c43d80d101f221e4068806100ca008c08d89d5019251d44f540f98046019403089f901a203e44ea86630ee103e6030802300ca039408d884d0cda4e3c38992451002067c2d9805a81a3008c0328a1102860186011806513be2efc011806513be4294030802300ca14ec4fc406180c254140684061804601944ef802305c601940308a010046019450880f900ca008c1fe40f9804601944ea85e70cce2322030c06500460184032802310f6284401183bf072e01944ea80f902d612b409d416b877e15f40c7413b83ee15ec2c88107292605b44648cf90b2e199c27f84a708fa4f4c3ce8779035a0f72068c02301a2001c3ac8827020e477463e406181a203544ed4023814a018400683ad02f6008c09d84ad07be0edc0b5813e82f7029409d857f004615a4030800d0b321ef439983ad07be0edc0bf816381d207d41028136827701840068139075a522c565857d027504e63628139045904ee0068061075a522c0b1841f0046029400683ad291615a40fa815102761ef41f38ace82c715f40528061001a0eb4a45841f0186008c2b481f303ea118c0a881b502761ef42ca852f15a104ee824873307522e6c105864f018249b2030c0610326008c2b4810902c6029c25c813b01820ea4203878a82c700340308299035e064c2bf80230ad21a942cc87bd120e058a030c06103260f2c2bf80230b26066c359917917fe06444008c2f0d2101860d781930afe008c2b4806102f613f405186a511c61662030c1af0326008c08d86a500c105ee08d8023032606bc596890b02f61ada030c57f0ad216643dd90450f46512c2bf85690b321ef439987bb0ffa4e3c873837b118e2cc4282943b10fe06740af8060835f050c0c9c193001a1a2c5614193832606bc0de80230ad2029c08484b902760304aac87390ff61ccc3de800d05321a2ca648acf292e193c45a8ab120764ac493b8ad0837b15f400681af0d16107c01181090ad216643de83bf0e5e199c48390f08327) (ReplayFast.packedGroup 6 0x160c5308a55192a20048248c35266a2a0a062cbdb07d2005a05ac4bb185101fe25d816880eb00c417d853c807f117c01f8075093a112c7f1407588ae557201ac123024e04b46d34031800e047c0058895244a1c1c6098bef0cc60f9445786f500621e6c9588da3213a49b42a385450ac6193c47e94f700fe238425f8075006a07a470d4035897e07cc14280b50e9e04aca51883b1c3e384c01a8e0c816b446480e867d202d01d600289a5133225ec1d1854e80630ed41ff879b057d002e003811f001622bc120400b800a002c03a83b5042a00c4359930d000a26944bd89c710922ffa03ac007023e002c4378074814700144d289b913620d8c0514075988231c444d88a10055002e09d8007023e002c36383d9000e047c00583b503f6008c120801b021e45740da858d085a1c542ab94d30955002e0028007023e210403a84bd206e002a03ac007023e21bc1da815d1136148c9df88ff206a10b403a40a3800a26944d88129138d01d60b98167042d001e003807501460ecc9c440a3800a01d49ca930d000a01d49ca89c480eb001c0519391016a0bec03a89a0816b2d3403ac0a3000e4e4405180b5000e13f403a80c5214a034c07280cb02a20bec65e80ea8197032c8c040eb81d60d8c094819281d726b437489a881cb177c46187f081a705dc9d380cba89a46040f7956503a101d60518241012a01d204bc6a3012d01d6051824103e601ec03a8191000e0a6405a82dd06560edc33380cb0b021bc440187650f6a0bec4d540cba162160437885e1100103160e480a2816b001c0518573016a05dc85893a703ea14048c28b98816b028c0e48057000e028c05a857321fe162427e80c50b7e0a8406540b5a3024bbc1c6817302ce02d2065c0a30ae6001c28083d309fa07ecab280cb03ea05cc10690ed10264cc2065c04321da03fc9b140c58b120f4c2b981fb076a0a6412088130726006c13c811509a213ec2ea40b580560ddc9b940a3800e21e4011408b800a52e2011c00500174c340324007800e4e540058b19000e4cbc003808b000e4e54005802326662ac2011c007272a002c4d04007800a002c00380dd1332007600286e0800f0014005800700462fbc051801d16962d7c09d856b17e62bcc40083a70cae4542051c00501461b84002897b267a26c2051c005134a2d2c55b80ef0cda4e0a04bd3ef0dc9023e0028b5a8047001400580230dc20192003c663284a0014005802318060ecc0ba93590d364c34002897b1372271c2c1839d000d008e00289a505de2d3a005c00b00461234045c877068d008e0028b3f05e2008a032c0051389008e002800b00ca4c345f7942500462fcc4009049186a0052011c00500462dca032c00513724b4c5f788011a2a271a030c00516e1017e0028ad28017002c17d899305e2002e005932f165a002c9978ac32666002c99789b4801700140058ac915522fbc56b8023a84630d2005c005167e0014005802317de4c3201bcc3508561fc2017c0052619008e002800b01de003400a8c350fe24114112866316e100560028b92801b00145c1400b800a0e8c4dc899912f62fbc2c189c70d46001e2b593151929001600a90a5001a002c171801524f6001c2c98023000a0ec437b8061005e0c1417d80c4805f018400682e3002a49ec011802f0ace00dc4b9805f157101862c9800d00160b8c00a927b0dee001c011802f0ace00dc2bd800507624cf40519049028629a41d48b9b060a19541f68529016900be00a800d00160a6493d83b10b261bdc6558cad121d0036030800d00ca022c0178cf515dd0036032800d012e00bc0478a0080cb0034017800700c9023e4478531011d003604b802f002a00341d6948b019651d455840cb805e025c00683ad002a522c2b3800712ba1ee45154097811600bc17d8b4c811700bc4d0406580ca2732017c061005e022c04b806501ca15f400380150242245c2cc82fb0f7a1d9c4654097805e06ba045c065000e2752017c08b0ad200dc2bd800d002a034c04b808b01a600bc17d8569006e15ec0068015096a16643dd87fd0d02032c43540d38116003400a80d3075a51d4a45897681a7022c01b800d002a26d446494b501a5025e1d68842811700bc01b857b001a001c2b3808b012e0eb4a4584b50b321eec3408a32812f00dc04580070ace15ec25a85990f761ff4340809705f6136204bc00d000e005488a811d145d022e00389648113131427a920880bf0f1435d84b5175500be030802f011615f402f85690b2e1eec3de87fd0e66133c04b808f01122fcc41b93cd1299025e2be85690b2e1ef439984cf0f8a1dfc3dd87fd000e03aca35868d02f61f7c447405f811200bc2b3857d0b2e1eec3fe808b000e2fcc4e7805f01f228b2045c0f7006e15ec00a800d0532001c04583cf075a159c2cb87bb0ffa52745f9948b1459022e01b857b000e159c2cb87bb0ffa2fcc26c82fb12bd00be045802f012e15a42be85970f7a1ccc267808f01e24f0c4f540f1a0921ccc2678bf7128d023e00a808f111d025e045802f012e159c2be85970f7a41240788065000e14fc4e440f1800e221a04bd225002900be017808b8afa025c04585690b2e042c2b4857d0b2e1ef439984cf2092001c1d18015129e05ec155905d111e1a8405a90a501e1022e09285670115025e07b800d024a0efc00a8567012d))))) (q (q (q (ReplayFast.packedGroup 6 0x39e2094d2130b4d03460688ee91f7a076c6f640d181a23b5c0ee8dd681a3077c0f38db08147028c0e282fc81474f3c02e8027000a028c030836505fe36541d1812903ee056440880d10e6209141e2876d052620cc11d864f075a0b020a1d49702e60c8c10b40b3843e02cc10340a38146023a094c0a3011e009c00293cf214a01740068113845a302a06ac30500c902f600e806481470c1401183d12079016e8778411009207c2013d503247206c4609858f279e4f240f981ef021a044c0a8826b08ce01142018c71099a0554a8586ff093e009c2d486cb014626d41788995131a016c4c540a381aa0bbc5a68b7716fe19b425986a32039009e9e481b103e607bc022810d08060554266950b093e119c01395030b1e1bfc9e792391826028c0ae8129024e04ec10b814306c619b42598fc481474f240d881ef08ce07cc02293c7070a02f42b18151279e48e460980a3024608e461e40a3a79206c40f7810d08ce044c135950302a24f3c60980a305de304c0064305977e0bf6852800d05d70bc407242e98cda4e3c92293210cf62002173ced91bb207747df42e585c610f46fd42e385aa0b5c229843b1bdd0b5e22b845510a10b563c3952708b2110c7f942b78a8e49d215ac6890b750aa615488f110ba3bf2155c2ab1e2217ac78142ab8bde17b47a441d983ce3aea0eac79903b207540f18eba83b3371c0ec8dac855323c4154844b086637ba154cde5087e3f3a14bc54924610a2e47f90fe84f70efc27c4223875e0dba108c19d05e2087a0a7c14f02be0bc411041b5831e088c102886902d9053e17682f70245029e0a7812105e2029a0a7cbbf16ed029e5df80a7260a053c0da827b13f62cbc5a0821129fa2c9a108cbf3100e1dfc18e82f70422295a13dc58b04f312ec3304211a6962b920dac14f260a12ec8ba8b3a829f029c00281b5029e08449e79305270a2954a0987330ef20c749828b2484234c1459e414f814e001429694fd09824c140a78b24836b4c1459640a78976540c05385510671029e25d846d020e4c1445380a7243e45749ad90970096105a0cdc23b1f05058637a8872821f12dc087411d8cae2912082c657152902ce10c832301b9026e108809b02c202cc052809b0422066c14d935d0fda047408286f70a25066e05280c30c1e12e46b585d302f2109c27090d2823b066c178811c813702940f980c3036a226c04d80d7036e04dc08481f500a20b0c11590b71989084610883ad07be0e04061885f26b61cac44d4211977e017ca4d81bd80c24cf40de416190de029406c83b502c2084213bc5590d2e19fc343902e84bf0ddc9ef425b8366342c106400186861a243f086bd000243aa12acf6b0a063d4a019c583032e206a002c005006509060028a24847700146ce4239800a532a116c0051aad08a600289e0844700144f84221800a2ba210fc00513f908660028b2a842f00145374215800a2d2a106c00516d1082e0028a22841300145c34207800a2d0a102c005162507260028ad8837b00145ca41b3800a2e220d7c005147106b60028abe834f001455b419f800a2b220cec005142d066e0028b7c83270014477418f800a2bca0bfc005140905ee0028b6082ef00145a74175800a28320b9c00513ad05b60028afc82d7001454c4169800a2c3a0afc005160d05760028a7882870014540413b800a299a094c00512d1049e0028a5a824b00145a24123800a2cca090c005171904760028b38822b0f2c2c285b110021cf45ff82210d66108a087c5850e09042e007801b0452176207cc25f14e629843798a8281ef03e4a5380f70c3a1e3492d810a81ef03e4a5380f71b3e0ae412a837704da0f4c1ac862502170a843964101a0463f9c21b8ffc81f303e41e983b5053207ec40994a704da20541ad40ff9b9e207c7ba40f984da03e415b88b9050e02de05b812f291d03e6a5388b904da0a6408480b71972528489b948f08d6094c8f585f1051503de14c87c120f901d62b9906300e901ae00c848300d503c62c59183196e1422077c6db0dba08fa075c073085d03960028b3e819b489400282f3167d032e08d80318062001c3858175023e0c0c9c3886f111902d62b98cd48167001401b8b8280ff15bc1ce910f2af620e437d87770ef21944399940902be0c5c3b680b3019a1c7c178875c80bb00145434037800a00dc05a805d05ee01fc1788af30202037202ec005006e02d41df80e50196524ca4b82f701d604240778585271a1bbc33380f1018643c41ba850b21120d8c39e80a500ba2dcc110826b21bd03c60028afd0d762c4a077c00515b215b455f40eb800a0efc069858505e21bbc5a286bb1655039600286f701ca0bc452d810911720bdc52540e5877e524c17b80e502120f4c08c800515b22a642c086f10cce43c2072c3bf01a6161437786b30da61a6c3af905c81a7001456c92d31551032e0028a8b14721a4c53740b5800a1a2c8528b0f05d22cfa03fc00516c22adc99e8b4a806f0bdc05a803701962c342c484bb0cc201fc42c8ab515aa41743fc8711260e0304052814081970efc2c28242806f02d401b858b18fa2f1c25d846d067215440d383850cc2151c2a4820f0b3500de069858101962ac499a8aa3006e2b3a069c4bb0672042490d905f0d8a04fc0489226819716041df8242816b02d498282f114a902d65428a33016a) (ReplayFast.packedGroup 6 0x47a053c44f014d0c2622880a6860f113405342ef8966029a173c44b014d0b9622480a685c7115405342d98a66029a16bc52b014d0b5622280a68593110c05342c78882029a160c43f014d0ae621e80a6855310ec05342958872029a149c437014d09f621a80a684df10cc05342598836029a12bc459014d060622980a681e30604078410b876a042a01bc3db006d035e06b84ee82df15d40b740b980c602e2125d339014501d608d8074848b003c1a941858ae6460402287d68037006c0c24243888e029a114c4f7183207d2113c1a70452302c0d74217a6ee0a420f6c2510b7d07ae20a81ea825b089c17341299e1a3c840008f7e819714e405340c5818a33c2043c5870251020e99e811e80ab020c0534035810e00d4863845d0c060e2c02a813f00c901563018055218e162420b845d0b49021e958825900aa307404384e70c060e2c0a640878c060e2c276814c806b431c22e86030716386c01a8055010e046c002914b019644da043c6030716431c22e952c806b431c22e8603071607b4043812d03c200d2096c087218e1174301838b05ce04b410b41e18aaa00ea043c1ed218e1174301838b0486089ca9680870aaa079c0f08ea88487431c22e8603071654b40968087810e07b6863845d0c060e2c70d40878c060e2c01d808703d9085e301838b1b7d07b62aa8dac83630274049802a829b07d410b4149829205340f681b08473092c3ea4227844e079c3c74231852a050201fc03f08f6029a116c6830d0a3d7a113cdf503be36ca10fc073090e08b42174207813601920f8c01d011d052e23c814b014d07ae23a82a9014d048620e80a7814e462c09041d599ea01920e1c2c7297507063418f7a814f029c5bb41bb88ca0cd20aec3bf0ba21ddc3fe83690b0a211c5ff81bb1041029e17d89bb02ba029c2c281c107360efc0e18b6b0e42090c00241c391ee0bc459a40a7814e2b2a0e0c121270a29ea0ddc1910d66154c08f41b183aa00120d1c5031ead057617b8b0880174d2c9ca800a82ab104c6e88410819b026c066806482a70e6c95a8b9b0d36193c8618c5902a24c6c467406d8ae6460481a93af00da08c20a5c2d505c60b5c1728dec828f2ffc3b08800821b0f3c1ef83791189040e922816a81f3051c2db40b98c2a480a001c0a30006129425b84bb27d6163c25580f9002202e41e883d706ea0dfc01380051f1e040c98491d10d961b3c0a3944f048a062401d8049040e1b0a081d2ef04de35ca001c0030172089c0138101a2da0012001c0a3017216e4113810701f20f441eb804500a6148c1228003083903e607c80a30b1e12ac241874481f302e411382d901771334a8540b981720c3405c858f03d612aa05cc0a30b56028c05d85b9178e052c01380b901f2028c2dc8bc7214a091207cc1c507560eb40c485c501c626ec0a986f51c1502e605c80a30176163c0a58379004e001407c81c507560eb40c485bf1b120404024803a820316fc0c480050202531411f863b03461072080d4c5192617cc080810c81f3163c1178bc7029603e408141018e3a079436140f9804e028c2dc8853001e4ebc8c08049000a03e405180490b1e04a400181008207028c2dc814b02aa009c00281030da200ec029841c82ab144c87282391b9d040e9e7800f214a02e485b81fd014602ec1be858f045e460c24583790b421584a628517020608fc32685bf05720a1a05cc1fd014602ec1be858f045e460c24581550172158428b86370da9055605c814b014616e42de840f03fa02ec1be858f2306122c5e390a506f2009c00281f1296e058416481b10489052e05d837d014607f41169183091645d20a3c80d00a6563a05dc0a30176460a086c10d1d363a9c2268ea4821b043475784351d410436220815c8177028c10f84b709764b540dd81c3028e0e3c013858f03fa043408b82d90916052c11680bb02521e040aa81c1042f00ec00241c18312412c366883e82ab0f8c12280030092040608088c11eb502ee0fe80a3071e122c11684bb021a052c0dd82d9022e12dc0e081c3004e163c2d086f50ac2145c0aa90b701b616f42e3822b081e02ec1228217083909164dd8b7705de2cd20aac4b7070e055425b84bb10a6011c12280490dea001407cc1b1040e03e47414207800a14e41038004848b005c19785cd0b8a3a0c73f91c51cf105561c38245000a095c0c485c502aa39fc9348e8684af20fc368904a848b001401d805303121074368944e847308e47fe8459200108e6221840a845b15c48a6421f8b56028a10bd3af24e1081e5ab8b7f183e2a0a0a3c1472abe028c25b805683e3028c2c785a6829715cc3928d72828f028c2d580a32306163c18685b927ee2f1c9e790a503fa0e4c013800502962ec428e812904ba550c0a381b123b60cfa000c619000106c6187803b008e203c36882070d85051e5d89543061e00140a3803b008e203c3688216828f0c940a386d501b607c20a5c1fd0146163c117918309160c342dc93f7178e42941c980270296145c13e85610ae21684aa1830f000a095c0d881f1066a1b3410bc2071e623c247418f6b2a464322103c2071cfe07947964207840e079473b8e7d19623a12103ce7b1e6e3cac7998613241d07c68ed82868363550c00281b123b6144a0d8c3350d9a180436181e51cfe1104742415d886e3a7a0aacf1f0802)) (q (ReplayFast.packedGroup 6 0x228a03fc2e30552090c6ef4077a466032427b401f8b7e0e12003c07f134201dc4d5801f136a019437a800712ee020c4b2933d138604544e0833f1eea30847a6407780fe268400f829f1369007e00389770b0a02344b2839b003e26ac8ea8b9b00ee19e4a1f407780fe26840038977011a259400f89ab00ee261c1cd91d50ade2fc43988152803f02344b2800712ee01fc4d080972442007c3a68992812f02344b2800712ee261c404947707dd023603f89a1073a01949ca8005000e25dc39089ab060202343fe923f271a0f4c2ad408d80fe26840329395000a001c4bb839d0e4226ac60189c10ad60c041ed87f10dca1a6c1f88c591a9501fe0468005012e26d405889b5000e25dc1e581f900ca0a9c005896505e201fca49899306c604644d54097a3160192046c3a3000e25dc032808d136a1bcc0ae89c0811b001c4bb8065011a270c2e18965022a525c4e0408d800e25dc2c283cb00ca065c43485271356088c4b2400780ca162c00389b5011a001404b89a101e226ac9e789c32616224c4e040f1812e26840468005000e26d4032858b26160c8c4e0409780ca001c0b089b4811b019400389b5011a05844d0408d80ca4c944d58007136a304c4e181c512ca15bc1d4858b2616025c4e0400781f626840328007000a03c460f89ab12ca0e0c05840078492047c07d89a1077e01942c59325000e26ac4b2836305fe1aec5f9872303ee20044018191011a1d94117834d07ae0b344c9424981f626849e789ab01e2092207dc06501f600149ca89650ade4c944d5827b023e2fcc400873320922e6c0a98cbc84f703ec124c027000903ee03280fb12ca205c61389ab138241b44e182f71106261a07dc0fb06ce26ac3cb80b081f715bc60f83bf0736208c03286fb187a20b441c85e502a2270434d958f023e1604318827b0c8218442fe40f180ca307c191896510d227042b989c3098a03c41ba82b325dd03c62b980fb230603c4a639180809f013c0a041d5858e386201ec05f007a018205ec29d055e465a045c5e3049100f617e80bd007a2094182811f00ca071404580cd000a07c440887310ffa03dc96980e4817b429417e81c5011602f418281d4817b088401e8825040a160417e81c5011615bc1828c95017a20040c7873318b60dfa104c209112605da01ec305007a008a1bfd425000900f600a81c5060a00f4032949703e10cfe19f806506fe0e9402cc33500b205321bfc33f00ca0dfc1d2c55f0dea564a1bfd291067f431c032863325610c5618a94e50b710a7e14f806485bf13a49554083875601940e289770b861bd41f080831355045e08b805c82670a0c16f412982660cfc142837f245a0e941e486d1050604a21e4c13306fe406c1218fea874b3f0c1218fb6825313f436781291f010dfe099833f050a48b427e8f9905063eb47e390290d9e3e043688001204d0cfe1bf833f04860aa47e8437fa0163f941378ffa82670b9409a846f050a123c1418133078e1e141d242e5891e02a414942778266127c13b429385260dfc17282c71fa10a4e7f2902105263fea1e3cf4704fa3d521e2cfc71f6e029c6ed43c1a19a55ca1dcc28306f20dd416f849706f90ede72c8e551cca000473343a78cf240ac802827d1fd90e967f28f991ff639a46f98fac873f1014677429586f6371c7a182951ea10dee1bd80a705923cfa1cccf311b7e029c795423d8c3208f21cbc3971fae37841648fca872f0e5c05382951fe10e5e6f5827d1be90e4e2d08742872355a481e438f847620ca090c12123de0e2e1c5838f058e0b546fe438f9be2095c7fd438b9c0240841648ffe8713373c7a682951eb50e1e7019003052a3faa184c3091bfa379c1838e0086130c247f282571fd10c2618480a720410e161c28df11bfa09f46f34385870a3f941648fd0870b029c14a8ffa85cb0dfc7f442d39b8e0b1c6e1429f8dea4e0214cc5450a8e48720f0d2b7049a05020dfc12f03c106e618e85a106420b4a0d7c299035e3d141378f52835f0b9415c8f3e82f74e0402e8797029d052e07b80e4824f20440bd411782b207c201ac14b006a00fa045c03d011606bc093408ba9360bb4522403d977e01941c28127022e1d6c136947b173206fc0dc829f0056022c367803c870b2efc179806486ff0c1c13e8ffe84170c1402f819500c105fe06c888a82e730c42504143a44a086209dc13b02e6082ca4b817e827700540a18215027607c45fc80650e620c1482292c3034d050e0a1801485333d3c7a082931ebd062e14c83d320d6062a1bec375239d0dee6e1827d1b810dc624782e086df00bc17c80cd02d106be9cd81ae86db001c08f41eb851e0a443f681ea86d344647b24325864a06321a9c2fb214a0d4c1798b2c86ab0bcc5284353a31642941a980cd05f60bcc091435385e60be4110434983ca001218fc049082609342de821e847b08f41a491b685a73d1418f8f6a859f0d4c16982cf1da50d4e71882d11c690d3e6df8f3103ba3ad21a5c573000e4c2408f433f9fea09f47ed43379b9e3d341738f68865f08ec371432b91fe4c22194cbd709b9068e7b881a31d810c5e18b8f531ed609f47a2432186420b941838f5c86433d0c0c08f40863f090c7af431d9eea3d341838f7a862f0c5c16383071e7d0c5e7a882931e850c56ac584b70b690c462b88bc484ab095475e430d818a) (q (ReplayFast.packedGroup 6 0x29400d8ccb00f60bdc0b4407b805e007403280a50036332c2b781b302be41bc3f887f9208a1c440b1822480d30354106402f803a019402780cd27120e541bc856f005e06b4034816c805f0074032856f27120de41ca80cd009e00bc0e4820500d3195c0d48e36805f49ec9c48379079e0334017404d8fe241143b1822506a203a43598605009a085a017c04f17e61604400880520921d04837816b0126063c0178224804700140118099003a0194066801b014a4d6c457885f003e0a4402880ed2292146c93d82a50241008e04c80cd0475007e00d801d00ca0294147401b803e0014058802300360a04141801f0c46013c00e806500d20ebc43c817f07ca42dc06d823b0b7e01ec059406980d20274047406980be008c00e80650416017440880690e61017e027805e813b027405840b384820372058c0230131027600d828107ca1b441c84077846a17b415a929c8047008c97b8023003609b400e80650dee05ec139814e8047006c1368023029e006c14080770046006c13682810506007c02e86f71e7a373c10881db063200a2011c0230cc6017400d8283293600ec0a8838e8047001400fc09d0046006c141863d0fda18ec00e806526b60074032809b0fce08ec00f409d8036188c027801d00ca026404e86d10d9e4d6c42f863b028a01ec0e890b7079e4e241bb83790d3202c4025835b0ce902c600d801d00ca188c42f807b216e0a0c199409d87ca0262049c04f02d605b40d0820480ef007403283b502fd006e00e806500360274142809300ee18ec0588099075a08e40bf80a9014a0f949129085263a1b441c095690ce60afc09d8135025e485c264921f09e102c600e8065009e02f41fc805d29361bdc8ac8319100202c43cb933f034d02c637b94a702f60bac0bb407780ee0f9405880b307a6053a059c01b016201dc31b863b0232053c146813323be066a058c09907ca01de00e80650036024c052863d050a1b4403b80b10dee21e44728391047616fc60c8005016604a400a80cb1f5a0b4481240b18cc61bda03bc6cf00ee1bdc1e6903e80ef006c00e8065014a001400d82850d9e1b4400e8065014a044c02e8077041602c40a18149106605440ac8335031d052600e80650416013c33c81028287195c1568c2a8163234c7634077809e007403281ad02ea01dc10580b08227013c03790b3066a216c09d40dd9b6e3b740f38ef281a3013c83787f1208a0bdc12d819e8163007403288bb248900a602781a70f9e037200dc0b10052007403282870036034415d833281a350b4a10864906e60262058c029050e006c31e80b10576053a058c01d0dee01940a081370922431c1c44029803616fc00e806507ca0a1c00d804f019a0aec129949b0c7a1b3c0a081370dfa12440ab8495000a05340a481450a420204068401b850e00a41f2801b04761b3c7c0814d016218f493d8829218e0f1403b83431ba63eb40538fa280ef05b4176821880531bdc197801b8bee013c00e80650c6e18f41dd8253218e044ca4d80cd24da0f9400280d90d9e1b4409d814d00ee199400d8029010210bc068c24101a236bc13e8db4822718f408986f7066d044e31e81530776050c089848f0dee0e22089c01d00ca026c002805d110a0b8409180dd0296044a0a1c63d092e12441c2837b0cbe050a0a9c01d00ca0ed406c82c5017a02620a1c23b01ca212c84683d30131046636094aa81e3013c0784117833a08240d940fb803a360403240f1834e1bcc56740d5803a019417b816d01931ca414d80368133003404c8005009e0e7402f872100c1003e3f5800f2465026600e8065014a0354064801d0dee0264032809b0fb61fb42df823b1c06400c164902881ab0a1c064c6f701320324147801d0dee019404d863d01aa16fc11d814f218e0e1c084837081ab0074032809b1852053a064c01d00ca026c05182810069028e00e806509721fb42df823b218e0e1a04cc01d00ca026c37b85bf0476053c05282a12052380c13880990c7a1e4204cc257014e40c47f5863b01324392027c01d01a9012600e8206807b012402740118022003c0218268805f03a41d081f705fe450435d8bf3227e2004131833d20920b748378220803b00741b78004803b00bc00e811b0146047c0e980c903e203ec17980f1007a073443481ad0eb6086201ec0c9022e07c407d8e7b06ca00f207dc0c90236028c08f81f100ba065c2c183cb0a4d032600e811b0146047c0e9866301920be417981b5267a050a064c0a303a6071433181cb048207c40d683651d69028e051805f005e0324078c0f1079a045c02e83df075a0e3a078c663005d0326017801d03a6032402e8117046604ea064d333003a074c1d780c90c3621e405940c98d6603241b083df079e0862064d351042902c6143828f00a24e5a040c081069e076c0ec40978bf6091a041d29f0106137c4b0408385f64a7c1aa405b804606dc02d817d098a51b4acb91750ae21c5424380570a320804015826b0e4e41ea02dc023248246ec04f81b700b610a42c681d306762f7c1ab86c718e20a649848275274a09fc14193bf05161bd436a848f00160634275830f08ee0e0432685bf054e023404b8f331e8a020c7854097860e022e7958f0306d61ebc045408d9e863cc47848083a52e08da005c00b068d008e04184290045020e1e683df06ee) (ReplayFast.packedGroup 6 0x3b1205cc88501a6029409c81e91a620bd44ca4027804e1b447a6406380c64792013cf490172193c06680a5004e16fc018802f800e0bec01740b98c7618dc0778283050a02bc0558095013e13f406c80650d9e02e47dc8fb11f3a33dc344823d07823b5206cc0cd0c7602bc05286d30d7e0a8406c9323068d03662478f3e817303bc04e84fd00ca1b3c01a80a1005608040a184cb047e0b6c2478f931f3e00047e940af8156029427e808f015e02e414282830d9e1b4400d8fdf1f663c1c7d080011fb902e604e8069015604f2057c0ab014a006c055809d00d200a4047813d050a3c1c2f78f61073e1b44a0c40979f663f041838fbe80a702e41538de880a3036c06e84c5013a0594623826b00ae01ac07c402f958629cc081883302e613ca014c0b3005202c4029802f007e07a408a8c47027900be058808f0b7e0364014854d0166045408c85f10d9e196c08b91710c9206ac0db802f00a20aec19280af113500be04786cf022e06ac01481e9022a027405880b30a96043c017820f0282386c003402f811e1b3c08b81ab005207a408a809d0a3a01f42df8179076208e400385f10cb6173c92d83270aaa386a014c08f005e1b4405981f5012e02c4014813c815f0e341ec402f805e07b419a402f83ea07bc0d581912536490405880b3012e02942b1808f0c9e046427e80d90b7e0a9ca7b802f050617c492d82850d9e196c2e78327013e03a405b889b0616222c0578871072a04ac09ac369000d04ae09a82ab1c3a3d74784812b115504d609a8145959e54bc10e413589b6135c45f8ea31d2e0004747402f816602c40fa8097027a07d40f780b3012e11c428d86d5005e4eb2029c053219d003647c84c503d204d2005c00b0019050e1c9800c827b06e4006413b8696003209cc32b001904de18f800c826b0c440064131a49e0032093c1850019049610f800c810f021c0064123a2860032090c155001904664a0800c81f303e4006406d80da003208bc28b0019045615b800c82274e14006410f852e0032086d3090019042e440800c816b02d40064103822a003207ec10f001901d603a800c81f7206400640f1913a0032076c5a3001903965d8800c81bb203400640dbab1e003206cd15b00190356977800c81a74dfc00640d1a6060032067d34b001903368c5800c8193460400640c78fd2003205ec339001902ce8ba800c816343fc00640a38cc2003204ec5870019026e2c4800c813315c40064093896e0032048c6f50019023e2d4800c80f7169c00640698b4a0032032c5a1001901862cf800c80bf15cc006405d80ba3d3c13e8f4080bb0aa41218f3e809f3d3c0c08f52809b0aa41638f5e809309e400640378976003201ac48723a100be2f885f90da900a618a800c8047207401193ff1b71008e0f181dd1ce9008624788d8803f3cc475a85031e59007686691dc80370bbc0034015ab16003600a800d244a008200ac0e5001a008400e80650052017433195050036007c03083230029006e00e8065001a0084014805d01b2368c331804f003e074c00d810b216630b42a2802304ca017c10a8195271e20143a0851f0fa2428c93680e907f60b3a014c05f00360084153801d0052064c174402980be007c40886270e61003600682eb077e026400d8021003e074c027801d00ca00a4078816f044d00a604c94a90041008e010801d00ca008c01483db013200bc1ce83b501b20bc4072907d185a42ec32785631a8500a6011801b0042007c0e9801d00ca00d401481b3022e065c01787cf02de048a014c0350046007c00e8065021a0f2c0148731208a1ff45e9938f024900a601a801d00ca198c02e810d0046006c00f8029032e049a014c01b003e20440144035837a008e00d8021003e013c0e481a7112621a456781ad0046526c0cf4023809e007400d8021003e074c03283bf2a0a089a00dc0210036007403282511996008c06080d9026a01741168c2a804700841d885da804308ec01b9447079e40f401b801d00ca008ca238109004200dc9c49446804300dc1e7801d00ca043400f81d3009e0de41d7813f027a5044010945f038e45b2011d447006e0f3c00e8065021a16fc084801f03a6006c25c802310f200d409d837706f20df498790af009204d41c5404989261224333801d00ca12e402b80f5006e042400d804f071a04dc0d8827f05ca45949a681910f0a040a01ad389006d008ea23927b006d007e002801d00ca026c00e801f003601940a780c70131007e011801d00ca0014066823b0b7e0ebc1228bef1c520e0400f8167006a00740328139000900d600d801d00ca10441848293012219c413b8754803f007403283af01fa09146d18d6b206a033c00f889b01f5007e1d7801d00ca4e245f7936d048a033400d801d00ca029400f81eb0522428c09881cf04c1008e00d801d00ca008c002804d0dee524402480a5051e0a440518034809b017400e8065077a033400e8065021a013c02680d3231205aa026c56f003a0194066810d01ca1c4c0b4402f80ba15bc1d4801b0dee3dec0e0867d1c6d008e0118005005e0264066803781ca0bb40b4402f803a019402e804f005e00dc0cf80c901a205aa01bc05d005e01a400e806500f600dc04d802f036606840bb82ff07860074032801b014a0a3c131829102be0134837407b80ba00bc034801d00ca)))) (q (q (ReplayFast.packedGroup 6 0x4ec0e9863b0d9a0a1414181a31d66019c04d87e725d603440208039031a528470b402b823e00ac01ac6d7245a0312018c31720ae1b62015c0ab06be07bc3e587e7062e187c364919b25f200aa017c0491b923dac1648f52805b01b402288532b4e3e3a00bc02d009a005a016c04f1ea1009e10980e101910096089811e8043121c01240179ed60ae47ae40018136000401b80a303c1000601b803f011e04540008017027e050401a809d0d9e14842aa814c800300040978037004e023c001803f023602f4142805f0212041c15882c315c622dc54a82e91489000601b808f004e00fc010802d006a0a1436884fd1ca20a0c3678e6b1cae39b40008e5a804f00dc047805b000a0b640658047007e008436886cf005e0a14783802700620eda017c03700b60014023802f028206fc096405b806e0294118802e808f090c1718dc10486008471f80a5000a032c013c037011e04bc001803f050a009c1618785161500fe09e80bc804300dc01f80212a5500fe01f804701d2042c92d86850251014e01b808e808f00dc0108f5c807f03a4017402181d200dc09f803f00420294002804703ca00dc7974047806e3a02010c03701d200fc010804706423f62023c03701d200fc01083071ebd0086010803700b900fe0748037007e011c02e8021808a054405280370c4248b4142809d0042044c31d81870312558c07381ff06064184290823f064e016c35986cf0d9a192c1dd812904960cc42b18105023a0e540a340478302090c7a2403f814a001401f824303ca39f201fc2431e5500c601b813f0062060412180a5000a00fc1418ea103ca3ed201fc0a5000a01c401b804505063ed40d78d211a3e077c3f6809b1dca044c0234031806e00bc0528071000a0a0c0d787ed0136044c01f8031008a025c0ef8c1d008a06bc02983071aba011c7774053808a346477080478a2a039c332809900c500fe0f2809680633a741838eaa805f00dc09f402d9cba39841378e62804f00dc0134021804203b2015c3a720063fac13e9028805332441638c86804b050c03d401d87e64412005c07d09220072004c5bf050a222a001c02b007e18e40048003062e1b3c005830c8037148c3678316800700fc037802b10a6002400d80610c724be40018025015a004c1f987f503fa122c0a184d109ee1b4418b4025800600ac01f88530036018497c864f004a17c436882290cb603d4323850d0285009601f80090c720c5a001c02b007e024400188530b7e00c494d85bf0c9e00ba001c03f001218e40018283062d000e00d803f00de218401580ad008e16fc004825f0026009444586cf24b60dd4001835927d1002600d8065005600fc31c822b0c9e015c20c80eb001200a407a83c0805301cc8ed8100803700fc31c80b100361b3c09e401b807e02c431c813d0056006c01f807700e608ac0758029015a011c783802d23b64ebc2df80270c7217c4368925b0506196c96386170c7e19241ba8133026a1e4c0298bd70d3e2c6a029c0531f7d01de01f863900ed00fe01585bf029a4bec03c803f0d9e1b4492d814d25f6005c013810f007e026c058853700be00a447f85e901ce062412985dc80f3053497d822b00ae01941cc829500f20f040f98005010203ca03ccc811742029c648404985a6095c16a8f50805700dc043802b013601fc05e813d022a1b3c290803480570244115808700fe55cc05e813d0be200ac084805a805708ac05e93fd243e03a42df80cf00fe026c02495730052001404585630a3601f40c880c30c9e06fc0a0802b29ee062436a82851116035c1ca807910e20ca40a2408ba14a4ff4078408780fe01de03b81ae80ff00f48f74077a4b6048a031c5610e4e04c4241817080570ec496392bd0055016e32d91eb0aed014e807900d1f52186403b4051813a02643144017872e01fc1cb80171bc609bc6f64035a45a069409f4027813202c200bc39705820b9c7e6400d801202ac04f81210822157c0f48050801302bc00680090156025404f809d014a074c02982a70062009c02b8035090e02840158201219a14640f78425061e094402d801700c60c1c75e8f0b049e1d2c3b58f33068a0daa031c3410119016e7958f451d6e005c1a2808a806b002401a4027815e0024055806506390036055809f004e0032029c0a500a6016c03a800680b7029402980e300b60e341a3405b813a02ac04a809f113600ac0ff84cd0176121c0a1831c80a702ac048831c806b02ac18b40278156025404e84c5026207a4135805723220804315812480431b4406e400b8a46542c36785470219002601380cd05060a1405780a500123cb478b8f01091e124401083471e6e014c71e4009850602bc00482cb004200d478d800b002d00d63678f5a801713f435983430c32099c3ab87b30d7a1a2404386d11ead0026013863b0c6e03bc0668283050a02bc0558095013e027427e800900ca1b3c3688035002e028401582010286132c11f800b05b6123c78d8f0500023d5a005c0a50c76132c11f82a3050602ac02d800b00c60d0c5b1808385f6001a031d0d91e35002e3278283050a02ac02d80a503a603a49e480bf07b203042df800b057a097418780830d12018c78f8c1b1dfd002605c8027019a02bc7ad84910012393a05cc8b3015d00260868283050a13f49f580b90a363c547948f750012) (ReplayFast.packedGroup 5 0x47c0c1810314e5008e000800726662cb499e802880430f2c01080fd00450086000800726662cb40108a73002e0014012906d00530fc45b140238002005c00280cb00ae001c02a9333165a008453983b303f6134c05a80d500622d8c6e3819510a63aea010c00109a6005c00280070406056c010809300aa032c6e380291d050086000809b002e0f2c002811517f200cc3988c0f023d005e000800700ea29cc0118ac319ea4ccc5808b2d002e040c08f933d01ee2d8a00bc001000e008c561807514e62dfca4b8b4d079616141d4856f002e0644a2591af0e7a054482480210dca1a6c194402380020d4c003401f8132015c8a6400f8c360222006c099219a0392000c001006e003484b80a90001003601b80010136028c01e90d7001a1184063812302124572006c037007a026c05190d70bea4ac41484009801a007c011800f0012001200fc00f003e00140068f3d03be3dd2011cf3d03ae3a32007c0ff03e60012006c0351de2024c77b800d1df200d47788c6d18de0c1c16382571dce3bac09b8db8801b00d4778800f08de30647738ef704fa3bac011800d2459003e01a8ef1012636e46368c6f1dee029c1648ee71dd643940078099107900d6256808e804700dc77b802311be011473a83491dbd008e77b8db9014e095c7738ef925c6008c00240318096070c0c58d5a8027004c0218126805703340028001003a0c5c1418285023e0b64015835d00621b3c3668fe71f363f247fe8faf205a010446a403186760d747748ee31db63b2c76886cd008246a462b8ef48057000408f82d9062e0a0c14281cb00563ba47718ecb1da209642f780310ea6431494582371c1e0a9ca604031800230e462682cb180100ae000811f032e066455c82fb062500a6a2891da80434ac402c401f83d2002200bc1f3001302ac004841900e600343f680eb0fd60d7c2e485bd01361b540f780450e920b7c00b86b1013200840514017865a0a22004c009002e1b3c052801e802f029400b801f8a460c3200bc0090006026c02b80a503a60c5c00b80850822431c20988f90bfe047c1b681a304aa3acc01487cb03de007c19d806b22ca4bac06f8489007207547b64009811e024c018800901360344126831706be1b5a004c08f00a6026c03d8c19006248b408f813b0056074c06286cd0c760a1414183b90346007c759831b00124fac1ad91eb0d2a506c19880e312520f1c8804009806248b4029811f050a3acc00f81a306360a0c60c813b0056074c05b81bb10da44040048929078d00ae029802b0063003408684190e3100ae0f7811f015600d41af8031023e00ac055803506be007c0f7833b013e)) (q (ReplayFast.packedGroup 3 0x28c01592e322ca12247b64013801600340038029000a009416c80551b8d003600080070052015c0fd80d30166007c028800d090e1b3c017400b813600040038029003a005407d807b00d2002c00988df015a01bc00d400b8136001c00a80690052001402a80fb00ae07ec01d82951b7e002c079401d80620054003800100520014012805505b200740198ace806300540038029004a0b5c0028031003b001c00080550436065c6e3801d1d7500c60008007004a00a400282d700aa00c4019c02d1b8d00c606680231585001e0008006801b003490440138022004a014c0cd00e9008e0008082804300040108b7f0046) (q (ReplayFast.packedGroup 2 0x2d340108ac3214a00245964001800e0334001800105f629ca000c001019a00240118017165a00142b783a9214a2b0c1e58021169a0564a4b958d0222051c5bf811f0d361acc007400985e6001a001c015000e026c0008029000a002c0fd8057001a009416c8013002202b4016801900e601bc01380090006) (ReplayFast.packedGroup 0 0x33401180010132017c5bf8a73292e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32941 : (runProg 6 (evenMask 217) (s32941,get4 s32941 0) p32941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h63 h64 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s32941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R Z7786 u64 64),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4982 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u38 38),Z6120,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z141,Z4194,Z141,Z141⟩,⟨(R u84 Z1019 84),Z5152,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2852 56),(R (R Z7194 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z332,Z4486,Z332,Z332⟩,⟨(R u93 Z1281 93),(R (R Z5455 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z6504 u92 92),Z2197,Z2197⟩,⟨Z3321,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z503,Z4801,Z503,Z503⟩,⟨(R u93 Z1490 93),(R (R Z5719 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6656,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3620,(R (R Z7481 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4008,(R Z7818 u108 108),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R (R Z5024 u38 38) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1788 u39 39),Z6164,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,Z4314,Z182,Z182⟩,⟨(R u93 Z1083 93),Z5225,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2024 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 Z2964 62),Z7251,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z357,(R (R Z4556 u38 38) u102 102),Z357,Z357⟩,⟨Z1328,Z5521,Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6548,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3373,(R (R Z7418 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z531,(R (R Z4829 u38 38) u102 102),Z531,Z531⟩,⟨(R u29 Z1506 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,(R (R Z6716 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3699,Z7589,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4075,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5091,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,Z6216,Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨(R Z1143 u88 88),Z5258,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6382,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4656,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1368,Z5566,Z1368,Z1368⟩,⟨(R u45 Z2302 45),Z6580,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3465,(R (R Z7445 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z556,(R (R Z4869 u38 38) u102 102),Z556,Z556⟩,⟨(R u29 Z1564 29),Z6020,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3762,(R Z7706 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,(R (R Z5118 u38 38) u102 102),Z934,Z934⟩,⟨Z1848,Z6272,Z1848,Z1848⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7138 u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4428,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1197 u88 88),Z5421,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,(R Z6422 u108 108),Z2158,Z2158⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7354,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z477,Z4757,Z477,Z477⟩,⟨Z1412,Z5638,Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6612,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3566,(R (R Z7463 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z579,Z4932,Z579,Z579⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6074 u108 108),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2525 49),Z6840,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3850,(R Z7747 u64 64),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3922,(R Z7797 u108 108),(R u1 Z12 1)⟩,⟨(R Z695 u16 16),(R (R Z4993 u38 38) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1753,Z6132,Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4206,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),Z5172,(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨(R u103 Z2006 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2895 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4516,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),(R (R Z5464 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z6516 u92 92),Z2209,Z2209⟩,⟨Z3327,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z508,Z4806,Z508,Z508⟩,⟨(R u93 Z1494 93),Z5738,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6666,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3641,(R (R Z7486 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4016 u38 38) u102 102),(R (R Z7826 u64 64) u108 108),(R u65 Z32 65)⟩,⟨Z768,Z5059,Z768,Z768⟩,⟨Z1800,Z6180,Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z6952 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4321,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1099 24),Z5230,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2028 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2976 124),(R Z7265 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4568,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1350,Z5526,Z1350,Z1350⟩,⟨Z2243,Z6556,Z2243,Z2243⟩,⟨Z3417,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z541,Z4839,Z541,Z541⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5988 u92 92),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6749 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3718,(R Z7605 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z905 u20 20),Z5096,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1830,Z6228,Z1830,Z1830⟩,⟨(R u113 Z2714 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z264,Z4378,Z264,Z264⟩,⟨(R Z1147 u88 88),Z5263,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z6392,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3051 u127 127),(R Z7309 u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,(R (R Z5589 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6588,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,(R (R Z7450 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z560,Z4906,Z560,Z560⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6034,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3769,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z959 u20 20),Z5127,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1856,Z6284,Z1856,Z1856⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7153 u108 108),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z300,Z4442,Z300,Z300⟩,⟨(R u24 Z1203 24),Z5426,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2172,Z6430,Z2172,Z2172⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7363 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z488,Z4763,Z488,Z488⟩,⟨Z1425,Z5658,Z1425,Z1425⟩,⟨(R u45 Z2333 45),Z6620,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3582,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3582,Z3582⟩⟩,⟨⟨Z593,Z4955,Z593,Z593⟩,⟨Z1659,Z6086,Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R Z6847 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3857,Z7754,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R (R Z7802 u64 64) u108 108),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),(R (R Z5003 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1760 u102 102),(R Z6144 u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2586 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z172,Z4212,Z172,Z172⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z5210,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u103 Z2010 103),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2928 113),Z7217,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,(R (R Z4520 u38 38) u102 102),Z343,Z343⟩,⟨Z1309,Z5488,Z1309,Z1309⟩,⟨Z2215,(R Z6528 u92 92),Z2215,Z2215⟩,⟨Z3337,(R (R Z7408 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z512,Z4816,Z512,Z512⟩,⟨(R u93 Z1498 93),(R (R Z5796 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6676,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3647,(R (R Z7521 u64 64) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R Z7836 u64 64),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),Z5063,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,Z6194,Z1818,Z1818⟩,⟨Z2628,Z7055,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4327,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1111 24),(R (R Z5238 u38 38) u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2048,(R Z6358 u92 92),Z2048,Z2048⟩,⟨(R Z2997 u126 126),(R (R Z7277 u64 64) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z383,(R (R Z4599 u38 38) u102 102),Z383,Z383⟩,⟨(R Z1355 u92 92),Z5536,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2249,Z6564,Z2249,Z2249⟩,⟨Z3451,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z545,Z4844,Z545,Z545⟩,⟨(R u93 Z1531 93),Z5996,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6770,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3733,(R Z7688 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4087 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z920 84),Z5104,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1834,Z6242,Z1834,Z1834⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7088 u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z276,Z4384,Z276,Z276⟩,⟨(R u24 Z1155 24),(R (R Z5279 u38 38) u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2133,(R Z6400 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3089 124),(R Z7325 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨Z1386,(R (R Z5608 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z564,Z4910,Z564,Z564⟩,⟨(R u93 Z1582 93),Z6046,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R Z6805 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3793,Z7736,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z969 84),Z5138,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1865 u108 108),(R (R Z6294 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2832 103),(R Z7171 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z314,Z4450,Z314,Z314⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5436,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2183 u108 108),Z6440,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7376 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z495,Z4772,Z495,Z495⟩,⟨(R u29 Z1469 29),(R (R Z5675 u38 38) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R Z6636 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3595,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4961,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6851,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3873,(R Z7769 u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,Z7808,(R u65 Z24 65)⟩,⟨Z722,(R (R Z5012 u38 38) u102 102),Z722,Z722⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4226,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),Z5217,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2942,(R Z7240 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z347,Z4528,Z347,Z347⟩,⟨Z1321,(R (R Z5512 u38 38) u102 102),Z1321,Z1321⟩,⟨Z2232,Z6540,Z2232,Z2232⟩,⟨Z3355,(R (R Z7413 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z522,Z4821,Z522,Z522⟩,⟨(R u29 Z1502 29),Z5954,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6694,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3656,(R Z7547 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5068,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,Z6202,Z1822,Z1822⟩,⟨(R u124 Z2668 124),(R (R Z7068 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4334 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z5247,Z1139,Z1139⟩,⟨(R u103 Z2063 103),Z6368,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u63 Z3016 63),(R (R Z7298 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4604 u38 38) u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1359 u92 92),Z5546,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2257,Z6572,Z2257,Z2257⟩,⟨Z3458,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z550,Z4854,Z550,Z550⟩,⟨(R u29 Z1554 29),Z6010,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),(R Z6778 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3756,(R Z7695 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4099,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z924 84),Z5109,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1838,Z6262,Z1838,Z1838⟩,⟨(R u62 Z2752 62),(R Z7120 u92 92),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z287,Z4398,Z287,Z287⟩,⟨Z1193,Z5298,Z1193,Z1193⟩,⟨Z2151,Z6414,Z2151,Z2151⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7345 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z471,Z4753,Z471,Z471⟩,⟨(R Z1408 u92 92),(R (R Z5619 u38 38) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6604 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3505,(R (R Z7459 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z569,Z4923,Z569,Z569⟩,⟨(R Z1604 u127 127),Z6062,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2521 113),(R Z6831 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3830,Z7742,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4156 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,Z5143,Z979,Z979⟩,⟨(R Z1869 u108 108),(R (R (R Z6305 u16 16) u80 80) u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7189 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z328,Z4471,Z328,Z328⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5447,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2187,(R Z6496 u92 92),Z2187,Z2187⟩,⟨Z3317,(R Z7387 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z499,Z4777,Z499,Z499⟩,⟨(R u93 Z1486 93),Z5710,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z6648 u108 108),Z2382,Z2382⟩,⟨Z3615,(R (R Z7477 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4970 u38 38) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6862 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3878,(R Z7776 u108 108),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z7790 u64 64),(R u1 Z5 1)⟩,⟨Z671,Z4984,Z671,Z671⟩,⟨Z1736,(R Z6126 u92 92),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z6877 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z159,Z4198,Z159,Z159⟩,⟨(R u84 Z1025 84),(R (R Z5158 u38 38) u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6312 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4487,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),Z5457,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R (R Z6506 u92 92) u108 108),Z2198,Z2198⟩,⟨Z3323,(R (R Z7401 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z504,Z4802,Z504,Z504⟩,⟨(R u93 Z1491 93),(R (R Z5720 u38 38) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6658,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3633,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4013 u38 38) u102 102),(R (R Z7822 u64 64) u108 108),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z5037,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1789,(R (R Z6174 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4316,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1088 93),(R (R Z5226 u38 38) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2025 103),(R (R Z6340 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2965 62),Z7255,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u24 Z359 24),Z4562,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1330,Z5522,Z1330,Z1330⟩,⟨(R Z2239 u108 108),Z6550,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3375,(R (R Z7419 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z534,Z4831,Z534,Z534⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5974,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2482 u108 108),(R Z6730 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3707,Z7592,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,Z6218,Z1827,Z1827⟩,⟨(R u49 Z2688 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z249,Z4370,Z249,Z249⟩,⟨(R Z1144 u88 88),(R (R Z5259 u38 38) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2107,Z6386,Z2107,Z2107⟩,⟨(R u124 Z3033 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5567,Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),Z6582,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3467,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z557,(R (R Z4870 u38 38) u102 102),Z557,Z557⟩,⟨(R u29 Z1565 29),Z6024,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3763,(R Z7707 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z5120,Z936,Z936⟩,⟨Z1850,Z6276,Z1850,Z1850⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7145 u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z297 u102 102),Z4431,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1198 u88 88),(R (R Z5422 u38 38) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R Z6424 u108 108),Z2159,Z2159⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7355 u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z478,Z4758,Z478,Z478⟩,⟨Z1414,(R (R Z5654 u38 38) u102 102),Z1414,Z1414⟩,⟨Z2329,Z6614,Z2329,Z2329⟩,⟨Z3572,(R (R Z7464 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z580,Z4952,Z580,Z580⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z6076 u108 108),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2526 49),(R Z6841 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3852,(R Z7748 u108 108),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3938 u38 38) u102 102),(R Z7798 u108 108),(R u1 Z15 1)⟩,⟨Z696,Z4996,Z696,Z696⟩,⟨Z1754,Z6134,Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R Z6916 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z165 u20 20),Z4207,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5178,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u103 Z2007 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2907 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z340,(R (R Z4517 u38 38) u102 102),Z340,Z340⟩,⟨(R u93 Z1299 93),(R (R Z5474 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R Z6518 u92 92),Z2210,Z2210⟩,⟨Z3328,(R (R Z7405 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z509,Z4813,Z509,Z509⟩,⟨(R u93 Z1495 93),(R (R Z5754 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6668,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3642,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4021,(R (R Z7829 u64 64) u108 108),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),Z5060,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1808 103),Z6184,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R Z7015 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4322,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1102,Z5235,Z1102,Z1102⟩,⟨(R u103 Z2029 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2986 124),Z7266,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4594 u38 38) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1352,Z5527,Z1352,Z1352⟩,⟨Z2244,Z6558,Z2244,Z2244⟩,⟨Z3422,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z542,(R (R Z4840 u38 38) u102 102),Z542,Z542⟩,⟨(R u93 Z1527 93),Z5990,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6763 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3719,(R Z7611 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),Z5097,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1831,(R (R Z6236 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z268,Z4381,Z268,Z268⟩,⟨Z1148,(R (R Z5268 u38 38) u102 102),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6394,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3079 124),(R Z7313 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4738,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5593,Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z6590,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3493,(R (R Z7451 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z561,Z4907,Z561,Z561⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6038,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3771,Z7733,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z960 u20 20),(R (R Z5129 u38 38) u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1857,Z6288,Z1857,Z1857⟩,⟨(R u63 (R u56 Z2792 56) 63),(R Z7155 u108 108),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z302,Z4443,Z302,Z302⟩,⟨(R u24 Z1204 24),Z5432,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2179,Z6432,Z2179,Z2179⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7369 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z489,Z4769,Z489,Z489⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5663 u38 38) u102 102),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6624,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3585,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4957 u38 38) u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6848,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3861,(R Z7762 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,Z7803,(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z5005,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1761 u102 102),Z6146,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2587 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4215,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1042,Z5211,Z1042,Z1042⟩,⟨(R u103 Z2011 103),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2933 113),(R Z7220 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4525,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1310,Z5494,Z1310,Z1310⟩,⟨Z2229,Z6534,Z2229,Z2229⟩,⟨Z3339,(R (R Z7409 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z513,(R (R Z4817 u38 38) u102 102),Z513,Z513⟩,⟨(R u93 Z1499 93),(R (R Z5797 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6680,Z2435,Z2435⟩,⟨Z3649,Z7522,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R (R Z5064 u38 38) u102 102),Z776,Z776⟩,⟨Z1819,Z6196,Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7061 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4330,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨(R u56 Z2049 56),(R Z6360 u92 92),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2999,(R (R Z7293 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z386,(R (R Z4600 u38 38) u102 102),Z386,Z386⟩,⟨(R Z1356 u92 92),Z5537,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2251,(R Z6566 u64 64),Z2251,Z2251⟩,⟨Z3452,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z546,Z4849,Z546,Z546⟩,⟨(R u93 Z1532 93),Z5998,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),Z6771,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3735,(R Z7689 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4088 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z921 84),Z5105,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1835,(R Z6252 u92 92),Z1835,Z1835⟩,⟨(R u62 Z2743 62),(R Z7094 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z281,(R (R Z4385 u38 38) u102 102),Z281,Z281⟩,⟨(R u24 Z1158 24),(R (R Z5280 u38 38) u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2136,(R Z6408 u92 92),Z2136,Z2136⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7328,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z460,(R (R Z4742 u38 38) u102 102),Z460,Z460⟩,⟨Z1402,Z5610,Z1402,Z1402⟩,⟨(R u109 Z2320 109),(R Z6598 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,(R (R Z7455 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z565,Z4911,Z565,Z565⟩,⟨(R u93 Z1590 93),Z6050,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3794,Z7739,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z970 84),(R (R Z5139 u38 38) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1866 u108 108),(R (R Z6296 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7173 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z317,Z4452,Z317,Z317⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5438,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R Z2184 u108 108),Z6444,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7378 u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z496,Z4773,Z496,Z496⟩,⟨(R (R u29 Z1483 29) u61 61),Z5688,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2359 109),(R Z6638 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3596,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4966,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6102,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6855 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3874,Z7770,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R Z7811 u64 64),(R u65 Z25 65)⟩,⟨Z724,Z5014,Z724,Z724⟩,⟨Z1773,Z6156,Z1773,Z1773⟩,⟨(R u49 Z2591 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z178,Z4227,Z178,Z178⟩,⟨(R u93 Z1076 93),Z5222,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),(R (R Z6332 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2946,Z7248,Z2946,Z2946⟩⟩,⟨⟨Z353,Z4531,Z353,Z353⟩,⟨Z1322,Z5514,Z1322,Z1322⟩,⟨Z2235,(R Z6542 u108 108),Z2235,Z2235⟩,⟨Z3357,(R (R Z7414 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z524,Z4826,Z524,Z524⟩,⟨(R u29 Z1503 29),Z5958,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6696,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3665,(R (R Z7551 u64 64) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5088,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1823,(R Z6206 u108 108),Z1823,Z1823⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7069 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4336 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5249 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u103 Z2065 103),(R Z6374 u108 108),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u63 Z3018 63),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4650,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1360,(R (R Z5552 u38 38) u102 102),Z1360,Z1360⟩,⟨Z2260,(R Z6574 u108 108),Z2260,Z2260⟩,⟨Z3460,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z551,(R (R Z4859 u38 38) u102 102),Z551,Z551⟩,⟨(R u29 Z1555 29),Z6012,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3758,(R (R Z7696 u64 64) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,Z5110,Z926,Z926⟩,⟨Z1840,(R Z6266 u108 108),Z1840,Z1840⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7121 u92 92) u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z290,Z4402,Z290,Z290⟩,⟨Z1194,Z5418,Z1194,Z1194⟩,⟨Z2152,Z6416,Z2152,Z2152⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7346 u92 92) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z472,Z4754,Z472,Z472⟩,⟨(R Z1409 u92 92),(R (R Z5620 u38 38) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3506,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z573,Z4924,Z573,Z573⟩,⟨Z1606,Z6064,Z1606,Z1606⟩,⟨Z2522,(R Z6834 u92 92),Z2522,Z2522⟩,⟨Z3842,Z7743,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,(R (R Z5148 u38 38) u102 102),Z980,Z980⟩,⟨(R Z1870 u108 108),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2846 56),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z329,Z4475,Z329,Z329⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5448,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2188 u108 108),(R Z6498 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3318,(R Z7391 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z500,Z4779,Z500,Z500⟩,⟨(R u93 Z1487 93),Z5711,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z6650 u64 64) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3616,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4972,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6863 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3879,(R Z7777 u108 108),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R Z7793 u64 64),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),Z4986,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1737 u38 38),(R Z6128 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2574,(R Z6882 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z162 u20 20),Z4202,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z5159 u38 38) u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1917 109),(R (R Z6313 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7196 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨(R u93 Z1287 93),Z5458,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R (R Z6508 u92 92) u108 108),Z2199,Z2199⟩,⟨Z3324,(R (R Z7402 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z506,Z4803,Z506,Z506⟩,⟨(R u93 Z1492 93),Z5732,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6660,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3635,(R (R Z7484 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u38 38) u102 102),(R Z7823 u108 108),(R u65 Z30 65)⟩,⟨Z750,Z5042,Z750,Z750⟩,⟨(R u103 Z1796 103),(R (R Z6176 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4317,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1091,Z5228,Z1091,Z1091⟩,⟨(R u103 Z2026 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2970 u60 60),(R Z7258 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z360,Z4563,Z360,Z360⟩,⟨Z1341,(R (R Z5523 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6552,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3382,(R (R Z7420 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z536,Z4833,Z536,Z536⟩,⟨(R u29 Z1508 29),Z5976,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6733 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3710,(R Z7596 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R Z5093 u38 38) u102 102),Z883,Z883⟩,⟨Z1828,Z6220,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z258,Z4374,Z258,Z258⟩,⟨(R Z1145 u88 88),Z5261,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),Z6388,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3034 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5572,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,(R (R Z7447 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z558,(R (R Z4871 u38 38) u102 102),Z558,Z558⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6028 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3764,(R Z7708 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4132,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z957 u20 20),Z5121,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1851,Z6278,Z1851,Z1851⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7149,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4434 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1199 u88 88),Z5424,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z6426,Z2170,Z2170⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7356,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4759 u38 38) u102 102),Z483,Z483⟩,⟨Z1416,Z5656,Z1416,Z1416⟩,⟨(R u45 Z2330 45),Z6616,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3575,(R (R Z7465 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z581,Z4953,Z581,Z581⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z6078,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2527 49),Z6842,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3854,(R Z7749 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3974,(R Z7800 u108 108),(R u1 Z18 1)⟩,⟨Z714,Z4997,Z714,Z714⟩,⟨Z1758,Z6138,Z1758,Z1758⟩,⟨(R u49 Z2578 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z166 u20 20),Z4210,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5208,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u103 Z2008 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2921 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4518 u38 38) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1304,(R (R Z5475 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2211,(R Z6520 u92 92),Z2211,Z2211⟩,⟨Z3331,(R (R Z7406 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z510,Z4814,Z510,Z510⟩,⟨(R u93 Z1496 93),(R (R Z5756 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6673,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3644,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4022,(R (R Z7831 u64 64) u108 108),Z35⟩,⟨(R Z772 u80 80),Z5061,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1809 103),(R Z6190 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z7017 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,Z4325,Z189,Z189⟩,⟨(R u24 Z1107 24),Z5236,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2030,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2030,Z2030⟩,⟨(R u124 Z2987 124),(R Z7271 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4595 u38 38) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1353,(R (R Z5533 u38 38) u102 102),Z1353,Z1353⟩,⟨Z2246,Z6560,Z2246,Z2246⟩,⟨Z3427,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z543,Z4842,Z543,Z543⟩,⟨(R u93 Z1528 93),Z5992,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3722,(R Z7613 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4085 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),Z5102,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1832,Z6238,Z1832,Z1832⟩,⟨Z2731,(R (R Z7080 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u38 38),Z4382,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1149 24),Z5270,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2122 109),Z6396,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3080 124),Z7318,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5599 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z562,Z4908,Z562,Z562⟩,⟨(R u93 Z1580 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3773,(R Z7734 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z967 84),Z5131,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1860,(R Z6290 u64 64),Z1860,Z1860⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7156 u108 108),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z305,Z4446,Z305,Z305⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5433,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7370 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z491,Z4770,Z491,Z491⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5673 u38 38) u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2336 45),(R Z6630 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3589,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4959,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6849 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3866,(R Z7765 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,Z7804,(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z5006,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1762,Z6148,Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4219 u38 38) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1044 29),(R (R Z5213 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2012 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2934 113),Z7224,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4526,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1311,Z5509,Z1311,Z1311⟩,⟨Z2230,Z6536,Z2230,Z2230⟩,⟨Z3351,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z518,Z4819,Z518,Z518⟩,⟨Z1500,(R (R Z5802 u38 38) u102 102),Z1500,Z1500⟩,⟨(R Z2456 u64 64),Z6690,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3651,(R Z7530 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5066,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,Z6198,Z1820,Z1820⟩,⟨(R u124 Z2662 124),Z7064,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z207 1),Z4332,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,Z5241,Z1128,Z1128⟩,⟨(R u56 Z2050 56),Z6362,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 Z3011 63),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z392,(R (R Z4602 u38 38) u102 102),Z392,Z392⟩,⟨(R Z1357 u92 92),(R (R Z5542 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2253,(R Z6568 u64 64),Z2253,Z2253⟩,⟨Z3454,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z547,(R (R Z4850 u38 38) u102 102),Z547,Z547⟩,⟨(R u93 Z1534 93),(R Z6004 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),(R Z6772 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3739,(R Z7691 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z922 84),(R (R Z5106 u38 38) u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1836,Z6256,Z1836,Z1836⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7099,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z284,(R (R Z4388 u38 38) u102 102),Z284,Z284⟩,⟨Z1160,Z5292,Z1160,Z1160⟩,⟨Z2146,Z6410,Z2146,Z2146⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7343 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z465,Z4744,Z465,Z465⟩,⟨Z1406,Z5611,Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R Z6600 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R (R Z7456 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z567,(R (R Z4912 u38 38) u102 102),Z567,Z567⟩,⟨(R u93 Z1591 93),(R Z6058 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z6817 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3799,(R Z7740 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4154 u38 38) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z971 84),Z5141,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1867,(R (R Z6298 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u56 Z2841 56),(R Z7187 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z321,Z4469,Z321,Z321⟩,⟨(R u24 Z1215 24),Z5443,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2185 u108 108),(R Z6446 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3309 124),(R Z7380 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z497,Z4774,Z497,Z497⟩,⟨(R u93 Z1484 93),Z5693,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R Z6640 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3613,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4967,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6106,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6856 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3875,Z7771,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,Z7812,(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R (R Z5022 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1786 u39 39),Z6158,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4230,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1077 93),Z5223,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2952 62),Z7249,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z354,Z4532,Z354,Z354⟩,⟨Z1323,Z5515,Z1323,Z1323⟩,⟨(R Z2236 u108 108),(R Z6544 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3359,(R (R Z7415 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z525,Z4827,Z525,Z525⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5962,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6698 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3668,(R Z7578 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,(R Z6208 u108 108),Z1824,Z1824⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4341,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,Z5251,Z1141,Z1141⟩,⟨Z2074,(R Z6376 u108 108),Z2074,Z2074⟩,⟨(R Z3023 u60 60),(R (R Z7301 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4651,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1362,(R (R Z5553 u38 38) u102 102),Z1362,Z1362⟩,⟨(R Z2266 u60 60),(R Z6576 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3462,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z554,Z4861,Z554,Z554⟩,⟨(R u29 Z1556 29),Z6014,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3759,(R (R Z7698 u92 92) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,Z5115,Z927,Z927⟩,⟨Z1845,(R Z6268 u108 108),Z1845,Z1845⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7130 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z294,Z4422,Z294,Z294⟩,⟨(R Z1195 u88 88),Z5419,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z6418,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7348 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z475,Z4755,Z475,Z475⟩,⟨(R Z1410 u92 92),Z5632,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3517,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z574,Z4926,Z574,Z574⟩,⟨(R (R Z1629 u16 16) u64 64),Z6066,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3843,Z7745,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,Z5150,Z988,Z988⟩,⟨Z1871,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1871,Z1871⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7192 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u103 Z330 103),Z4476,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1254,Z5449,Z1254,Z1254⟩,⟨Z2189,(R Z6500 u92 92),Z2189,Z2189⟩,⟨Z3319,(R Z7396 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z501,Z4799,Z501,Z501⟩,⟨(R u93 Z1488 93),Z5712,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6652 u64 64) u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3618,(R (R Z7479 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4974,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1726,Z6116,Z1726,Z1726⟩,⟨(R u113 Z2555 113),(R Z6864 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3880,(R (R Z7781 u64 64) u108 108),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R Z7795 u64 64),(R u1 Z11 1)⟩,⟨(R Z694 u16 16),Z4991,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1752,Z6130,Z1752,Z1752⟩,⟨Z2575,(R (R Z6886 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z163,Z4203,Z163,Z163⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R Z5160 u38 38) u102 102),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨(R u103 Z2004 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7198 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u103 Z335 103),Z4515,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,(R Z6512 u92 92),Z2205,Z2205⟩,⟨Z3325,(R (R Z7403 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z507,(R (R Z4804 u38 38) u102 102),Z507,Z507⟩,⟨(R u93 Z1493 93),Z5733,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6662,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3639,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4015 u38 38) u102 102),(R Z7824 u108 108),(R u65 Z31 65)⟩,⟨Z767,Z5058,Z767,Z767⟩,⟨(R u103 Z1798 103),Z6178,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z4318,Z185,Z185⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨(R u103 Z2027 103),(R (R Z6344 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z2975 124),Z7259,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4564,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1343,Z5525,Z1343,Z1343⟩,⟨Z2241,Z6554,Z2241,Z2241⟩,⟨Z3385,(R (R Z7421 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z539,Z4838,Z539,Z539⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5980,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6737 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3716,(R Z7604 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z904 u20 20),Z5095,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1829,Z6224,Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,Z4377,Z261,Z261⟩,⟨Z1146,Z5262,Z1146,Z1146⟩,⟨(R u109 Z2115 109),Z6390,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3035 124),Z7307,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z5588,Z1376,Z1376⟩,⟨(R u109 Z2314 109),Z6586,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,(R (R Z7448 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z559,Z4884,Z559,Z559⟩,⟨(R u29 Z1567 29),Z6030,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3767,(R (R Z7713 u92 92) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z958 u20 20),Z5122,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1854,Z6280,Z1854,Z1854⟩,⟨Z2787,Z7150,Z2787,Z2787⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4435 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1200,Z5425,Z1200,Z1200⟩,⟨Z2171,Z6428,Z2171,Z2171⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7361 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z486,Z4761,Z486,Z486⟩,⟨Z1419,Z5657,Z1419,Z1419⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6618,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3581,(R (R Z7466 u16 16) u80 80),Z3581,Z3581⟩⟩,⟨⟨Z585,Z4954,Z585,Z585⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z6082,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2528 49),Z6843,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3855,(R (R Z7753 u64 64) u108 108),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R Z7801 u108 108),(R u65 Z19 65)⟩,⟨Z715,Z5002,Z715,Z715⟩,⟨(R Z1759 u102 102),(R Z6142 u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6925 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4211,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),Z5209,(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨(R u103 Z2009 103),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2927 113),Z7205,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4519 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,(R (R Z5476 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2212,(R Z6524 u92 92),Z2212,Z2212⟩,⟨Z3333,(R (R Z7407 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z511,Z4815,Z511,Z511⟩,⟨(R u93 Z1497 93),Z5768,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6674,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3645,(R Z7520 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4026,Z7833,(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z5062,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,(R Z6192 u92 92),Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z4326,Z194,Z194⟩,⟨(R u24 Z1108 24),Z5237,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u56 Z2047 56),Z6350,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2988 124),(R Z7272 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z380,(R (R Z4596 u38 38) u102 102),Z380,Z380⟩,⟨(R Z1354 u92 92),Z5535,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2247,Z6562,Z2247,Z2247⟩,⟨Z3430,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z544,Z4843,Z544,Z544⟩,⟨(R u93 Z1529 93),Z5994,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),Z6769,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3729,(R (R Z7617 u64 64) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4086 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5103,Z908,Z908⟩,⟨Z1833,Z6240,Z1833,Z1833⟩,⟨Z2734,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z275,Z4383,Z275,Z275⟩,⟨(R u24 Z1154 24),(R (R Z5278 u38 38) u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2128 109),(R Z6398 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3083 124),(R Z7319 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z455,Z4740,Z455,Z455⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6594,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3496,(R (R Z7453 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z563,Z4909,Z563,Z563⟩,⟨(R u93 Z1581 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3774,Z7735,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z968 84),Z5133,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1863,(R Z6292 u64 64),Z1863,Z1863⟩,⟨(R u103 Z2829 103),(R (R Z7157 u64 64) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z308,Z4449,Z308,Z308⟩,⟨(R u24 Z1209 24),(R (R Z5434 u38 38) u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2182,Z6436,Z2182,Z2182⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7371,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z492,Z4771,Z492,Z492⟩,⟨(R u29 Z1468 29),(R (R Z5674 u38 38) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6632 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3591,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4960,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6094,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3868,(R Z7767 u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,Z7805,(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z5007,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u102 102),Z6150,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2589 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z176,(R (R Z4220 u38 38) u102 102),Z176,Z176⟩,⟨Z1065,Z5216,Z1065,Z1065⟩,⟨(R u103 Z2013 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2939 113),(R Z7238 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4527,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1317,Z5510,Z1317,Z1317⟩,⟨Z2231,Z6538,Z2231,Z2231⟩,⟨Z3352,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z519,Z4820,Z519,Z519⟩,⟨(R u29 Z1501 29),(R Z5926 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6692,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3652,(R Z7538 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4051,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5067,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,Z6200,Z1821,Z1821⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7067 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4333 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z5242,Z1138,Z1138⟩,⟨(R u103 Z2061 103),Z6366,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u63 Z3012 63),(R (R Z7297 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4603 u38 38) u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨Z2255,Z6570,Z2255,Z2255⟩,⟨Z3456,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z548,Z4852,Z548,Z548⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6774,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3741,(R Z7692 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,Z4095,Z88,Z88⟩,⟨(R u84 Z923 84),Z5108,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7100 u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z285,Z4394,Z285,Z285⟩,⟨Z1167,Z5293,Z1167,Z1167⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7344 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z466,Z4751,Z466,Z466⟩,⟨(R Z1407 u92 92),(R (R Z5618 u38 38) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6602 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3503,(R (R Z7458 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z568,Z4916,Z568,Z568⟩,⟨(R u93 Z1593 93),(R Z6060 u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R Z6830 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3823,(R Z7741 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4155 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z972 84),Z5142,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1868 u108 108),(R (R Z6300 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2843 56),(R (R Z7188 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4470,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5445 u38 38) u102 102),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2186 u108 108),(R Z6494 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7382 u64 64) u108 108),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z498,(R (R Z4775 u38 38) u102 102),Z498,Z498⟩,⟨(R u93 Z1485 93),(R (R Z5708 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6644 u108 108),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3614,(R (R Z7475 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4968,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6108,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3876,(R Z7775 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R Z7816 u64 64),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R (R Z5023 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1787 u39 39),Z6160,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4313,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2963 62),(R Z7250 u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4555 u38 38) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1327,Z5516,Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6546,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3372,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z530,Z4828,Z530,Z530⟩,⟨(R u29 Z1505 29),(R (R Z5969 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R Z6708 u64 64),Z2469,Z2469⟩,⟨Z3670,Z7588,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5090,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,Z6210,Z1825,Z1825⟩,⟨Z2681,(R (R Z7072 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z244,Z4346,Z244,Z244⟩,⟨(R Z1142 u88 88),Z5253,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6378,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3028 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4654,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1363,(R (R Z5554 u38 38) u102 102),Z1363,Z1363⟩,⟨(R u45 Z2297 45),Z6578,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,(R (R Z7444 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z555,Z4862,Z555,Z555⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6018,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3761,(R (R Z7705 u92 92) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4122,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z5117,Z929,Z929⟩,⟨Z1847,Z6270,Z1847,Z1847⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7136 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4426,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1196 u88 88),Z5420,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,Z6420,Z2157,Z2157⟩,⟨(R u62 Z3176 62),(R (R Z7352 u64 64) u92 92),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z476,Z4756,Z476,Z476⟩,⟨(R Z1411 u92 92),Z5633,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),Z6610,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3524,(R (R Z7462 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z575,(R (R Z4928 u38 38) u102 102),Z575,Z575⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z6070,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z6839,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3847,Z7746,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),Z5151,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6309 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7193 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z331,(R (R Z4479 u38 38) u102 102),Z331,Z331⟩,⟨(R u29 Z1255 29),Z5454,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2192,(R Z6502 u92 92),Z2192,Z2192⟩,⟨Z3320,(R (R Z7398 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z502,Z4800,Z502,Z502⟩,⟨(R u93 Z1489 93),(R (R Z5718 u38 38) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6654,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3619,(R (R Z7480 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4981,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1733 u38 38),Z6118,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2556 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3881,Z7782,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32941 ok32941)
