import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s30499 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3440907) (lf 155659) (lf 155659)) (node (lf 7181033515) (lf 116559910174766) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575462789314) (lf 972859992413749262) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1843423)) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 9297942726354516951070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 7674737337554715590692) (lf 114912724082829) (lf 114912724082829)) (lf 16577781959)) (node (node (lf 12147925125) (lf 3219847) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 1135019264605536332) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530437) (lf 129756869099628) (lf 119311307530437) (lf 119311307530437)) (lf 7449944145)) (node (node (lf 352291) (lf 819749701120606252) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 1130534363923857512) (lf 8523341871) (lf 8523341871)) (lf 761883) (lf 1144050110474928310))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 109963377180726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12101532530700077023300) (lf 1044953870336065550) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1925351)) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 7822203208151649861676) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 7674728331454972461094) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726059)) (node (node (lf 84023517546408279781031942) (lf 10603749406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516157) (lf 1130512367516958732) (lf 516157) (lf 516157)) (node (lf 8117540287063797563540) (lf 1044953873959944260) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577896691)) (node (node (lf 15369412773) (lf 954863187500105782) (lf 15369412773) (lf 15369412773)) (node (lf 1441187619047702576) (lf 972868788104249352) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 2056415) (lf 14020088513050675347516))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 1098997066267262996) (lf 119310502109321) (lf 119310502109321)) (lf 7315693605)) (node (node (lf 9961593105863866925062) (lf 3514795) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322573477) (lf 7822239238048180518958) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465229) (lf 1071957878195994672) (lf 5436465229) (lf 5436465229)) (lf 139104127639757)) (node (node (lf 18790662164) (lf 13087801408) (lf 18790662164) (lf 18790662164)) (node (lf 1564843) (lf 1130512369932877872) (lf 1564843) (lf 1564843)) (node (lf 119311441748119) (lf 1098997069622706246) (lf 119311441748119) (lf 119311441748119)) (lf 139104664576181)) (node (node (lf 15503646887) (lf 1144037461594194016) (lf 15503646887) (lf 15503646887)) (node (lf 1630403) (lf 972891877848776712) (lf 1630403) (lf 1630403)) (lf 14832804045) (lf 17114783967))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221931) (lf 16912449614) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302214667) (lf 972886381230080022) (lf 5302214667) (lf 5302214667)) (lf 7449944167)) (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 9298077846437966217268) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 8707908134668730171440) (lf 5704933395) (lf 5704933395)) (lf 8523735119)) (node (node (lf 10551960982613777399830) (lf 15033172035) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 1130537660042870852) (lf 16980123837) (lf 16980123837)) (node (lf 9076770979996205891734) (lf 1108015265201700972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800631)) (node (node (lf 12416491657) (lf 100067101294636) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172896167502018) (lf 972867688861040652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15101321431) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 139649654702126) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 8781397854696597929998) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15101272273)) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 819741998834958366) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301381) (lf 8707800041680603316260) (lf 121510062301381) (lf 121510062301381)) (lf 1908841)) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 9372081008709192351820) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 1062977067757174888) (lf 117112149942421) (lf 117112149942421)) (lf 7315726385)) (node (node (lf 1400995) (lf 107213927071788) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 1108015258624950299) (lf 12953575583) (lf 12953575583)) (lf 778267) (lf 25233899636))) (node (node (node (lf 2483101701) (lf 3522847) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 117659958689846) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125765) (lf 7674521155976508391444) (lf 119310502125765) (lf 119310502125765)) (lf 1990891)) (node (node (lf 11610988677) (lf 3473751) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 7527082324569524437036) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 972891879862042662) (lf 61028197556295) (lf 61028197556295)) (lf 9224444023324234301610)) (node (node (lf 100615985488007) (lf 13087637548) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007677) (lf 1130538755796418572) (lf 1007677) (lf 1007677)) (node (lf 9003002018649834291348) (lf 1108004268743245892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577880243)) (node (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 882806691161735176) (lf 1581247) (lf 1581247)) (lf 1126021967398977738) (lf 16980549869))) (node (node (node (lf 13221798021) (lf 3522863) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 123158724870216) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 972867689532129302) (lf 128107132035209) (lf 128107132035209)) (lf 15906709733)) (node (node (lf 783713206178758790) (lf 3309923) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 864786791201767470) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 7674737344151785357360) (lf 53331750395977) (lf 53331750395977)) (lf 139104127590573)) (node (node (lf 221203) (lf 13691805772) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 1130534360165761072) (lf 2056363) (lf 2056363)) (node (lf 135804250415303) (lf 1071975472529522768) (lf 135804250415303) (lf 135804250415303)) (lf 139104664330421)) (node (node (lf 8486322024707295297670) (lf 100066161770526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9002947931467330224136) (lf 46734412161093) (lf 46734412161093)) (lf 1810637) (lf 140204310388959))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 138552693194836) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 1044953870872936470) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449927751)) (node (node (lf 945853788350218387) (lf 3211639) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11437512784544503578662) (lf 9371900852629469298742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 936856486981271620) (lf 14295916691) (lf 14295916691)) (lf 69826438094895)) (node (node (lf 12819095703) (lf 16913031292) (lf 12819095703) (lf 12819095703)) (node (lf 1548461) (lf 1130531063107223622) (lf 1548461) (lf 1548461)) (node (lf 119311441764553) (lf 9076870070726705397868) (lf 119311441764553) (lf 119311441764553)) (lf 113039213249465437307715638)) (node (node (lf 15637881009) (lf 11543363628) (lf 15637881009) (lf 15637881009)) (node (lf 8412670172895966150788) (lf 9002803818478277361676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 14967038111) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3391763) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 936849887092932622) (lf 40136939708425) (lf 40136939708425)) (lf 827459)) (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 7896125284738862252062) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 1044953871812460580) (lf 130306960629957) (lf 130306960629957)) (lf 15638257865)) (node (node (lf 5838659603) (lf 3359103) (lf 5838659603) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 9372081013107238862932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510599237781) (lf 7674737355146901635140) (lf 121510599237781) (lf 121510599237781)) (lf 1657385143260479536)) (node (node (lf 55528894341157) (lf 1144021519279570988) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 1130538762373087342) (lf 17114325175) (lf 17114325175)) (lf 614427) (lf 1040507))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 109964048269376) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 972874286467776532) (lf 128107132035271) (lf 128107132035271)) (lf 1990819)) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 9298077842039919706156) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197523471) (lf 1071975469710950438) (lf 61028197523471) (lf 61028197523471)) (lf 8389501029)) (node (node (lf 819742003734659206) (lf 12080930868) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007679) (lf 1130531059885998102) (lf 1007679) (lf 1007679)) (node (lf 65426780905495) (lf 972891882009526342) (lf 65426780905495) (lf 65426780905495)) (lf 7852679253)) (node (node (lf 10846928735012479320070) (lf 1135019269370642508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953526449) (lf 7305793433487435923464) (lf 12953526449) (lf 12953526449)) (lf 8389402717) (lf 9335178535360133824700))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 116561923440716) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 7674638250666331865110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443613413)) (node (node (lf 95668115988614) (lf 3457387) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 9298077843139431333934) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 8707800048277673082928) (lf 123709085556937) (lf 123709085556937)) (lf 1135037413930598572)) (node (node (lf 1810581) (lf 14228414548) (lf 1810581) (lf 1810581)) (node (lf 4362575917) (lf 16846094520) (lf 4362575917) (lf 4362575917)) (node (lf 118211661586583) (lf 8781695128555888640080) (lf 118211661586583) (lf 118211661586583)) (lf 1135041812513849524)) (node (node (lf 15637733541) (lf 10603839518) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115941660810297348) (lf 1071975467697684488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523620447) (lf 17114603713))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 139652339056726) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 9076861016248450646038) (lf 59928551661581) (lf 59928551661581)) (lf 6912794663)) (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957911) (lf 9298077853035035983936) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 118760544862278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1144045712696983726)) (node (node (lf 999903581552427150) (lf 774708756708950046) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 1130531063778312272) (lf 4362592311) (lf 4362592311)) (lf 123159866687700) (lf 140204310323415)) (node (node (lf 1044936280432230564) (lf 138550008840236) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834057990151) (lf 8560226075896518934540) (lf 47834057990151) (lf 47834057990151)) (lf 1585320401457348688) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 123157382692916) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 8707745986390446866446) (lf 57729796874309) (lf 57729796874309)) (lf 1925349)) (node (node (lf 42334217674763) (lf 3375445) (lf 42334217674763) (lf 42334217674763)) (node (lf 1466419) (lf 6715398563727063498796) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 9076861023945032040484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449976939)) (node (node (lf 5838659591) (lf 3473791) (lf 5838659591) (lf 5838659591)) (node (lf 12416639157) (lf 1130534357481406472) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 8560226106682844512324) (lf 134705007206597) (lf 134705007206597)) (lf 1990771)) (node (node (lf 12148121765) (lf 954862087988478004) (lf 12148121765) (lf 12148121765)) (node (lf 1581121) (lf 972859992011096072) (lf 1581121) (lf 1581121)) (lf 1810635) (lf 2056435))) (node (node (node (lf 10000343173) (lf 3260711) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 117660629778496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 8707745989688981749780) (lf 128106595147913) (lf 128106595147913)) (lf 7047258181)) (node (node (lf 43432789794823) (lf 3408225) (lf 43432789794823) (lf 43432789794823)) (node (lf 11363716799950764670996) (lf 9298113870836938735660) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 100949364644900102929432590) (lf 936849889374634032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389500973)) (node (node (lf 963870386419851398) (lf 13087719478) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 138003206160422) (lf 1548467) (lf 1548467)) (node (lf 12618104419007622332438) (lf 9076734941847163109446) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 7852433461)) (node (node (lf 12282355879) (lf 1144030864524427348) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 8707745983091911983112) (lf 581699) (lf 581699)) (lf 15101305045) (lf 14093884496544902398014))) (node (node (node (lf 2617434119) (lf 3424567) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 139651667968076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 1107986673470193686) (lf 1663051) (lf 1663051)) (lf 16443547813)) (node (node (lf 5570207763) (lf 3408241) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 9298113871936450363438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 1062968271127281712) (lf 123159329734856) (lf 123159329734856)) (lf 1135037413527748780)) (node (node (lf 120958896734348) (lf 14362001475) (lf 120958896734348) (lf 120958896734348)) (node (lf 8389107757) (lf 138003206406212) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 1071984269159415912) (lf 135804116066455) (lf 135804116066455)) (lf 2023543)) (node (node (lf 15637733513) (lf 138549069316126) (lf 15637733513) (lf 15637733513)) (node (lf 112713432342661) (lf 9076861008551869251592) (lf 112713432342661) (lf 112713432342661)) (lf 6376054815) (lf 139654889996480))) (node (node (node (lf 1188989884648439812) (lf 3178821) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959783715651750) (lf 6715389548831227346974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 972874287541518372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638257831)) (node (node (lf 10182981059645083369476) (lf 3473785) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 9372081002112122585152) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879364) (lf 1071971072872398928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1144045712696983726)) (node (node (lf 1843393) (lf 1134996726899245086) (lf 1843393) (lf 1843393)) (node (lf 4228309039) (lf 138004280311912) (lf 4228309039) (lf 4228309039)) (lf 778333) (lf 1144050111280365782)) (node (node (lf 1044936280432214152) (lf 105564793733166) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127008023060679) (lf 1062968268711362572) (lf 127008023060679) (lf 127008023060679)) (lf 193520556818512) (lf 3211529))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 828752500919402510) (lf 963880284776317062) (lf 963880284776317062)) (lf 15101305049)) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 7527082316872943042590) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 972886382169604132) (lf 130305886871749) (lf 130305886871749)) (lf 16577781927)) (node (node (lf 14295408773) (lf 3375485) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418967) (lf 1144026463994495052) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771155) (lf 130856380727406) (lf 134704738771155) (lf 134704738771155)) (lf 7449944113)) (node (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 1130538761970434152) (lf 8523341855) (lf 8523341855)) (lf 778323) (lf 9372058511608756486326))) (node (node (node (lf 1089541) (lf 3440927) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 112162400469046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101532530700077023240) (lf 1062968268845580302) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1990887)) (node (node (lf 11610988683) (lf 3359063) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 9297942734051098345516) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 8707745999584586399782) (lf 61028331806791) (lf 61028331806791)) (lf 16040943819)) (node (node (lf 100615985488019) (lf 13087522846) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 1130531059214909452) (lf 499763) (lf 499763)) (node (lf 9003002018649834406036) (lf 1062968272469459012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662547)) (node (node (lf 15369281669) (lf 954870335600754742) (lf 15369281669) (lf 15369281669)) (node (lf 175926223028272) (lf 8707610875103090622472) (lf 175926223028272) (lf 175926223028272)) (lf 1728715) (lf 14020088513050675216444))) (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 13422411848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 8707908119275567382548) (lf 128106595131529) (lf 128106595131529)) (lf 7852564549)) (node (node (lf 81605370723245044522893318) (lf 3539297) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134702322573461) (lf 9297978763947629002798) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412361) (lf 1098979475960266800) (lf 53331750412361) (lf 53331750412361)) (lf 139104127639725)) (node (node (lf 18790662152) (lf 13423370312) (lf 18790662152) (lf 18790662152)) (node (lf 2056383) (lf 1130517867491098672) (lf 2056383) (lf 2056383)) (node (lf 122610110881991) (lf 9076861042636729712710) (lf 122610110881991) (lf 122610110881991)) (lf 134706483601589)) (node (node (lf 15503515783) (lf 94568603549726) (lf 15503515783) (lf 15503515783)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (lf 16980353237) (lf 17114783935))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155303) (lf 17046683726) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772262603) (lf 972891878788300822) (lf 15772262603) (lf 15772262603)) (lf 7986815079)) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 9372080995515052818484) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 8781695110963702595632) (lf 5839151123) (lf 5839151123)) (lf 8523735087)) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 1130538759554515012) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 1108019663248212084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798679)) (node (node (lf 15637880997) (lf 105564659515436) (lf 15637880997) (lf 15637880997)) (node (lf 7822338331541218279556) (lf 9002749775282748817420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17114603743) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 100067638165556) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 828759097989267470) (lf 1646665) (lf 1646665)) (lf 1843417)) (node (node (lf 11476770955) (lf 3457353) (lf 11476770955) (lf 11476770955)) (node (lf 4362477613) (lf 7822239229252087496734) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 8781587017975575740452) (lf 130306155323589) (lf 130306155323589)) (lf 860263)) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1135023662652096590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 1071984267011932264) (lf 134704470319253) (lf 134704470319253)) (lf 7315529777)) (node (node (lf 1466531) (lf 954857689941966892) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 1108015258960576620) (lf 17114341567) (lf 17114341567)) (lf 680011) (lf 25233899624))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 123157516910646) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 7674584206371291693076) (lf 128106595147973) (lf 128106595147973)) (lf 1925315)) (node (node (lf 13758472325) (lf 3490135) (lf 13758472325) (lf 13758472325)) (node (lf 16308920467) (lf 9297969755648862617644) (lf 16308920467) (lf 16308920467)) (node (lf 43435743043599) (lf 8781587019075087368230) (lf 43435743043599) (lf 43435743043599)) (lf 1941613)) (node (node (lf 118208171532423) (lf 11678277678) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 1130517865209397262) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 8707908145663846449220) (lf 1761367) (lf 1761367)) (lf 16309182643)) (node (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 936849886690279432) (lf 12953559225) (lf 12953559225)) (lf 1810525) (lf 16980549821))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 138551887888456) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 7674593214670058078230) (lf 128107668906121) (lf 128107668906121)) (lf 16443580645)) (node (node (lf 86871016292486) (lf 3342691) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025317) (lf 9298023799943902789678) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 972886382974910512) (lf 5436448841) (lf 5436448841)) (lf 130307497500845)) (node (node (lf 221195) (lf 1335374) (lf 221195) (lf 221195)) (node (lf 1126004373065187498) (lf 1130537658700693552) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 119311441649815) (lf 1098997070293794896) (lf 119311441649815) (lf 119311441649815)) (lf 134705544077493)) (node (node (lf 11879637157) (lf 105563719991326) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943860034904130) (lf 9076734907762302648328) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 2072797) (lf 9408965512754617893054))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 139652204838996) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1098997066401480726) (lf 1679437) (lf 1679437)) (lf 7449927719)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 918839882334961728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16309215443) (lf 118760410644548) (lf 16309215443) (lf 16309215443)) (lf 140203773485231)) (node (node (lf 14966579351) (lf 17046986878) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 1130533262130511942) (lf 16980091053) (lf 16980091053)) (node (lf 123709622509769) (lf 9076897092324469669996) (lf 123709622509769) (lf 123709622509769)) (lf 140204310421719)) (node (node (lf 15637815433) (lf 116559775957036) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 882806691430170636) (lf 1630279) (lf 1630279)) (lf 17114587295) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 12080234548) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 1062950676659535886) (lf 57729796874311) (lf 57729796874311)) (lf 827427)) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 12953460911) (lf 9298077834343338311710) (lf 12953460911) (lf 12953460911)) (node (lf 121509793800333) (lf 1062968270321975332) (lf 121509793800333) (lf 121509793800333)) (lf 15638241481)) (node (node (lf 2080563207) (lf 3383707) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651826838) (lf 1130500272620437512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 972886384317087812) (lf 134704738771141) (lf 134704738771141)) (lf 1657385143260282928)) (node (node (lf 10773348923200854310916) (lf 864786796906020910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819226783) (lf 8707493781512778776584) (lf 12819226783) (lf 12819226783)) (lf 104576584825608356753915930) (lf 1007723))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 112163071557696) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614601) (lf 936849887495585812) (lf 114912455614601) (lf 114912455614601)) (lf 8929278100447367282850)) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 1098997067475222566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7315693645)) (node (node (lf 963857191810515078) (lf 13087703092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 1130517866685792292) (lf 417835) (lf 417835)) (node (lf 12618104422856248672326) (lf 8560226107782356140102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 64329148440629)) (node (node (lf 10847144907794593103878) (lf 139646433083459) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581241) (lf 7674728314962298044424) (lf 1581241) (lf 1581241)) (lf 6241820749) (lf 2089087))) (node (node (node (lf 4764803079) (lf 3522869) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 117661435084876) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 972874286601994262) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906676933)) (node (node (lf 783713206178758790) (lf 3195245) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 9371864819434403758126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027423944) (lf 8781587024572645507120) (lf 14027423944) (lf 14027423944)) (lf 1067481769849749676)) (node (node (lf 1548429) (lf 14227767363) (lf 1548429) (lf 1548429)) (node (lf 8389140541) (lf 138004280049768) (lf 8389140541) (lf 8389140541)) (node (lf 135804116164759) (lf 8781713142954398154832) (lf 135804116164759) (lf 135804116164759)) (lf 1103514964915290292)) (node (node (lf 12416589991) (lf 116558836432926) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115943859833552900) (lf 1098997065461956616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 6510338079) (lf 16980385985))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 138553498501216) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 7674593222366639472676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040927463)) (node (node (lf 3556941829) (lf 3408249) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669491) (lf 9371864829330008408128) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 118761215950928) (lf 1744981) (lf 1744981)) (lf 131407344877742)) (node (node (lf 1581215) (lf 810737553727979550) (lf 1581215) (lf 1581215)) (node (lf 4362592303) (lf 1130534362313244752) (lf 4362592303) (lf 4362592303)) (lf 119311374647496) (lf 140204310323383)) (node (node (lf 1044931881714614408) (lf 139649520484396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217785703672605851654) (lf 8707800028486463782924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1585320401457348688) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3490073) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 138550545711156) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 972886380693209102) (lf 44535120437257) (lf 44535120437257)) (lf 1990885)) (node (node (lf 42334217674757) (lf 3391829) (lf 42334217674757) (lf 42334217674757)) (node (lf 3691421747) (lf 7084333445201925619756) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 7674638259462424887334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 109412288176133265261412394)) (node (node (lf 5838921751) (lf 3506559) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 1130537656016338952) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 8707800059272789360708) (lf 121510330671253) (lf 121510330671253)) (lf 7986913395)) (node (node (lf 11611185285) (lf 954870335466537012) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702576) (lf 828752500516749320) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 2056413) (lf 2056427))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 123158187999296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013061) (lf 972891878654083092) (lf 119311039013061) (lf 119311039013061)) (lf 7047258149)) (node (node (lf 43433863536647) (lf 3440993) (lf 43433863536647) (lf 43433863536647)) (node (lf 101716973740181) (lf 7527082325669036064814) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644899552838074382) (lf 118759605272624) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7315497005)) (node (node (lf 7896026205551422750854) (lf 12885426211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 1130531060959739942) (lf 1548459) (lf 1548459)) (node (lf 12618104422856248573974) (lf 1044953874094161990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727329169461)) (node (node (lf 11745419399) (lf 1144030866671910996) (lf 11745419399) (lf 11745419399)) (node (lf 614467) (lf 7674737322161552801800) (lf 614467) (lf 614467)) (lf 15101305037) (lf 14093884496544365527102))) (node (node (node (lf 4765048839) (lf 3473719) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 14227767374) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231115) (lf 7674728322658879438870) (lf 5302231115) (lf 5302231115)) (lf 15369543845)) (node (node (lf 82814444134824463330082835) (lf 3441009) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 9371900848231422787630) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1071975470382039088) (lf 1728595) (lf 1728595)) (lf 1957999)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1130531062973005892) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061571270) (lf 1099005866923688040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986896983)) (node (node (lf 12416589989) (lf 139648580960286) (lf 12416589989) (lf 12416589989)) (node (lf 125908377215173) (lf 972859992279531532) (lf 125908377215173) (lf 125908377215173)) (lf 8523604047) (lf 139654889996480))) (node (node (node (lf 13490004103) (lf 3195205) (lf 13490004103) (lf 13490004103)) (node (lf 8781442908838841073806) (lf 7822194193255813709854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 9002803831672416895012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577847527)) (node (node (lf 12147925139) (lf 3506553) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 1144024264971239496) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 1098992670636671056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7449976937)) (node (node (lf 15033958558) (lf 1144021518340046878) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 138004548747372) (lf 4228309023) (lf 4228309023)) (lf 761939) (lf 1144050111280365750)) (node (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 8707908114877520871436) (lf 118210990497927) (lf 118210990497927)) (lf 193520556802128) (lf 3227913))))) (node (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 7674584203072756809742) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1843421)) (node (node (lf 2885804043) (lf 3227975) (lf 2885804043) (lf 2885804043)) (node (lf 35737416622125) (lf 7379517371482252951582) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 972891879727824932) (lf 112713566560397) (lf 112713566560397)) (lf 15503777959)) (node (node (lf 14295670933) (lf 3391869) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 9298113888429124780108) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530389) (lf 134154915610740) (lf 119311307530389) (lf 119311307530389)) (lf 7449747505)) (node (node (lf 1351843) (lf 900827139401121836) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1130534364192292972) (lf 12953575607) (lf 12953575607)) (lf 778315) (lf 7986913385))) (node (node (node (lf 872488965) (lf 3473695) (lf 872488965) (lf 872488965)) (node (lf 90673421238057828838834188) (lf 12214452278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101532530700077006856) (lf 1071975468100337678) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1892547)) (node (node (lf 13758472331) (lf 3408215) (lf 13758472331) (lf 13758472331)) (node (lf 16308936883) (lf 9371729710346070769708) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 7674737338654227218470) (lf 44535523106831) (lf 44535523106831)) (lf 16040943787)) (node (node (lf 118208171532435) (lf 11544059948) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 1130534357749841932) (lf 499755) (lf 499755)) (node (lf 9002984002601856041108) (lf 1071975471724216388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662515)) (node (node (lf 99517413499013) (lf 1008906383028650038) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223011888) (lf 7674638242969750470664) (lf 175926223011888) (lf 175926223011888)) (lf 2056403) (lf 14020088513050138345532))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 9076861015148939018260) (lf 128107668971721) (lf 128107668971721)) (lf 7852564517)) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 9371765740242601426990) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436465225) (lf 7674728336952530599984) (lf 5436465225) (lf 5436465225)) (lf 130307900154029)) (node (node (lf 18790645768) (lf 13691543628) (lf 18790645768) (lf 18790645768)) (node (lf 1466539) (lf 138003206242352) (lf 1466539) (lf 1466539)) (node (lf 135804653084887) (lf 1044953874765250640) (lf 135804653084887) (lf 135804653084887)) (lf 139104664461525)) (node (node (lf 100617059360903) (lf 95668115193886) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 8707800026287440527368) (lf 1728707) (lf 1728707)) (lf 1810645) (lf 17114718431))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 131404458762415) (lf 117661971955796) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 8707800033984021921814) (lf 13758980235) (lf 13758980235)) (lf 7047274567)) (node (node (lf 14161207443) (lf 3195253) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 900819986267308086) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 8781713125362212110384) (lf 14430150867) (lf 14430150867)) (lf 7449731119)) (node (node (lf 86441664369572064459407374) (lf 16912769148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548469) (lf 1130517868967493702) (lf 1548469) (lf 1548469)) (node (lf 9076798001593970114710) (lf 8781713156148537688168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986667575)) (node (node (lf 15637717129) (lf 109962706092076) (lf 15637717129) (lf 15637717129)) (node (lf 8412634141899923931268) (lf 7674638245168773726220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15101321375) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 105565196386356) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453701) (lf 7674638246268285353998) (lf 44535120453701) (lf 44535120453701)) (lf 1843409)) (node (node (lf 13624254603) (lf 3375437) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381430828) (lf 7527136360068471586846) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724033677) (lf 9002947946860493013028) (lf 114912724033677) (lf 114912724033677)) (lf 860261)) (node (node (lf 2080563219) (lf 3506557) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925158) (lf 1144031961552699470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237829) (lf 1071986466035187820) (lf 121510599237829) (lf 121510599237829)) (lf 7047094321)) (node (node (lf 1351717) (lf 963864889196724268) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1130538762238869612) (lf 12819292335) (lf 12819292335)) (lf 1007699) (lf 25233883240))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 138550679928886) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 7674593213570546450452) (lf 110514274869385) (lf 110514274869385)) (lf 1925283)) (node (node (lf 112711552835717) (lf 3539287) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 7527136367765052981292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 1044953871946678310) (lf 61029271330887) (lf 61029271330887)) (lf 7315742797)) (node (node (lf 118209782210711) (lf 11677491246) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 1130531059349127182) (lf 516139) (lf 516139)) (node (lf 65426781003847) (lf 8781713136357328388164) (lf 65426781003847) (lf 65426781003847)) (lf 9224480056519836713138)) (node (node (lf 30239724199943) (lf 918844288233209928) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 118759604944904) (lf 1581245) (lf 1581245)) (lf 6510321749) (lf 16980484317))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 139651399532616) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 972868789043773462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241477)) (node (node (lf 95667109314694) (lf 3359083) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 918829986730311726) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 972891880533131312) (lf 6510223437) (lf 6510223437)) (lf 139104127393965)) (node (node (lf 1220749) (lf 639043) (lf 1220749) (lf 1220749)) (node (lf 1548349) (lf 1130538758212337712) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 1108004269548552272) (lf 135804250415255) (lf 135804250415255)) (lf 1135041812513980628)) (node (node (lf 12416508069) (lf 109961766567966) (lf 12416508069) (lf 12416508069)) (node (lf 97926090784102505085681668) (lf 1044953869933412360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 6510338135) (lf 17114833121))) (node (node (node (lf 13355901063) (lf 3408193) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 123159664394326) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 1108004265656238102) (lf 59928551710789) (lf 59928551710789)) (lf 7986798663)) (node (node (lf 3556941843) (lf 3277175) (lf 3556941843) (lf 3556941843)) (node (lf 11437512780695877238806) (lf 7822338327135587500096) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134419) (lf 1044942878038360132) (lf 14430134419) (lf 14430134419)) (lf 140203773452463)) (node (node (lf 14966579343) (lf 17046683715) (lf 14966579343) (lf 14966579343)) (node (lf 2072765) (lf 118761215098907) (lf 2072765) (lf 2072765)) (lf 123709622493385) (lf 140204310421687)) (node (node (lf 15637880969) (lf 117659287601196) (lf 15637880969) (lf 15637880969)) (node (lf 47834058006599) (lf 8707745985290935238668) (lf 47834058006599) (lf 47834058006599)) (lf 1144037465621446814) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 116560312827956) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453641) (lf 1071957875914293262) (lf 44535120453641) (lf 44535120453641)) (lf 106994141370981130044981282)) (node (node (lf 909820592747806859) (lf 3457359) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953460909) (lf 1144001175227056158) (lf 12953460909) (lf 12953460909)) (node (lf 130305886822541) (lf 1071975469576732708) (lf 130305886822541) (lf 130305886822541)) (lf 128108541542600)) (node (node (lf 3691241495) (lf 3408255) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 1130531058946473992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 8560181070686570725444) (lf 119311307415701) (lf 119311307415701)) (lf 1657385142991847472)) (node (node (lf 10773348927598900822020) (lf 819754099167117364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 8707502788712033533960) (lf 17114325167) (lf 17114325167)) (lf 1827037) (lf 2072827))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 12885540928) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 118759605043220) (lf 128107668906183) (lf 128107668906183)) (lf 1876069)) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 11363716799950764785700) (lf 1135001672419491884) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 100948774286038799349235726) (lf 8707908129171172032550) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7315693613)) (node (node (lf 963870386419851410) (lf 12215148598) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558540946620442) (lf 1130500274633703462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12617996332616565440534) (lf 8707800060372300988486) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8389566549)) (node (node (lf 10847144912192639614982) (lf 1008922875703066708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581233) (lf 972885280778911752) (lf 1581233) (lf 1581233)) (lf 8389369941) (lf 14093884496544902529118))) (node (node (node (lf 2617368583) (lf 3359031) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 123158993305676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262142083443769480) (lf 936849887629803542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906676901)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1135002771931119662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097868) (lf 9002947953457562779696) (lf 15034097868) (lf 15034097868)) (lf 1135037413930401964)) (node (node (lf 1810573) (lf 14228676692) (lf 1810573) (lf 1810573)) (node (lf 4094074925) (lf 1130512371275055172) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 9076861048134287851600) (lf 135804653068487) (lf 135804653068487)) (lf 9298262528114529304756)) (node (node (lf 12416508041) (lf 117658348077086) (lf 12416508041) (lf 12416508041)) (node (lf 117111747322053) (lf 8707908112678497615880) (lf 117111747322053) (lf 117111747322053)) (lf 6376054863) (lf 17047716064))) (node (node (node (lf 4899020807) (lf 3522881) (lf 4899020807) (lf 4899020807)) (node (lf 131404458745999) (lf 139653010145376) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 972868789983297572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577798375)) (node (node (lf 5704425477) (lf 3424633) (lf 5704425477) (lf 5704425477)) (node (lf 105015777091735) (lf 1135012667535769664) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 1044949475108126800) (lf 46734814781461) (lf 46734814781461)) (lf 139654017663150)) (node (node (lf 1843359) (lf 819744752982736926) (lf 1843359) (lf 1843359)) (node (lf 4362592287) (lf 1130537660848177232) (lf 4362592287) (lf 4362592287)) (lf 123159866687688) (lf 140204310192311)) (node (node (lf 1044936279761125512) (lf 98967723868206) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217821732469624815622) (lf 8781587004781436207116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 193520556818524) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 139650057355316) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 972891878251429902) (lf 57729259970569) (lf 57729259970569)) (lf 1876163)) (node (node (lf 1206988890263601156) (lf 3424597) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3557187603) (lf 7527055302971760164908) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132620) (lf 972874287675736102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040960235)) (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526453) (lf 1130538755527983112) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 8781587035567761784900) (lf 134704470204565) (lf 134704470204565)) (lf 7986896979)) (node (node (lf 15369347237) (lf 1135006073083625524) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702576) (lf 7674584199774221926408) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1827027) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 138551351017536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 8707800032884510294036) (lf 128107132035269) (lf 128107132035269)) (lf 7852630117)) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025331) (lf 7527091332868290822190) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 1044936280431722544) (lf 1712209) (lf 1712209)) (lf 68726792233005)) (node (node (lf 1543675913) (lf 12886237248) (lf 1543675913) (lf 1543675913)) (node (lf 2056381) (lf 138001058758704) (lf 2056381) (lf 2056381)) (node (lf 119311441748167) (lf 1062968272603676742) (lf 119311441748167) (lf 119311441748167)) (lf 112434676543674628493180980)) (node (node (lf 15503581351) (lf 1135024764781297750) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 972886380290555912) (lf 680003) (lf 680003)) (lf 16980386013) (lf 115457101795695841518534718))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 97318524510375) (lf 14362001486) (lf 97318524510375) (lf 97318524510375)) (node (lf 7181279307) (lf 972885281718435862) (lf 7181279307) (lf 7181279307)) (lf 9003074085041038983332)) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 9372080992216517935150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1098997068146311216) (lf 5839167571) (lf 5839167571)) (lf 7449960495)) (node (node (lf 10551816850382935736334) (lf 15033172003) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 1130533261996294212) (lf 12953559213) (lf 12953559213)) (node (lf 8191327264458147414166) (lf 1108013066178445416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986896951)) (node (node (lf 11879620745) (lf 95669054717996) (lf 11879620745) (lf 11879620745)) (node (lf 125908377247941) (lf 828752500785184780) (lf 125908377247941) (lf 125908377247941)) (lf 6375989279) (lf 17047486656))) (node (node (node (lf 13490004101) (lf 3293509) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651726) (lf 9371720695450234617886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 936849888569327652) (lf 114912724082885) (lf 114912724082885)) (lf 16040911047)) (node (node (lf 14295408787) (lf 3539321) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 954875276826361932) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308434414017740820) (lf 1107999869891428432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7449976913)) (node (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 138004682965102) (lf 8523341879) (lf 8523341879)) (lf 761931) (lf 1144050111280234678)) (node (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 127007083520135) (lf 9076861010750892507148) (lf 127007083520135) (lf 127007083520135)) (lf 15101321433) (lf 3293449))))) (node (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 138550143057966) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 7674593210272011567118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15101272273)) (node (node (lf 80396297311661228071944203) (lf 3293511) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3288719405) (lf 7527091324072197799966) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 8560226089090658467876) (lf 130305886871693) (lf 130305886871693)) (lf 9076870068535266164902)) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 9298122895628379537484) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 135254427238518) (lf 134704470319301) (lf 134704470319301)) (lf 7315726417)) (node (node (lf 1368227) (lf 918841537910636588) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 1130537662727225452) (lf 12953575599) (lf 12953575599)) (lf 1007711) (lf 206716105818216))) (node (node (node (lf 1409359877) (lf 3490079) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307602444) (lf 116560447045686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614661) (lf 9076861011850404134926) (lf 114912455614661) (lf 114912455614661)) (lf 1892515)) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 7379508371979579588652) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 972886382303821862) (lf 61028331806735) (lf 61028331806735)) (lf 15772246187)) (node (node (lf 118209782145171) (lf 11543273516) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 1130537656284774412) (lf 499739) (lf 499739)) (node (lf 9003002017000365523092) (lf 1098997069488488516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880275)) (node (node (lf 125906229502117) (lf 1135007172595253302) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 972874285662470152) (lf 12953575601) (lf 12953575601)) (lf 2056395) (lf 114852565098911132447113276))) (node (node (node (lf 13221666949) (lf 3506479) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 117661166649416) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 7674584207470803320854) (lf 119311039013001) (lf 119311039013001)) (lf 6778560549)) (node (node (lf 96217938911367) (lf 3195235) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859493557) (lf 7527136368864564609070) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223439) (lf 972885283463266352) (lf 6510223439) (lf 6510223439)) (lf 139104127590605)) (node (node (lf 253979) (lf 13690830915) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 1130531061630828592) (lf 2056371) (lf 2056371)) (node (lf 122610110881943) (lf 1062968273274765392) (lf 122610110881943) (lf 122610110881943)) (lf 139104664461493)) (node (node (lf 127005875364007) (lf 98966650126366) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8781587002582412951560) (lf 1613893) (lf 1613893)) (lf 16980353229) (lf 17114718399))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 123159530176596) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772246155) (lf 9002947939163911618582) (lf 15772246155) (lf 15772246155)) (lf 7047274535)) (node (node (lf 14161436819) (lf 3277173) (lf 14161436819) (lf 14161436819)) (node (lf 11437260579116744491030) (lf 9298113876334496874550) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16309199059) (lf 9076861030542101807152) (lf 16309199059) (lf 16309199059)) (lf 61030076637231)) (node (node (lf 10671546511) (lf 16912449603) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 138003206422598) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509781) (lf 9076861061328427384936) (lf 123709622509781) (lf 123709622509781)) (lf 69826975031351)) (node (node (lf 12416589961) (lf 112161729380396) (lf 12416589961) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 972874285930905612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114587351) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 109963242962996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 882806691564388366) (lf 57729259987013) (lf 57729259987013)) (lf 843877)) (node (node (lf 11476787339) (lf 3391821) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 900806792127774750) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 9076734923155465437220) (lf 130306155323533) (lf 130306155323533)) (lf 860233)) (node (node (lf 3691175955) (lf 3539325) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 1144052852273938510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007239381) (lf 1108015263054217324) (lf 134705007239381) (lf 134705007239381)) (lf 1657385143260479568)) (node (node (lf 29140078338053) (lf 1135014320024813612) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 1130537662861443182) (lf 12819292319) (lf 12819292319)) (lf 1007691) (lf 1024123))) (node (node (node (lf 4630618117) (lf 3260709) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013063) (lf 7674638249566820237332) (lf 119311039013063) (lf 119311039013063)) (lf 1990851)) (node (node (lf 13758734477) (lf 3359067) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 864785691690139692) (lf 1482805) (lf 1482805)) (node (lf 52232104501263) (lf 1062968270456193062) (lf 52232104501263) (lf 52232104501263)) (lf 7315742765)) (node (node (lf 118209782145159) (lf 13087653934) (lf 118209782145159) (lf 118209782145159)) (node (lf 516123) (lf 1130531059751780372) (lf 516123) (lf 516123)) (node (lf 47834326425623) (lf 9076861041537218084932) (lf 47834326425623) (lf 47834326425623)) (lf 2007157)) (node (node (lf 56628540203047) (lf 112163272900684) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953526449) (lf 1044936277747367944) (lf 12953526449) (lf 12953526449)) (lf 6510321741) (lf 16980484285))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 13690847308) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 828759098526138390) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638241445)) (node (node (lf 95668115988618) (lf 3391851) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915996881045) (lf 7822338317239982850094) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 8560226095687728234544) (lf 6510223433) (lf 6510223433)) (lf 1135037413930598604)) (node (node (lf 1548437) (lf 1597518) (lf 1548437) (lf 1548437)) (node (lf 4362575925) (lf 138002669437008) (lf 4362575925) (lf 4362575925)) (node (lf 135804116164807) (lf 8707908152260916215888) (lf 135804116164807) (lf 135804116164807)) (lf 1135041812513980596)) (node (node (lf 11208532105) (lf 112160789856286) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 1062968268442927112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6510338127) (lf 17114833089))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 138552827412566) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 8707908120375079010326) (lf 44535388872717) (lf 44535388872717)) (lf 7986798631)) (node (node (lf 5704425491) (lf 3342711) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503480342) (lf 7896125303430559924288) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16309182611) (lf 936857586492899398) (lf 16309182611) (lf 16309182611)) (lf 139654017663206)) (node (node (lf 122606218043535) (lf 17047249022) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 118761215451216) (lf 1564735) (lf 1564735)) (lf 1008925627905638600) (lf 135805995245751)) (node (node (lf 828759099600830600) (lf 123156845821996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687948871) (lf 972891878117212172) (lf 56630687948871) (lf 56630687948871)) (lf 1843297) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 1098979473678565390) (lf 57729259986953) (lf 57729259986953)) (lf 1892581)) (node (node (lf 1155085) (lf 3539279) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 9371900839435329765406) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132676) (lf 8707908128071660404772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1925227)) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 106115288719541) (lf 1130533257969762312) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704738771093) (lf 972891881875308612) (lf 134704738771093) (lf 134704738771093)) (lf 1657384043480219696)) (node (node (lf 88255274414894044026257412) (lf 918833290969448500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 7674512142180183867400) (lf 17114325151) (lf 17114325151)) (lf 1810643) (lf 2089211))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 7674728321559367811092) (lf 119310502125705) (lf 119310502125705)) (lf 7852597349)) (node (node (lf 43433863536651) (lf 3375457) (lf 43433863536651) (lf 43433863536651)) (node (lf 11363716799950764785684) (lf 1144008871808450604) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 100949364644900102929465358) (lf 9076861025044543668262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389501005)) (node (node (lf 963870385950048390) (lf 12214362166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1130517866820010022) (lf 1564861) (lf 1564861)) (node (lf 12618104422856248672278) (lf 8781587036667273412678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566517)) (node (node (lf 88859811120685952352403462) (lf 1135023665269669972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 8560172030501967134728) (lf 565315) (lf 565315)) (lf 8389369933) (lf 14093884496544902529086))) (node (node (node (lf 4764852231) (lf 3408183) (lf 4764852231) (lf 4764852231)) (node (lf 91277957880799342247591950) (lf 138552156323916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8560262142083443753096) (lf 118759605059606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443547845)) (node (node (lf 3422724115) (lf 3375473) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 1144009971320078382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034097864) (lf 1044953872617766960) (lf 15034097864) (lf 15034097864)) (lf 9298226494919463764140)) (node (node (lf 14832279693) (lf 14362632278) (lf 14832279693) (lf 14832279693)) (node (lf 8389107765) (lf 1130517868833275972) (lf 8389107765) (lf 8389107765)) (node (lf 122609976533143) (lf 1062977069904658536) (lf 122609976533143) (lf 122609976533143)) (lf 1135041811574325428)) (node (node (lf 15637880999) (lf 123155906297886) (lf 15637880999) (lf 15637880999)) (node (lf 125907840344261) (lf 8781713103371979554824) (lf 125907840344261) (lf 125907840344261)) (lf 8523604055) (lf 17047716032))) (node (node (node (lf 4899020805) (lf 3547567) (lf 4899020805) (lf 4899020805)) (node (lf 7010555477762724118670) (lf 139654889193596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 7674638258362913259556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15638257863)) (node (node (lf 5704687637) (lf 3449251) (lf 5704687637) (lf 5704687637)) (node (lf 135802505339063) (lf 1144019866924728384) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1062963873617641552) (lf 64327135043605) (lf 64327135043605)) (lf 139654017630382)) (node (node (lf 15101075615) (lf 878301993499017246) (lf 15101075615) (lf 15101075615)) (node (lf 8523358271) (lf 1130538760359821392) (lf 8523358271) (lf 8523358271)) (lf 123159866671304) (lf 135805189939383)) (node (node (lf 1044936280432230536) (lf 100067235512366) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821735768159698950) (lf 1044953870201847820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1585320401457348688) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3359007) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 105565330604086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 8781587005880947834894) (lf 57729796874249) (lf 57729796874249)) (lf 1876131)) (node (node (lf 1207006482449645572) (lf 3490133) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7717969971) (lf 783720898397323308) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 936849888703545382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726091)) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 1130484879725854732) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002018649834406084) (lf 9076734940747651481668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 111830139851395719213236274)) (node (node (lf 12148056197) (lf 107214598160438) (lf 12148056197) (lf 12148056197)) (node (lf 175926223028284) (lf 7674593206973476683784) (lf 175926223028284) (lf 175926223028284)) (lf 1827019) (lf 14020088513050675347548))) (node (node (node (lf 10000375941) (lf 3391789) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 139650862661696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 9076734914359372414996) (lf 128107668906181) (lf 128107668906181)) (lf 7315693637)) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 819750794927980590) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 1062950678941237296) (lf 53331750412365) (lf 53331750412365)) (lf 110016824868412175078228012)) (node (node (lf 153933104447496) (lf 12885450816) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564851) (lf 1130511270421233712) (lf 1564851) (lf 1564851)) (node (lf 135804250415315) (lf 1071975471858434118) (lf 135804250415315) (lf 135804250415315)) (lf 139104664576213)) (node (node (lf 12282290311) (lf 1135030262339436640) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 8560181037701221892104) (lf 1614019) (lf 1614019)) (lf 1843421) (lf 17114783983))) (node (node (node (lf 10134560903) (lf 3522871) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510351) (lf 15033172046) (lf 97318524510351) (lf 97318524510351)) (node (lf 7181295691) (lf 8707745990788493377558) (lf 7181295691) (lf 7181295691)) (lf 1892455)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7896125296833490157620) (lf 1499191) (lf 1499191)) (node (lf 7718215763) (lf 1108004267401068592) (lf 7718215763) (lf 7718215763)) (lf 7449927727)) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581245) (lf 1130534361507938372) (lf 1581245) (lf 1581245)) (node (lf 9076798002144061571222) (lf 1071986468182671468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800663)) (node (node (lf 15637815461) (lf 98967589650476) (lf 15637815461) (lf 15637815461)) (node (lf 117111747289221) (lf 7674584201973245181964) (lf 117111747289221) (lf 117111747289221)) (lf 8523603999) (lf 16913268928))) (node (node (node (lf 109960357789828) (lf 3342661) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 7822203200455068467230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 7674728330355460833316) (lf 130306155323595) (lf 130306155323595)) (lf 16040911015)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 963882476215320652) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509764628) (lf 127557845844072) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 7449976881)) (node (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 1130533264412213352) (lf 4228243487) (lf 4228243487)) (lf 1007709) (lf 1112522164304265398)) (node (node (lf 3154468875) (lf 11677581358) (lf 3154468875) (lf 3154468875)) (node (lf 127008023044231) (lf 7674521152677973508110) (lf 127008023044231) (lf 127008023044231)) (lf 15101321433) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p30499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c2a085a89dd3092c0d94ee78da2158e314874c8ac315842ce85629bfb01bc6fe4ee589ca157a771c7210cae18ca220c6570a2611026c7c3bf1b1d3b861728ec89dbf00a40128bde8cdb19b429883f49dbb22d43fe43138d02018c203431186220cfc1894edb806e3a9a76cc74d054a1b62764c17f1d913b5e0bf824903663b5605f8ed3906e3b46475880e9d9f152c2034ecd801200140984ecb800a04ca764c66700b206d2763c3c108010b76034840485b30b7419c82d88eaf15242004751887a04e63268694826b04e400881348db31d5c30d87508dab1b6430c86d49d8b13442dd84a09083242c46f88409d8707f412c4ec18cb606a275fc5090b513af6390874e9d771c8432b874e9d73048c07182f785b60c7a179c2f705e60d2a75bc38d06153ad606e81329d6733d467c86fb19ed3ac66a48d450df6351a757c6531b953ab63908e969d5703740844ea9820a0b5a753c08901613a9606e808900411e063cb87950fb11df63be86230f013a8e6688cd30df6333a750c1871d3f1a0c0e4447b870e11ea74ec0cd040a02241204e9b877e16e42dd83e890cf247419a887710cd3a66175891710b323dc42c4e978cf61efc3bd4e95877e186c27783e90b8a03f42914e9389ce1cb2472c90111c93a4604480ca9d1f062410280209ceb014c73a4e8d848a1bca745c0130c653a2633883f387720fca743c3b900b60fd2417c645032e1cf441788e791aa239a742c2a106953a0e0c3867f0c653a0637b87f69cff105473b4e7d9cfa286c39a8a149cfb1cdc39c8a689cf701e4416c82d1cf324043fc4e779cd239c403c4e7587720fcc739c079110239c647f87f69c73004471c4b778f0a2dda737c20304ed39b6484889d91ee227246cc78f11b111061df8441007a0f9a735c6330f321c9c2d44e69877205fc4198881036a1d941fa4e6782fa37540cb490586e60e723f6c9050fda22e42fa48f592121e243f7c7ef11e939961a987a09cc716c43cf4e61876e0f3a43fc8ff11011fae3f5887e832705f40c947a18f1e1e8272fc05f00fd39763c783570f41396e33986949caf1e6472b4e598de6080c1a54e578e4616a272ac5c107aa1262729c14706f604540b04e51828e0dfc05e81629c5b0dcc7164e4f8e8a1cfc31947b58f221d7c3da46bd86b21af43d24e4d8bee0e84725c8bf118221ca23dc203052209f223bc4770afa11ea724c5b70d6e2362723c537114e208a3f3c04707c51f9600187e70fc939163518468881301b42044e438bee1eec720cd77116d206647b88189c6f18242a58e3688130f042ac8681081138fe1ca87ca9c7b19341f04e158c76064a28cc3c11c29141e28385190b5103260478269019138ee0b381331c73005c0654e37885e15d271ac2a9069538ce2e0849c9c630a841864e2f808e0422716c353074138ae2a584089c53182c0bd4e2781ba04da712c3b50c1a05ea3e5c7970f95388e27285a8902724044094e218cb601241f24e1f916a21f270ec0170191386e480882c9c331c843bf4e178cee383a70ac54b085e101a709c0df0695380e02282d10211098e0b38e0284bb098c12e834a9bb30244065481f9bb2207a708c3c10805383e1e084049c1b1ea43ef4e0b8cfa1a1413c4dfd878237f2704c19b004137ce6f9881e9c0f1b6c13e4e058fe220923cfc78f0f3d380e0658d8b802e04c244acd8b1129380634e86ee9bff1e5c0e4867f0d061f2a6fec685080937ee0c381c89bf3038c0984df781ba04c26fac203051e09f2449c8931be7244c45b4df1820603f40104def840609f26f6c5c10a4137ae1e084089bd3376c2fb4de787821a142044de5830e1a140e44de38b76134424c4de189ca149a404c8eb1011377e489889290a716ec24c47f38fe6214a6eec90110f5228e48988a28fe31fc444a483f920e20fa6edcd831171376648989029157230445548a78fde229a6ebc8ab118221726eac87d116a20c26e9c5c7093d37461ae8db29b9f0a244fd4dcd8e6e0d5c3d14dcb8d3a1b4246bc8d70e25372642888f71211371e10182789b8b19d434a4dc384061b2c0ce823a9b83185c3bd4dbf8c4618a43774dbd8c2e186437749118cf61dea46bc9111226235a542c383150923763f888dc9b771e442ed86e10f6936e618a8db7868a0a026dac18903160d2a6d8c7910bb60ddc3708db1073d36ce101823e9aeb1e446ba4db19ae21eea6bac6e11ae936be23285a89b5b1e541b586cd0f611fd63fa885505d536461b88d909b5736541cf4da99b2a0e726d3c19906c608e2427c907109d36961e183c50b51368e26e84fa9b43137429b4d9f80da10126cec2a11b37080c1b1834a9b330a2c4f24d978f1e1cdc1ce87a11b2b360c4364d938fea228c29b4d9185360baa6c7c65707cd363641586f791fe20ca37acd710745034637a86210ded033e067800f01a123161ce88758fe621d2424c7f310911f8e3f188c50c29362e46f8918908b237c4224d89872a0e1c3eb48439226210a6c3c0dd00413616272852291b31c4c3d288d91b07241c4824d8180ba032a6bdc7911af535fe4358d7d9226207a6bdc5dd028e1b841c187bb02c635e648d88279182209a6bbc913122135d61bb85db0f7635ce1d08d719222244c43543a5898e173c2fb43a3874a0c841d14d6f85121b9438a45fb88c6125a2fcc5fb0af217e26b6c3710745) (ReplayFast.packedGroup 6 0x4f46158ef708a2145477d47fd82721c243818c891916155634e87bf0ddd14a634f85a882a70a0c09c868903e61554623806b02a60f043428e2a839339c44054153850604e434481f90aaa311c0f9806b030e2e745998c810772199420b80530a5211441df81530a560fd444088ff0fee203c61580dd008e008403c8edf02ae0234775415380a604e420b82f900d6061c5998137026a0374071815b1856203c3ff87f702d2059c43488ff180a22244058f45191619fc0e4824504d602fc1a5808302a62f7a294c0530272105c33283b905f201ac0c387fd0a560fd444088ff0fee203c61580dd0a8e014c5998f311dd6369429480231dbe0234010480f80a604e420b802700f11ff65238a210eca18f677c8c8e8aab0a0c09c868903f207cc2aa806f0d0a383c2ff856b0a92323c3c28709191a32241d98e0c8c2322d43fe80788bff01bc6f34555973a04f4615804f02721a2464083b90cca105c2aa84510a2a3bec29583f5110223fc3fb8079029a3b7a2aac1391dee15540158edf18fe0efc28a87e7092a1c2464445558272320433283b9082e14ac73983f48a5304e433283b9082e3bdc29583f51106240443d863d10c11016328869d0a5104e664381390cee0f04308840b0aaa10145ce4555990e04e433b83c10c22102c6cf880f0bfe0b944758c8e8a9f15542a748c780da3b3a407c611190e31f40f48c771e8e193463f83b70c9232243258c8d0c6a17fc028817f027219dc205880f00d2301412481b1106a20f44808869118e23bc4758c8f0cde1c6c30a869919163b1c29587690f6636f2282c5050b51390e1e08e429b3f367c6234f478c22102c64381391e7f19dc34a48eb990a321c09c8677078223ac30845ff990e04e433b83c10c22102c2ff8c729e331704291440580c61012721c40b080923ae2058756901f04e4308840b1c2e321a2ffc06f080914062e88e428273321c09c8f3f173904e678c804b000a005464086110816321c5998411190a31fc3268eff07ca0f9c61585c10a0204e432f86790ce631cc645817f18fa3d1c63b824b027a06cc623883700ca23ac602880f096203040418bdf090a17fa09cc1391901234e48088d29e33320463e8c851e8e3c627a4c8ff10153d1e0f48c869e33321c0f68b9d190e18442088c7f1dfe30ac78c867918e631dc09e8c470cbe014c0bf86731916092c0d9883711d6203c326840b1e8e010c5ef8f4902b6059c6028083017d3d26308840b18ee2e742088c7f190e193478c867319163bfc615813d188e3d1c0048621166604cc2a08861000e0efc28683df08d217fa7a3c3bf16660f941f385c10a0217fc24186ff19113c665ce8139990e18442058411027231fa2ffceeb0bfe16a2789cc2b027a311a77fc64d1dfd3c2e0b381329e073d046154eff8a2a3bfa430c60b0aed20ce4898861066918466438611106631f40348c0500c62e740368c4700de31cc0258015190a3c0c21a86771e161ff445a883b1e0219bc3ab8c8e9e1319dc78c4833990e31f40f68c870c2232047898c730ce22e7463e8f0910663c0a787c36305b520ce0328c05009620cc780c17f1e013c265ce8c47190a3c247898c8118e6012c03c867107721ffc3fe8869116a222441d83f502363c5a31ec63d1e1d3d1633484b107e53d0e31486f29e8300e403f45298f521b3a292c5250b2e14a2308c611173a321c79fc1ed18f93cf61df83e69e7718643794f398b46167c2ad4f37806e01fa78ec3bf00863c7231ec5150a2e18f463f4f358a9a0bf409a4f33858a0aec1a54ecf8cee0f047674f318c0614442bb4ecf886a3b3a794c167019519b61dc82e50cda3c5c778cef1110d3c9e0b38e909e3b12541f24493892612142d44f198c9a3c9a2a7c54f0b511b9e12280cc8bff17fc2ba416d82da032a308cc870c221b9a73bc25f0456023c107463d8c863232308cf190c21184e3d487d6860f0c04183834a8c23183c64080530c7a320464280530c223c2403c8f1318e6184c63b81e918f9184e309860f0ffa22d441d81b3048a3ca2308cc890c7e31fc1df86110cee3c72308c611190118f633c867518e6323c6428f091ced1846644863f18fe18f464686110c1e32140298f09087e144c03c87ff10d222241fa852b0ae53cbe48088c70c293cb604480cc9e570ed40bd46e7990e3c643734f2984963c8c6454f2788561a52792c3b700560f42791c69d0de53c1e16f81368dcf1b9c6434eff877e3c1a373cc8118fa075c6398f230ce205fc0298f25036609141dc80791cea1fe43ff87f7120221a447f88c7111239a464786751dfe18a438c86150dce1bcc6454f2580a620ce41988ff0fee01e4791cf091909158e2b186ce9e4315347134f199e32321278fc20b06953c7621584049cf339e443d4f1b82fe19bc17281b49e3319dc1e0843508093c1e0238f069e2f05fc33881b49e2b1efc6454f1383ae31f2788cefb1e1f13cc28a83d118fd3c26011802b004e3c22786c6730de53c2e03c813d004600ac784cc2b18fe14541df864d1e0f10fc1f34f0582ce3012781c1e918ed3c0612481b29dff0ee40bf8671036a0fd416f852b0efd3bf64438ef103650bde1c782f69df7182c2b84ef98a9a3bde30585749deb00140088ef38a2e0b340844ef1916a20ea777c17f036a3b840d982df191e091433d87bf1d2e3bb631486f09dd7)) (q (ReplayFast.packedGroup 6 0xefc0a9489b80d6226a464c0511e0123061df8ee28cdb016c33648bf8f0a33fa45ac17d1c291af63c786bc8f6b175c3da415d828e05720b1c14702c51e9e3c787a6832f05f40cb419582fa06521e5c3b707950f361db83cc87a70edc1e94165828e05920b0c14702c1057e0a3815e836f05fc0db41b182fe06c21fac3b907e906ce0bf81b28f6f1e443db47bd8f221ef23dcc7910f7122ce1478dc290ef1e3c6e647a38f1e1e8a1fbc3b907ed1e963c787a48f771e443dd485f90ee217a414c8771051207643b881c913f230445f48699182227a40dc8c110351ffe43487fe8fd322d43f44887916a221a457c8df115d1f8646f87e09123237c448488b91be222a38fc8f70e3d214647b885090cb241c4324803920e200a400c9071001036e48380da911f241c447469b92261a6a408c9131021215648988549163235447648079202201a001c8ff00051c7e470871e8d37233434d48af91a21a6a432c8cf0d351856465861490c7232430a45939166164a408c8af0b25200e4588592866b219419a480190c60cd206dc81101b5021e40080868fc3200c04340038fc2000a3f4c7e90005311e3d486511dcd30ae31486d0980b19c402d84a507e52f7e33e8ec6973b016c78b42dd87820b72477c1851d8121ee3cc8e9290c3016c7444815878639123f3c5dd1ca11ec61df87e68e5b0efc71e451980da1462064c06701911aa63cc872c841f06241074469878611a20d4c18503510f8e1df83e287d30efc1f4463d8f361aa2203c3c1080d0ab60c582ac89e30f1427844418f2a1ec21f2c3bf07c90f861df83e0880701bc6f24401877e3882121c5c71b59054e24683e482430d141a0830c8067090c640803300b631cc02b8c0502a6048402f840104c604b40dc80ce8803054c1218c810066015c602840102410f3e272855a8487054c0908c85086e1faa090c12118f908f611e833b048504860a981d502410bde2168e0e8243311c6398c7d0242321209cc6811c1d04860a980590066018c09c843705ee323c1728ec91072235440a83cf1e060354090815b076638a21e7c153086e018c1e0852b08050c4e0318e0e85fb19f470742f7886e0f042a483128067054c09c8c8105ee00cc205840f190a31fc2208c8d0f0a18f2019cc8518fa00cc63b81e702a500ce17b8c7d11de30ac5ce8139190219941dc815305fa323c3c28c8d088231fc0198bdf18e61c0c7348c8b11fe21e41e7870908d6101464447fd8d3a1b3a17ecc7d05ee04e42a682fd0efa1c0c78a42f7827232040a9886118fa32143fe840b081e31fc01e8441191a1e14647860b076615d42a2807f02f601740b8833f066e0bda3fecc7d02a61ff443d4e3b82b605ea430c86118ee054c0f38c7c90c3320409c87fd0816103c4308c848ffb311c5ef8c73190219b43fe8c8e97bf2f7c63e4e2b8ca63c726cec38d1b39226e06e889a9c1b0abc0844bdf83aa054a5cec153027218dc31c8c8d088231fa430cc7f0a2a21823fec1390e06322c33d87fc907b21a441e4b338f7e1df2477c153007204e402f80dd1de632343c28c8f05fa3c8244dc309026d220601c8e5e90fb119424e487b83ce31da407c05d00fd202e00380cc8eaf19ec715440180be38ea1f3c08f0199054e5ce813902a6107463f83bf190a105c640840b0eae145402383e70c2e195c64684010a92203a3abcb9d0272054c64284171902102c3ab87eb8a963bda3abcf131739198e34087568a3722e41e8c9071135054e0a98c84858b395c2d480e509e108a628d8ebe82a704e45ce82c504521524647854b188e31f40a98c770f0a32340e98c731dc220d4480887b027a30ac3058517059a15dc36c84290f52053463f8c8917be3b7c1db863908e20f3a162c15318ee2e7463e82c500a239da162c229058a311c0368c7d02a631dc5ce81391016323c3318785191a074c639817f11de30ac43e80270cfa322c3058e3b0aea15c4602842909e6094c63f81b3076e18e441e87eb07a121f61628c47045201b46f5480b84520b14623806d18fa054c63b86811e6a0bf470c8e27026e0ec418f83651d711c661db83d0858b0b146478b9d02721e14646813d11de30aa162c2c518e62e74114813d18561a0409c8ef7085231fc1db8639005604e4333817f1e2221f445a88c9107606cc76482df0efa1dfc3df871919161b7430a42c59d9e31f20dac17f036908a65ce8c8100a631f409c86650772202c29583f5110223fc3fb8887116a20ec0a98c7716660b142a68c8f0f0a32341d881d318e605fc0da81b305be091418f82c7057a182c0bd8169069638341148296858b2e74640805318fa054c63b8c47058a323c3368e7783a631ca162cc47173a32040298c7d027219941dc880b0a560fd444388b51076054c63b8b331d9e31cc0bf81b505be04f461583af063e0aec162860b1dde1f7464587c31ce61bec6da834b180a32243508e769d9f054c0e98c769d3f0d9c1a5480b9016323c09c86890f0a323430585750ae2144c228480b990231f440582fd0efa1efc63e8f35173a014c09c866502a631dc64581d318e63c14739c17f1e8a094c77e480b9016311a738c67b1e4538ae3df87789c1b3b7c03c4de780d6061c1848e9e9b3f05fc7744c878852383a523c6671e0123be28b8efa91d701a46f5415382a63212407c785191d202e5ce81390d12) (ReplayFast.packedGroup 6 0x12240168bd900622ff4012804f00f2343c2a18c99005a2f646b4804f0fee1bdc0ed81cd19ce367c65b456f80923cf22a1c02d17b212240188bfd004a35a40408d670c761c046aa85430ff237746b0860709aa135c235843b1cc234ba2a1c489005a2f640188bfd009e14360128078891314342448c708a1b02046b3802d17b2107c6aa84171dfe350a244c40b0102359c0168bd9083e355420b8d431ac210746978b8d027a311428a86090f6215bc23e84890953150c29e85a8891b11f42d440318102359c0168bd90952102c20f8417083a35546a18d611a5e010c246866107c6185c28a8519006112a60408d67095232642868d691e4e3d443fc87f71c361bdc45a82110e06339c3218d0e9e4f00b45ec804b009e01346388f27184d3d462868f4f805a01e45ec4eff9c6e3582254c50d005a2f642548c27009a01e42548c271ad202046b38eff0e06339a254c14d188a12a46a180691e3b3a44789c02d17b204f478e4eff805a2f6402680811ace35a43fb86f7039632dc1298c768a1b12a46a180811ace35a40168bd9005200ac64c8d2f0cb619842864d6b996e323e0e68d0e990f321c6b04661884e054a321c3b1052e074c1228c77196d12a60168bd91ad202046b386610952309c2588e751ad202046b3850d005a2f64014802b193234bc32d815308763582286c7011aa912a60a68c450102359c0168bd91ad204f463881670e061c046738e251aa90206321802d17b235ac6a184a90816020420884151ac234bc6aa8eff188a00b45ec813d18e2059c304857702f6143447bc35f02b112a66b48d6b1a8619a40168bd900a63c8467384a91a5e193477c8cb7049623dc0d98d55107610f476e815300f200945fe44ad808e323a0a9c04302a512a66b48d6b1a8619a40168bd900a63c846738b89171600ac73a8079095212b425187f90fee377470d86f710fe367c1fa8cb703a2326432386e70e3239842d984dd0b2711e444885929b9b014477d4d9f8cd6367a6b5cf2119ce35a43218f130e0a3552321cf2119ce35a40168bd9184e343c32186f71e9e075c65b46439a1e3d4c0168bd91e42339c0268d690fee201441580791eaa2ff40418643188a3c1c6a186690962075c6e68cb68c873d545fe840b005a2f647ac8d2f083635546b086090aee145c6b586430dce3d427accf530c9a011c0f183e5193211ac10b80a09eaf3bfc6b04f558102350c783814d18893d4e0168bd900523d460f18c989e9f19ac4644f4d8c961a527a5c06d1c2d3d1e3238e609e2719dc7894f158cd6009478a4c818c8e32027a2c4630c793cd6150830e810300b45ec80810822010c6974f2183d2343a78ec16718e13c5e0b380651d213c5612980791d0206ca018c03118e13c4e21882dc9e0f00b45ec813d18e2231c6b04ef7805a04f45ec4e0d827a31c2040c02d17b2102c20a84111ded00ee08a8a24806304f4622402d9ac200b40188d4300c610dc79b40319a1e00c4332803a8063343c018803b83da359a018c02d006e35846878e0d19ce00ec007806100ba32dc6138a47106a386c3868d55088e078464c8081081e34bc24683e3016214541088c45006222d2040cd611c1a339c01d8061196e01746138a470e1a3554223883b110e012c1fa852b1e0900ee016803700fe35847068ce7088e3c1a016cd0f1ac238346738bfd007631c40f081ed03aa32646b38cb7042e00b43338059116a20ac37b8f01184e0174789840b086e02046a14f139a1e075465b8e0d19ce00ec638805903da359c33381e119322ff40168217116a20ac37b8f01184e01740d982451e23202c03f403b97fa343c7068ce703c207b40ea8c991ace32dc31d86670dce20ac37b8a47184e00ec783c70d1aa900ee6b08447007638dc6a14f058c1215d2373c02d042e064a01dc05b00be3834673807f000e008c01d803719322ff410b81930dce20aa781c60709ad3bf602d86711b3d3bee65b8ef983ae343a777c40b1ddd3b9e3818ee69def3554697864d02a53bce01d807e9ddf191c0c98dd50e313ba60ca8c989dcf0bf46b44ee3802e0422770c60d09ad3b7e1338f2c9c1b079c68744a1806a1c640ca84f31c19126e24d859909413b5e3df87569da71bdc7678b9d002e3c1a040c67100b605fc1dc86f710fe3b3c5ce83f50102047400148f78ce2016c12584a311ed3b3e338805b0dcf1bdc37381b29d9309cc760c67f1bf514461c7830e8a0b14442824ebf84621a847344eb98bea200c45c4e9585420b4a749c2a910f53a2610586329cff14741f44e778c421b3a739c6a51cd3022c1074e518bde05ea724c3910695391633e8dea9c7b16e4290490180aa2402714c5bb092d388607f80e89c2b145479e4dff807a19341f24de585420b526e6c2490181370e01e8db980c601fa6d6c2a301d135d61458d74991f14746c74c8d80c63842476c06311d9322e2f581709913119404a4c85871a36e2640c46f1cc117f62fe85a898ff0234242881498fb35f40b04a4780aa291a63bc667036531ce43089139de22e7247bc8f710c1241e32983e492033014338824911ed1d5e6df875691ff19cc70040c181823b4c0d948f7911220f40d948ed8cee101a470c0dd1d71237e3378e7e858b369416248d580aa3b5a417c17d105d23463c78e48919f19a473948cd80123a52131c06504c5232e0c38dfe82a7))) (q (q (ReplayFast.packedGroup 6 0xb64308733095e10fc01880d5010e14646a183ab02ae02cc0168bd917122e2c01f8c71184e339c6438d0f03ae32dc03c817d07721fe43fb8e1b0dee21fc0c98b9d07e60fd410a821305c60b8408e83350fca11843f0403f82ae183c01880d5010e14646a18c810fee1bdc34b87f91c3637746028c4501ba01944308733095e10fc1d58157005a2f645c68c8717fa022401f80d302de128401f864d18fe1c62640c733087e323a613cf2102ad3016257843f01aa0eac0ab802d17b21ccc68781e919ce3bdc638806510c2321c78e8bfc90c3021c01881570ce618d434a47338062035404385191a8600b45ec84151ac23c0c6aa44af895e055a38fc0651b0d1c661148f3c887f055c7a98d0e810f055c043843f1ac11a5e1d580d5006209141398cb7091319c40d944458ea61d341508e9e810f055c307802d17b234bc01583b702ae102c1d580310ce603540598b89171630146a1848900ce019465b8c7102fe19c46b387f90fee377470d86f710fe2e740d9886107ea343c08e82e1048a091c2978d6103c61f9437984451932118434b8d550c8e3cbc6408719032a1ccc38f8086891334bc6028d43005a2f64015840b075603542448c990c8e321c5fe80891ace1fdc06a8c270061359e2058c8f87563d3a643ce7b0dcd309e76780cd04e632da244c48902ad04ee12282df0a5604ea602c157086a3582257cc990913078c68743ab82ae00b46e68bd882af00b45ec84891932055c0288d6a82af12bc6a183ab188a00c433e80d500d200b45ec8deb02ae35821d5cd0f1ace122464c81db19ce12bc6a180310cfa03540348e43005a2f641d58edd1dce34bc01580788757359c2448c99039a32dc33382c9095e350c41d8c77036a091416f831f006219f45c680d10de61f1c31486a507560d2c2a1c0df055912be0168bd90a86008c0158d2f004e31140128bfd0912326432d8d0f059212bc28a8d608a8700b45ec8d67082e19947a787f70dee21fc2a183f4916b019c764413b82ce019470e813a8adf019478545438a56122464c856f116a31c464780d5196e2e7416f81351c4e150a45ac11b1a1e2e740e68cb68adf03540338065196e31c408d8b9c89130354016818d0912019c0fa81f300620354133806518e200b45ec813d188a35841d78ef50c160a5c3ef836902a211022a1cf13188912260168bd91ace150c6a184170cca014c06a88b517fa30142448cb70ade20ac37b887f173a0fd4295811b1da631c2244c02d17b2014c20b8c050912339a602c0291cf63c5245ac02d031a035445a80308a87063406a8031005a01a42a18bfd116b022476f81f304e603322a1cd67006219f406a80691c8600b45ec8029031a150c1418f1503f207cc4188ec91dba0be403c804f18e1150e018867d01aa01a4721802d17b200a4673854310623b7468781d3196e1d4602880788a87339c2a1856f9ace00b45ec8029116a084401880d519ce099c0c681ab03ea0ebc14b451980d20bf20abc54b1c19036632d843b02a50356687856f005a2f64613804d01b234bc01580790fee1bdc0ab8cb70a323c040da8ce705be1d446b3863901aa0ebc18f40d59a1e15bc0168bd9184e013406c8d2f005601e43fc8e1b01aa0abc1648ee88ea3055c65b802d17b2309c026856f01b234bc01580790fee1bdc28c8f010c1f3c8467345199a1e15bc0168bd9184e013406c8d2f005601e43fc8e1b01aa055c65b860f0cce359c0f18c9903d2339c37385188adf00b45ec80d91a5e358420d8d5508163c0a06cc0d501b214660a68bfc895f06a405783e881b3358406c8d6701aa011c2578157196e199c0168bd9184e020c02680310a2a3cf41f186170c3211ac28c88351d1a06ca28cc02d17b20094403809e895f055c65b802d17b2309c20586610fee21fc6b0843b085235546028d4284a3188c7a140d99eae03566878c451ac200b45ec813d01a9035e32d856e81ab309c3a88d67005a2f64013804d02ae32dc28c80790fee1bdc63b817f0cce06d412880d51a8600c433e8c7100da152c6f540d5804e013403c87f710fe1fe41dc8e7507ea12bc05b87e501aa036406b82eb1bae14da28cc02d17b200c420f84171aaa350c33e85191c191d460168bd9004e055c65b8c27009a00c43398f071a8619c40f48ce71e0220ec76e8079082a10446aa87511a5d184641d840b0c21055e0ab8ef91acd12866978647094111be39282ac82af00c433f8e251a8601bc0ab8e0f085e35820abc02d17b2321c697802b006219fc7128d4300de390c31c8c27009a01e43fc8ddd1cc211ac3448b8d1aaa11bc5fe8deb1c1e205422b84a90a9631c409e81571889321e018867f1c4a350c0378c869e0b010c1f14ee79dce1c342138d549c2b10a470a4e25805a2f646b08f511a5e38940168bd9082e1994613804d00f21fdc43f83f50a5639d42528d5508763c127a8cd610cca00b45ec8417184e0134015863900f239d43fc87f7094a377443f8d550e320fd4279852b0c0e15c2793c5571bd538960148e249e2b18ec3734eff8cb601241f44e25991e326240ac08d102935a6352820e8c8700a403c40818c5218643a940319ad202046b3870319ce00c42a1ccb70913074c6874031805a2f646b48051091200c45fe8f15184e35a40408d670e0235542a1864318e11986012804d00f1190e0b38e248a87) (ReplayFast.packedGroup 6 0xda4057823ea0631bac7a2502f871e0d2a816c11f0bb20582815c90f10ea0e8a814c5a3092d409e1b18105015e05627b0c6b71ec106860d08632a04b0d141205023857e0902810c1a103e114461508510a03f06640fc4f958b923e52622c381188914063c88500818301540604fd58b5a13ea7c8c6571f213b7e1c08ede9f6b17346d04fa18c9a3f523d3c3570f4d3c0625f8fa0993317647da4bfd8bbe2ff2457c36319311e4e02a8f008d371e4c34d48658f2622ba0a4c79310c9036e0a480daa02f0a3c80b500f8bbe403a307c37d0c1d3d1e01a8f468913016c2444efb8b6a3bea70ac0471c29198e1e086629b2f0d4c6cb4da99b5239727fbc6551fed3fd61618ff49cff195c73f4dff888637fa477c04911dd40763ca836d08821b1c36085a909d618ca80cc3831afa35dc80c501b9dea39041d250198bbe403c0b087590216157a80bc3950dda06f46e350158b5e13342fb5013837e01740f9501182060562807c3830f7140360858c7c9d6f06e475b460f8bae183a7b9c5d706ee1d7c7b983a29f230f842e48f90a01717442fa500980ba09ea803c4c70bf1391e7238160a00b176408b8160a0070a2448250018ba61e442fb8501116e1b6c6be847b0166058a542c37d15093ffe2fa8e410f7103561c680d486730d1419c8199047531c613c827d011231c27fec36310c20b527fdc3530fc13fe602382291d3d322e1cb8c8a9fef010411b81a885df120c24885a885db0bbc19582ec9feb037c2374c7780a231da73fc0471cfd3fce02f8e269fe315243be4fef8d3a3fb633e86ee8ac719442b14feb8c0e1f527f4c0051c1d3f9e0ed82d69e7f192479f48cf80b6233a7f2c0350c8e064a7f1c0671d213a2e00a8e8a9fc318e47304fdf837609da7eec4271fb537a66f487a49fb7122c2004fd98cf61bca7dcc40b00f13a067dc88c88ff73a040d8409f813e20243fd4fd79b1a064a7eac42b1cb539ee32380351cf6064a7e9c267019d0306129866b094e03027e8c5df02c53f3e3f38fcd9afe0e7a70ec5df1c3a35e4729403b807627427e5c19b00fd3f2621b855e8f4f03dc3d34f0d8d3a3c327e3cfc705120a1c4f14fc793ba0a2c4fc4fc58c921b4c31086949f4b01147d24fc38ce61bba2aac67b0aa93f0634e8e829f7f18843694fbd8ca610ec24583e48143020c0504e799cc239e403c484b9c36212a7c5c5d31f153eee0288d9e9f733a0403c4fb786ea0e7a7dac11702bd3ece32986510a3d3ec642c886e9f5f1e6c35185a89f5b06240c382769f57049409580209f5315842b284e50aed3e9e27285690a413e96168827e9f47082413e4fa18b5e3d0a7cfc7410e8e18ca7cec5d108c239042fa475d8eba1cc43c44f9b8c46185c3a94f9988ae113c33b8dea88c30df42304f979be617e27cac159095a126a7c9c3f908993e4632b84ad1e7a3e3e05581589f1b168c2cf855e9f17058c113cdf30be90886113832504410e261c483970fb9346626b849a978734645e184111a653e260dc827a8f4f16d439d87a71cda368a7c3c69f08d13e1640a85a882cb0e0c0b24f83837207ba7c0c351050a3e0213fc659035109ee13f834104f51af62d78de90d793e060fe82229eff13744084f7d83720c427bdc12104f132063dc873319013de614586bb11af130446b4f778b66200a7bac75f1b413dce6b887b89ee309f40e98280904b22444124f6f8b6221da7b6c4ed01d13dae14c834a9ed307f405e82589e3b3c744844f678dc63d961c185df0f75330e65f87a919853d8e05e843f84b210fc25b4eed8c463bb27b0c5b70f493d7e3c887610536219c3dc4f5d8e4e13c2622c28718893d6e39485429eb31e2439987b882cb35e40b24e078166381a423c259104e211a3dbc6e30f6d3d5e2d685f09eab196432a844088c317442304f5383fa0a1c1114f518b6e1af27a7c32b056d3d0e22d847891af0ddc37085db11ad3c862f187ca9e3b227427d4f13838a3ada785c7e910c53c1e1bb8ce78bae339a781c3770f7134be2ed8d2e9df70d5c39d87a29df30cd429b4ef783320a8c1694ef58bba0e0c6974ee983320b4a773c6790d293b7e37187ba9da706640f74ecf85420b5a764c59f09393a7e3298f3c9d1b36a43d14e438eb2042c1884e25837e0c2a70ec5df09410eae2da878907561e8a706c39d1baf36543d24dcd8b4612726e4c45b08e5361e14d8b8885d306ac1744b8986ae2e243d14d6b90b2208a6b3c65707c935862608d6e9aab35dc3dd4d4390ea23f2697c6e10f75343e6c187a299cf1d7c3dc4cb78bba02f40b24c9983320b52647c8dd0e29321e272855c99031ce43c44c7f88b612da638c0670041311637188d6984f1adc3cf4c17913e17c246bc8d70f75301670284b697fb0e0c3dc8bd99af2058a5c6c6811d8d2e2e37487ba9713372415b48ed9b0621da44ac7bb112a12da430c345047521261a0823a8fc316d439a87a28e671fbc48b4719922a136c4014697870e09f2281c5030b51183e3b387b8895f046c17544a186fa11863b087b8887f212444b43ab8fde242219ac8ab12350b8e340831285c324243f7878c842b11a42d44213847205f610386ce82df011c48341578ca21d3c31486ce823b042c3ac830e81ab06e413b40d38e6e305a043c06d1c2100fe32386e6806310e4476402d806203540ab80870a32350c01686711df5)) (q (ReplayFast.packedGroup 6 0x36463b28d90a31f045c0a04f5f9afa35dc7e88f6501661b6c14042e986fa0a6c0a385df201e2ff47af8917016607ec42c82e904ed4636390877aa1770e4485d518b8e720ada8c4c6770c65461e00280cca1f70e3c87d51858e423e6c3bd5183837232128c0c1b901aa09ec897c345225d3dee1c681b905260c6c8c088271236403c7b287590db63dea8c0c31b05260e0c2ef8fd102c202cc085917da2fa0352845c15f02163df475b87bf211545fe1bd88551afa0b9c0ae81ab016609da8bec3451d6d45ee27484e7055935a61368d68a2f30c348bbc1ab04a93a661be87671d32183a8bac2ff04ed45ce6be8fd084b735f46bb811d068a381a12bc25b065a095a8b8c64f047945b68b68d90a2df063411e516d9f620e6a703c3831c0d40b61bd902ca2d7185c3a74d6b823e17641758d6b02c145a667e8cfb0f0a33d28b3c3771a5d45961a8821ea2c7352c8b0cd4d0f0a35127f3cfe705b5457e82581f4a07f1bac81f50678f2a172c2f58da506ce0e4c1508f1f1b6a1d1c7cf90670dda410a8aec2d7008a0b527e1cfc303ed456e0078005016145662ef838302c1455e1b387490b8611027e8c3831fa1041e1ef81071bd93d1e2058f46a2ab3b3403f51539d9a397a8a8c39f1afe43028a7c73505c145361fc8454a29708240528c88a29307ec140514786ee176c1cf8d710941451636d80b304f5450e2b484e522830f546f6513f82523c4a89ec6830efd44ee035827aa15742ac3dd512f8f7e44ba89cc1b903e144de0c4818704f13f8e2f387ca97b33d941c185df17b13eb613e8fe304f121060658fac844b1e844208224a26b017474850cda19a4302899c6550da144c60de827a9e3f1e6c78f512f84d60c32896c4e50ad217041ea851ea25718843685129a1f209ea893c12902460082892c69309ad417e3cc905e9c4717047114d69811e35a2891d04b00fd42562e483652129425e1cb812d212d12be3b284aea243139429385230ad238aa88fc3350a65447627685a89bcf0d940808de6a2370d441d051198e923aa288bc823222b20640a0511382e61f7a888c72f01d6368a887c5d70ece183c26e811b1df1443648187a4823b177c1c18d7d1aee0472885c2d30cb20b5a712c38f1c4940be150902e908f07f442341a1820a3aa416c82a5034144261ac87e088e713e42c58472a20f07c40fc80611bf54416834834aa207246c41390049e170ddc1d041ad835e06b47855101896e162c29b50c78542431a87fc4fb0b063b7a87ec68f0e2d43ee2f4812d02e1211e3728846a1f31a0c3bd50f782160502849c0a30466424c01050f58bd63692870c67321c143ce3b290f189ba391e2ec8e46a0ab080c147823a82d705ac094812320a922562ed8894a1df01740308276a1db0d14160823a8f6f0de43db50eb87d23bfc0218238834b0d8c0d290c8a1d3189431586eea14f1d6408590a6a14b0e0c2ef90a51ec930ce62a8bab027a30ca873c40f177543461c190d0a1cb0a84185504b80be412a822c77f0f824112871c05f0261438633a87caa04f171481350df8696169c04a50dd8d1e1c5286dc4f10b5143662ec83830c1e047c85244798702339a15fc2bf0695116622c8478a1af0d8c0d2810105a5435602f8136a1a700dc11c50d1840609dc6e380b30db643347e84ffd834e3ff2867ccdb19ae1bec66c4ea180c23a82760c0611d8143366bc8f649c4b04a4712509b872a426a865c3931b3543260548238a18f04b418750c5822a0baa820c5c52081430e3ac810b062943062ef8e52a17f0dc41cf48b58bd60e5c45a50bd86a61e8a85dc7750f9542e643583a28f6f1d843db50b78dda38fa84dc6ed0dd641d27c0cf8106a220fc84d50b58caa0b6a6f3c19f05a522d66f388b5208542ce10086dd04b142c63d482d8a15f0d0412050ad8eb2410a5c5c5db171542ae81b891ca1530fec2b050a7a01e42966bc8160823b403c08e8160a147165c2d1849ea143062c83b4e079eca381c7e8509f88e233a2764c5951d9142763cd8207069541c60579070a13721b41d050998546366a83ec0c720f9425e3ba830e87571cd41d5509582023e3a849c1f100c207e27c2c155015e3e12848c74d05ad423e07d8101004142362ee8e52a1170d1413c50478b82411a844c3751f9a4012754c3651d51421e34e823aa10b0d8c1a282bf0471379e6f388cb00ce322a79dc6171e7522d645a88cb00d605c2841c11b028142061a2833b1d1141fe1a2833b05a941f60628020a0f7031c0dd8280a0f30a94354443b893e10ec24e507785460082647cc8f10e141d61b18d9b1b6a0a9431950738b820f54814851e908f1f9c1bf8846a013018480450718b920562837c34b20d216a2836c819028540f63b9903ca0d706ec063827aa0cf0d941509066a0d3118c232820ea0cf0e543cb87730eda3a266da8e89069541964368d831ff5418e1b88dab1ff541860cc81f29bdf0e546f7505f854a0d2a82ec61b0c2e1dfa812d02505b5416e1a58db5040e18ca82cc06b1195415e7e68e52a0ab369474750539afe0e6a828c04307d1413e00b8136a09b36340ca47278e4e18ca15dc2bb02b1412e02e8c8aa093115c22680631bd5411e1ea8496a08b15a464350438bd60e5c3e55041820a056281fc6ed0c6540f63b68632a077139c28f5039840e3d1281bc875073d40d62ec8162a067) (ReplayFast.packedGroup 6 0x1e5c3eb4b3d969e2cf294cc1e103ba4a6459e529b8e022d0433e8b48a53307840f28b4f16a54a5e3cd8799030a0efc32d8632a52b1c0c5c24b4f8f2a1e5c3868b4f0c1a1f52949cb6916b6104458a46378c7218dc5b04d8d8ce21e4c6c68fe4a52308640c9528f801e11a25f0c21917c14a3632b8d84a517133435b8de8a5131aec35c8a56a50f19cc33f81f282bb0dd41a7829b073605744355175868a45d2805c3770b62402a280c6e30a01211e05e8846a50b0d6435c8de8a1371e5c84d52838ba616c48ff5211871a4842733c115222e394a41bc6471ccd20261b18d9b213a1bca050c7930142202441b528188c61272743c6711d0d065e01a81968b33168c2cc851ea4ff1784643527d8b82147a733ce6707a549ee2678a409b530d3c14586b91b5145ce08a837b2425446e2df81589b0b16e42b38d848a533ecc367879b0a513a6614d8e98a17b45cc1d150378516446a805c35320163d5e81b88c291eb23d485e446d8e6a16dc3c784dd0b9a3d5c45b88b907a2360c27c87a30f3e0c9c23688109baf0d4c14586b91bae446a93cc4c70dc20e9493bc71311ba22f293ac5ef0fb949c61459271223549ce1cf9271a3f221ca937c6771d8d390672085f89e8b1b047a25253a4a617e2936c6c70e8a1102935c38319cd49a61a7839ea4cf02f460248678f2207f44338ede9e3b17342fa473b9df61cec78e507b872641ea818c20b20612e2e1c08b8aa3470aac8d15265805200ca800c383200140762e5901c98e344dc63848df80b6237a6f4c5b11bd132061bb8c80a4c70d9484790a105b50bd617a8f8c9ffb192c7fe4d558ba235542fa44078a96101a901cbb508322f32658ccb124063272930c3590f45490e3269242a4bf17442e989daa4bb0dd4802525b80d63ad292ccf5113c5489e91389c4880f01b42035215a42a17da828c49520a118f6106863ca04b40941f1523da4762ed491e8bcca4af0d9c2204c17982e246a6aacd55116d49562e88f029c9b17441bb8e4ca4a7392c1d15251802e0024058524f854a21ea920c185248149362e58440a4973bfc228524986ee1402923c40303ed41061b290409c4313a47105245883a345a264c9490992250a921c0431e7948ee91d8d21082234ea920c189047548fe91d8bb5247b103c5de523b882e10746894f0b86a63c2a8fdc365211e42848fd52398b5e16b452842bd86ce1e542e5834b057a110291bc219042e2fca8fed1fd138548d62d68f9ca467193479e4c6d8eca31b2434c86910e540960249024a4631fbc3c550ed86c643b2917c3671f3e11027ffc5d11ffd436e1518347054a436a916c36521420b5c16a8185211d3b6676c82d8a4430614910522b92560a144924e2185463882113c5d3044e057a914c3750741489e4fb902d1405143e2d885af14ad140e2878502a0b70d8c82d522589d61dac2af509fa13e33da911cffb159d48860c381eea43f34c46a28417178148761c887caa437194c1f050518ca6414290cc33f066e0b6a90bc3910eda46a290acdf302c1484e2e9822702c1484681e87ca9c931e5c1508e48a04b0d8c0218047204942e66be90b8a41f019403390e4a41b16c42d78a92a41740b450f52098b6216bc57852079afa394a902c36520ef36d483b834a996309341248cb0a407094c66d4e8d8c46185c3a64dab86a63a3263ccffb06a636aa5f3cbe7043a31e2900c5d306ea47fe2fb8df302c547f67a889d8960b16c42d785ad160947ee0ac80210b2e03a2885c2d70e42424688590909863314c5d3813d186147e644f85f8a3ef0d441a989f0a09f003c827415d86fe051c0ae50fd899643f28fac3771ae6339a8f9c62f0c3a1d4a8f8c37f200947ae8f5817085cf01ac2ae424f822e445c802415d9afa2154419815d049e0b9a8f7c4e52031470639791c0a3930dec8e446598cb21d3a8f6c31b063a0ab28f5d1e5069547a632481f0a193066c8644c73881631ca8f2c30323c945b61b8916ca30f001c8c351e7800e001406547279b4a1c9c2d451e581c6478e39482ac9ad70dec6b547338e661e2a838c36920e145fe08a917ea02317141b480a9202147860358df8a3bf17a477251dd871a096a8edcd7d2009471635c91c4a3b30d3c15b51d78d72365a8eac39902f53b46022823881873b4406151d386a61e928e8c6450325473e27680e9068e16a2735c6811cd5473607b8da2a39743043b091c99046216486251c783fa0d5440051c58e6e1e82862c29b2189470e30b8655220d470607582b6a2070e0c8818ce69dc7001c77150a781520562158c38d03720e0c2ef8eb7214e0c3210fc83f10020ac410f4fb1a17e3ec417651ad833646b2420c019002621028dfc36b069546ce2e0849f236612728dec6570ea546ee11c869d0caa1b3a36fc6df0d161c528dcc09108d146de36186c9207946d600b8011019946ce1ea84d6a36318643a751af8b8216a424285268e4b1c943a751ad815a08e28d5c72b09da0ab28a8c38322a146a6154830ca34f0a3c0dc838d21a1469614781b9071a371a855c3772155468e27786a8a3430c7c0f8519f8f320aac1a54e079afa35dc7034b898e7616d407b8b88a33b0d3c8c9519b86ae3d828ccc185030e07c28bcc333053245e28cbc19b015a08f274cc11b1d314656153830ea2e745cc435519386ee0e7a8c8c86b1aee339a174c76105d1)))) (q (q (q (ReplayFast.packedGroup 6 0xa446e8490182f21f5a47bc0af0931237e306844c91931a0c4a148c18d6e1ae44c346398c72332a146c5e10ab900fe10b828d007d212e1c38e6e8c831904948416d802a006c0b6428d90960a3237cc39123011a0e34186f88fb3085c5fc46f9877e0f043ec86f92475221e2f385a8906f00d441b47d9877e0f0420586250c3a48fc34a8bcc8ef313dc159899a8eab174c1bd92148ea3107487347318c4a187434a46f98c3a102c31286948daf0a841b18ee88d07102c33dc015001a01fa0c0c18103062002333c72f0f19181630086051b49196626384cd135d18fe3cb85e31b4918e666f853118a518de34e86a104f9181e30b8fbe8b430d6435c85b10f49166e32887a91d79144e01e8d8e8a1b23dc0bd41538c7e054a217c5211ace148a1dbc68111810b2e2f787d485931e5c3ca87d482a700bc730413b82fe1c6c1728615107a06da050c0a103a204ec0e68b52827702840e681cb167903663cc87970d061de2050d2a103b6028406c8b3516721e543cb870d1fd62cda06cd2992542076c06c8b13014204ec58d8785163a1e643ca87970e062c643eb831b122104ee09d92a081b34a8409d80a101b2054c20b92a103b60b24384883b1dba0144286879b0f2a0b2c3c28b27076e2e1a165c0a101b2054c20b80512542076c16487030e1220ec76e850d110e3a1c2958797059610bc3be867b06324a547fb8b24885f1e6c3ca802d16520ede11b913285971e6c3cb86ef25462e42164c41702762d2c3c282cb25462d320a9c0a12542076c0a98b450f2e1c0c3848b7d16ce3fbc5bd42478c721074792415381424a840ed81850276054c1df865b252e091c1db82c8848f091c386929a848f1e6c2d385a10b362d945ba8e6b16ed054e95080d910763b7405081db02a6091c20f841d16ad091e46f8b3f0e1a2d5a0a9d2a10276036441d8edd106a377402880a103b61e6c3ca8153081610bc5a08b550a1a1c240158fe116422dac2358655046e1b5a0a9c63702a6107479284f30c1215da0a9c7950f2e2d545b0878516c6181c7f8831b0fb1036602880a12542076c06c840b083e107420b824702a60ede18e8b4e82a7054c59f82c91685054e5238d9f076e0b245aa815316bd0b2616488ee876f2dcc5b2851916550b260248349067a4aa2123cb451b3e2d6206cd2a10f321e5416492a103b6028406c85130c6e01446cf8667036a0b7c63b82450e121be43c2873100560edc63b8289048e01446cf8667036a05fc3a887f91dba37747f086591e491cc63cc879716c624445af46f98f2e03445c746598f2a1e5c39c87350e62218c22e8149122a1edc57c831d15c5144e3338051036a0b7c3cc879702762d2c3c28b4d05961dea09dc7990f2a0b2206cc0a12542076c06c9297059604ec5a542cb8f2a1e5c3c28b4d168a19ec5a487d50e02181c5a1413b8cb61e643ca82cb0eaa144c5a240d980a202846cf80d902761c345b9413b82760282164c2cb0cb104ee63b82450f2e034206cc0511b3e4a5c02480a12542078c38480d90cf62e147de8b7c81b31c240288d9f252e04ec33e80d882774a5c3438fdd1709036694b8c77048a1e5c068868681434a840f181db25322d1c58a8b3b014204ec16486f9252e197c33e867b16d22e0c3368b3101b220ec46489011659036602880d88df30b2405092a103c64a6458a8b3b00a2076c5a3879b06920d0c3cb8b5b00562afc13b8b2d0df2197c7404abfa542078c94c8b150592028459d8051157e240441d8edd0a1a3c5c591490180a224045c1866f036a0b7c1314abf8592028495081e325322c5459d805116622afc591850d0fee1bdc4808f1b170524063cd87990f2e19ec48886f905be240255fd2a103c64a6458a92a71661240612281b0859304ec05092a103c64a6458a8b3b00a2076c5a38b811b3e20ec76e82c916b6237e015875085932cec0288b471702367c41d80d99dba143459180d916f104ee95081e303b62d1c5b8813b0e0a2e0209dd2a103b6078c94c8b7101422cec164813b00d219f428c8deb252e115c2b583b30f0104ee0f1929916d204ec94b92a311be2e0a09dc1e316d219c494c8b1500a20614312867b170619b459888df009224043a8813b0fed24060328025004e2c8c7528b2e91bf2da458a8b7116b600ac46f42c996762d1c3cd834906861e5c13b8b2d0df2240433e8b6881434a840f19299162a2cec0ed8b4706920d0c20580a116b64a4c20d8b7116f2054c13c8b8104962cec1a18797068e38dc3318b31062a2e0c1728ac50dc22afa0a9c79b06920d0c3cb867d0a3209dc37c40a188164a840f19299162a2cec0ed8b4706920cf432d929701ae100432f846b25560b245b4841516f22dc428a81531fb62c8c58f8b7f047e086c05088ef165a0c6413142c981ae4a840f181db0b36169495288ef05960b243f58522a5574a840f18b310816035c0f19299162a2de428a813d165d4aa606c8fbd047d4a9e09e814d165d4a9694b8b470cfa2e049528b23046e1bfc5bf52a5a52e19f45c08b4706920cf404b823f1fba1c145b852a38f321e5c3bc877b0a560b7c48941658bbe0592489c9131d0d46263cd87990782462258fc025004e2c7a09dc6f710fe2e740d9813b07e939862388e6096b32d9c5ac8b7d0cfa4a5a950cb51253f1e543cb860b0fa9239e4738838a53b020c0604b4f8f2a) (ReplayFast.packedGroup 6 0xe2c7f14445868a0cec16943c3801a19547e043bf80123b2a00dcb8b1af21f9a00ac75f19010036464800d128217bc00683bf003625bc8058969162600544ad85e902f50056805896906ee1d7c58e8fff126616b400a895480371e5c59a8da512462d5c2f385f90036256a1dfc5ef001a172c3ef401b9be6497200ac105164100360b9800d0c0a258c312801507860efc00d892316ae253c065847b125e263c372837f183e13542e480af093e4a0c3668968803f0e1400f43c5862e38c21e0c5d11dbd0e061c0850082db0e1c1488dc6816347e4486401f862e3cd2006c60508e20d7c2ca85cb001a11041e28b630c56006c058816d003e083a058c5950f9e02c430283c502e60f020b6c61d0c5e0e14222401f8b2a172c00683c50f9e0f0c1df849f016218143128015052605cc7488f890781003605885951626172c30283c506be2d8c312862b003e003400d848f02b205cc0b681090f9e0ed41d483c105420d2c7c4820e8b2b24a43028963016212f42fc88b91b0616844b444c98e6a4982238c4d501610f161e28b6501610f16058860509ae11c40b98b630b8a369430283c3077e0f1426485ed0ad23e9c28f814d0f52374a264c7cf08e3171405884bd0c0a258c315861d07860efc368849f029a2ce439785f91172360c49489690b6249821e0c963097a17e445b8d77078216b4238897b22e626a2238c461133e406c4bb43c1937611844d143b1876a0ecc0fc425b8702219a058c9290c0a258c5ab80b116c62cec05883b1077e0f0c2ca849702e605341e080330c561874368847104b61ea459c425b8c0a258c8f985f9116e0ed43e783b3075213244aa85ad050e096c49744c9877e1de4662425b924625bc8b9825b127111c6315861d0da20c7416c8b21188d0f06315861d0da20d843028963001a06a45908955124616b48b987a915f224e21d8c3c3077e1264336849a816318144b180b1099211c4315861d0da60ec405883c1077e34d468d89431a9d0ec605884710cf60ec2238c0b10e610ec64c286bb135902c6315861d078200341df801b0cb21b4c4a48451076200cc0ee80b10c7e11c437d86ff199d11c63128bf519a6086c238463f8c4a354c5b98d4e87630ec44a486590c4a1f3c31f89871aa22ddc4c886e113112dde006801b043a02c45f849878c7e19643128b770e120ed466944718c4a0efc68e800d0036261c23880b117e92dde37d863f8c5618743698659076633da1d8c9490c56187436986590c4a18fc6a98d4f19ee0ec45b9c70319a1252632c8949077e0f04227862b0c3a1b4c0f58b72967b087410b8cd09293003400d80b1089618ac30e86d30cb2102c30289630c4a0f041df8b3d0c7e34d46a98d1b17e62f14334802f129224a44b48e7516eb173c35e4b3d8cb218144b187cf0bf222dc6bb896f16ea118449c8f7b16792dd64a4896f125224bc2e886bb18892dce3128d4716d3333437f8d488cb3181432c896296cb181426a4b638f2a1e5c30287d49287103c4a14b618fda1e925a6c34916d126c6209841f1761263e49780bd124523de2da84dd01ee1cea464c60512c51de666a8779185d2306829925c8cf719ec5a647c999ea33a42078cee8d070dd481b46258c4a2322336c62b0c3a2d84369463f9182263c35d89b08c4b43a43cb8b6321d218fc33686250aee18fc3cb85c51b4a179c2ba4625a1d20d7c1c587970c4a0d2c3e490e9003618ac341820f02e609ac31f866d0782007c00a83c50ae2179c3df856502620c6c09047c9a1d21e5c47b46258cda43a4341800d003602c43cb862b0c4a007c00a862f23da2d942e2856920822cd46d28133055a1f247be86f296cb2d94315862505261bca5b2d0e90c7e0e2c336862b0c4a0f0400a83c5003615c42f381730f7e032c2b286f322ea37e2341d0e90f2e18fc4648b6521d21e5c34188f78b8a1f146d2468391ee43a4315863f0cda18742b885e70d0643a4336863f06d218ac31286f305221e5c2b885e716e52326874863f11912dce1e28f851b652dc62f787de96d749dc2fc4b69814208ea5b3c3831aa919b631586250dde19b4302879716cb13545b1c7c5167523263e28b648d072c4c367466d8c0a258c315862507820efc37990e91192113c22681d903d607b45ab866d16c617ac5b2466d872a1a0c1e0801f002a006c0b980cb23021efc098866c96cb2c4c3ef466d9a9a34c4654866d18c523de1e183bf0b9223da5b1c60502f5212e148884a96c3171c3684b5f86a63d825adc34f217d2d662d8917296af131c4a74b558bde47525a9c4cd24f52d361e083bf169a2f0c2078b4f882e2eca5a6c3c1077e34443a88d329697045c9094b49812e3c025a3c5f506a63d5a5a2c3751ead2d0625f85f691db23b445c4b3f81ee399a59ec17312452cee2e48da496730efc1e285c10a4d2cde45b85f8966b1e5c87a4b31828a2064437839e965f497408b9116965b13047a14b2b9a861e3258ec37716392ca61b68158964f0d4c8444b25a29e3fea591c35b15f12c861df83c50e92170c2934b1f8e6a36aa58ec34f2322464a58dc29b0eca35aa58cc53118d52c562e1852096271e542e58da495f30a8418b82d695c70d4c85f4ac585420c5c1c2830a957f02cc0af49af87023552302c9af0f2a1812523ca470962128c6034a479956129460449af920218fe2df863e9337)) (q (ReplayFast.packedGroup 6 0xdd481b8c7d1bad2eb661a813d17592cf659e8be49cf30e448974e4f850a393a117c0a1045d26ee2e489ba875b0dec1d64e75869e42223a8c4190ea12df619f9174908f0a1c4234b1383162c4a1e7c567079d2dee2f48b7c969b00245bd43c5870a0f122cac5b90b29191e2e3926c832f191c0cb49398c963af2243c34112710236243808c867b0cf45a64e6f8d8a40e210fc355043d39ae822877a835b05fc0d6495581522552730c32b22f1393e1b98f809c97486c8124e3786aa4712706c34f22d938261bd91ca9be70a2c8eb4df18c92470a6e9c6491ff936961bd90c492730d2449c4d9f82b63942462c5e71c7e2e1c5bc489785521aa2175c2eb064642fa21fc4e90a410c961b985790afa12dc21f8897064a23126cdcf570be935ae3ca91be999f0e541a542c7858e3eda622c88f16592fa670e8935071a24ac5a2c2890dea3d9a59cc2cd063d270637a9166937f02f437284c1183d26e609691de931736144c549b787321f5a4dad04304ce322a4d3c18b030a3c3a4d2c31918890b1e4358d7d1aee0b1a4d0cddb1e39264e667832b1711255e2e98e52924b1d943c443ad822a43ca163cfd1228a3d9210ec3ad127a2fa44ab8319126a0dc410e82c7124a0d444c9839b10d635dc4d0897d1a6625ae230896a934324d4009801d02f6247c0988d6a92af0eb410e8be90c3e18c43a7831f19020e441c6838f12d624ac48f801b1295087610e895712fb05d44af4957843a2fa44ab897d06320d9c6998d9f126a25ac91a895092fb2fa41d6831f12ae08741c78c8092af369410e8be9075a061c0c589650b62402c4b58d33072e0d9418f893110ee2ce44868759113e0c5478e812d12ad25d61ba837112e9087648f8da517d20eb44be831f134208740bd48418ba60bd62d885f4843b366c1ba821d2112255a10ec931124a17140c28d850b2a17842b3814d029e0bd44b2884104390bd60c48795190208a417982f49343002c00e8109134224c44a8873901ee182c62049a1875a05ea4c0c99d01ee26da4becda506ea2fa40c5818506320d9416d8d9f01d6374c4be8981022a26844da8b59136d26861ba8c79137e174c5ab4981934231e44d3497d990225f44c089a513420d442e98b45155125f61d6811513720e544be83a3222a21ba4dcce1d138226e42d691729ba70dd449a8951022a31e45ab89650bbe37463e6896a9b4b0eb449e4d9f8316061408282da849b094c1268c9a9b370d3c1a8897e9af317443dd4d6b822a182c6294d438f12350c1d14d67889e07b42264d558b6236aa699c797072e36d263dc5db21552106420922a843b1cdc10e8d9697d348848cc83ad0016004c03f844b132632ea594c5cb16512f8e1cf8d430f15264e49e828b124925f65f1897d0516264a5f1c2870512260a1d6c3a90759265639b899492e71cdc4b949978e6e265a1d6c625075a36d210ecbe3043a086c63d4be397c608645f449999332267439c89b693331cdc39a899899bf123c11c4cd58d9e4902420c38d1081334614d8b88999f3bec487887524d132063ca836d1b6931f64358c778af231f25bbcb77074509f61c6820304fa0da41a582a705520f0c05180a9004131c62608c7e98d7133c2638a42988b06e4718449fa512279c35b89f0887b135426b843d093d306e13e892904ed2fd660d8bf5188a31ac11b90b098d70e1c31283391b3531161c386251b360ce460d838704060d6c3128bf5213208dc16c8651188a029c05686c512f624bc4a190ef250d31165fa8c1b046e0b6432883870c4a080c84c86cf0d3a02a44974c1b8406369a604c6cd0fa92fd6101862506b60e1c0a6908506952fce2538aab0ce611325f8c27d226e253a5d8cfcd02c12e463669032971f1e3c2da8802970f082c7a24b8589b6149a482c28512092e0e2e68aa897031ce427d4b7d89da04942af4b7b802e00444cf4b798ee21dac2534b779c9617d25b9d0d50012397a5b2c3531c192d8e1b685cb02063e3a5b0c7b324e92c866d18b2120090f0e10182771b660f0c11c4b5786ea2d4688b81609677499c3f34b398e6e23d259ac11721e12c8644e8822963b00a40288fd7036908be117823506952c4e33a8729094d198626088d0805700ac20d80511cf1027e041809f0cc12be60348e1095571a7433e84a6955316b42fa49bb87b202ac24c49ad86a6418a4d4cd9515c50f3e2f083ce8e3f010c82883e90cae1102046c69f011a11a2006c00d0e3d268e0069210933f00349164991801a498a4c7c00d20b52626006922e930f00348504985801a47ea4bdc00d20ed25de006920492df00348474969801a46da4b1c00d224d256e006903e834300340d04955801a424a4a7c00d20f92526006909a9287003483a4941801a3a2249cc00d210124ce006903c925f00346384929801a3f02491c00d203923260068faa90cf00347cf4779801a37c239dc00d1d1d1cc60068e828c67003472744a7801a18ca010c00d00411296707862108d1128e2518c25094a34fa251c4a3094e306a17bc06305ed1bee2d885d116c1189694f86248cf716d439d466d807a0f8a32cc6590d721adc554465995c21aec55546438cf207ba31fc6490da118963128b508c5f0144321462b80fe00e40ac46258f2a1e5c1d987d68c3b018c79b4605807a397a2cac4e50ace147a280c00d047e08ec0448e0888e3) (ReplayFast.packedGroup 6 0x322a4d5c2090ef126863038f228edb0e443b687ca933b13ac83c496da08613942f58c8b1342157a4b3c6e506fe3da24b0c37518f1254e04b894d81d62ca2495c5e9094e05c244ad037112a21aa256c36d095a3e444958b288157029405580209243192c3248e828b33166424c44bb8d7231f217ac2f5133a12ec0b98921129a131c4a3ce411de912b602384ad1d3e3a0a25dc2f50f6612ec3ee493f89ca17144ac874922ae04148208e2b0a4d24ae8288e8285eb12ec17a896090d30d3c39c8869073d0ee659485cb22423a0a17ac92b0b5a254c49585af128e0ee4272892b0b560bd44b3893f06da1e545b1864712da179c2d4846508c624cc55589a38bce13941cb84a7208605c48ef89a18aca15a428c492b85ea259c495893f8f9e25b2495c92b127d25662e584e50e9204142b48522925724ac59843b98772256217ac99d05ea26742d889a3127e0d4c4de892b8b9e25321dec3970eea431a1ddc4ed024a03ec6d642f58ba6051c1dd83bd0f1e16c440188b905e922560dc892a877326744d589b3163a0ee449f48938b62268443b43b9821622542e683b9077625b464580b3129a401c2638892966317d44618875077a0eec5988eb9065e0c9c1cf4b3186620ca41cf4b1d935626cc555c4bb02f526f61de83bb1b360cbc1988eb89367045c4d149ab933a0ee41de85cd0a6a229c45d900712991c7e1b685cb0e3e2ca40238e7f07d2194c7414979869e25e24d3c03d1d3d268e0b989209127224c25a499d897625824cac0f713292666231818892ff25fc38b4997825e0c42434c86909f9265639c84fc9323438434a498d8bc23b72414c5d91051262e7638e110c2e00141f2498587ca16524bfc6ab0e5e3a0a4bcc0f7166124de26084b2897712ec0ba8920925b07a40f38456912b0ddc44a4927864612ba3f9c8750fe63d3c1cd4895877a0ee42eb875f223e339a341c4c1112912ee4bc87cd12da25e43e9893f129a3bd448e88750d061b8485283bb0772177c48c87f1097602f408a892d124e469c49b497992ce25fc4bc8984931304146c2498582f225fc49f837506a62ec43008147130a0eec1de8b8f0c16045c4c0886b12da25648f78952930b21b44c0498386ea2ec24c0c3531f6d25fe4bf85dd129925fe3e8893f0bc6182c1a98375211231e45d8895912a6042c08a8ee50eea24da4bcc5dd0bbe26ca414c11f0a6a22b4414902c92eb1d941bd811f1c8d25ce08b853492e317a464344ff86b63a1227ec4fd0af613fa4b7c68105ed25ae1728b1c92d30534768810892cb18c40b84963a0861d54739495fa082041415083650632379c16980a1205e022c4af87791c41257e15083191bce389401042fb86323b3a17cc2f905f63e324adc6c10311255677d867b121a160c44f8aa892a316f4220494fa46e2cf24a2c28f01a924f61d98bf4918b0cfc6db40138d6e004a02ac24900aa06c2328c6510d3e0622005c00b118924d60058aaa9267002c5bc493180162fca13ec00b04f914060058500876f002c1db400d80160032491c00b1345247e00591889203002c4c848d980162622464c00b13091c9e005872690cf002c4b747db801625a23bcc00b12c51d56005895a8343002c0d0463380162552318c00b129d18b600589328c3f002c49144a7801623221d7c00b10cd087600587788317002c31941898016129a010c00b0041061602c8f1a8017002c0c28189043a0da411c861f001606140c4821d06d208e4057818b1902257c4a284cd0bf222dc6bb83a912d5062e005821d0312062c1d78d6b0fa605d449e891f17d23742313c5e11bd50ebe005821d075e187e005862d0c3e0da40578cd4875f002c10e8189030a0da411c401d8d720072192c4c70dca02f41929200874f394c6bf8d6c830f16bc3aa401d898e16c446c401986e2375a009c5b716c9002e1da800b074e1f7a005c3b5074e1f5c00e8797072a3c9400e83950f2e182c1da83a70c4e187c0058189002618c40c5801902ea25dc4a0874f029e061c4d58979133a39d44de8d85130226646204187874e0ed43cb818b0c4e00741ca861f0c6225040a781890032004c00589770e9e05d40c3898312e225fc73a8993131626320c3c3b505061ae449e891f06ea24c200ec3b5074e1f5c14183a71c8600740c38ee912ca05d44ba8353074221ac4368d7d1b060ebc2bc85b70b6a1f6c4a2902712a11f6e3ed87a1128a1aac05789348fb725cc7298994875f0d4c1d0886d1b062d946d586ab0e5e24d40a680af134e3d844cb41879c863cac1b48d32803b0ed47218369030e00741d387da803b390c1d3801d075e0da43eb81878f2e0e446da401d82ea061c009801d031624041c88d9692030e9c4804f2586d236d2774c3b51279390e1da82969b2f0c341858775026524ae6bb8d7d0bbe24ac0b0497d86c639224a5c35320ca0e8249ac189030a0da412049319b2e24c2495ce43201d0e9e64083a7127a0a0c1d1886b1afa35dc4b5897d123e24d41c6892b0fce252a49acc81074e0a0c49e83a310d635dc4b5897d123e257c6be89352182374276ec4e50ace157a4b5c5ef02f60e3c1cb896b12693b2e0ce90549d7b171c22047338ebe1ccc6734305860a0bfc1a545638f52158a752c2a71ed93a3e14381929d131cdc1708e369d070db49264e818012001409b4c7d86b20a2c81587a4986b))) (q (q (ReplayFast.packedGroup 6 0x3ba60958167094e25c639d8c8887ff090c3ca90710b9217a427290110a2e16a42328463094e08740c583ff12e13b7605484a69c0f080c1478e069b8f37f428c8dc69c4b17a40628e250c613b460548ec380722ca273fc3ff03861a1a739c1090042028c5944e4398563a0a405c80b021138d6153830a8d5313ac3544e2b802e389627682149c0f0da4864419181460642702c2a71ad537be03981ee982f11a431486210ef50f0660b83c088b3025c22c4de987f6113a6e8c73b069505f611c823d0c9205f26dbc069004136d60cc8da7047a1ea483f4dad802200140844dab840625a406f8d6a9b53219c84282051ad509fe13f8ff71d05367e26883d50ada113a6cbc7390f1935fe1b68243015e1b343068f949ae732140e389409ae307146424d6f81c609da434c0f710d106460548020831f063c0c88b6489d313a46bf4d3381ee0502640c36d0f2a40bc18c90670542082489f899e98fb1ce407b8fd497e31b9476141a5872a080c6b5836b0f2a069419c909920be1b243aa8bf0988345bc15c4c2b8d921b0c0c44bf3a15a1e22222c31903320a8481784451c4a435c10280fb00412fa639c80f723b12e063728c70860f0c1c394913c96f3186c6154b658fd2218a5b0c4d10ada41ca59ec5b523a527b63cc8e3485eb27b479e413b85ea04ea0d6c2f50359000e17a800290c70bd44314a7185ea3cba30ac2f50c291f8e17a87e28fd30bd43f447e585ea1f92536c68f0f1529962268681209113e61e384f894bb0d4c1b9839b10da1e3c6eb86b903fa36a42c0821e88eb025c1e38474803b0d6400e4a5386ae4a2a51cc0af1335285e0dc8a16945306e418d8a178df202cc84548ed8b6223b44204a03803e496c1e249d58bba1b9405e87e71c0a31c23b0d1c91ca50ba617489d502ea1d824f6c00909e1133e26790dc925f03dc5c047618ec229b42e78a5c834f0d7472483170c5a069c83f476185d227543b0817514d91d863b08a65167a27b417489d514722d84538839716ca280c66a8a53202a230c43a88b71bbe080c6b58a5d098e0db43ca925305062de4514837124d2285c84c8da720be0ce40d2892f17631b243aa4b798406469406a86db016631c25b2ca5d026f131c144925281c7038c09b4b3d8ec228e43748873113e401c52e4a6f86ee0d445c582851ae52996537876114720d4c2d887bb14ca17d41a982e913aa22e44618d8310ea21dc85f8a1712be28a23f6c7ed10ed1eee3f08ddb15511d86174817313a91ba614583a2826f01ac09b4325897e1ba492442fb898e4a12174c7bb14da174c17d82e90ec21eec53687cf064a280c66a8a53202a230c43a8a3907461eec53682fb05d21d8452e84c70f9e28e41928a0319aa294c2d792010166116c80a88c310ea22dc10183950f2e051c1418def04ee1f140dc8a29217e0ca41a78811142e136c7c28da6864b0ba43b087bb14da1f3c51c8a5d05120c923ddc2fb0f760ba23b0c2fb05d21d8453687bb97d205e451c476194de1d8450185b105f60ba43cb884122e622e45148d831b3a21dc50b476194ba12861bf84c7017a4a0a17dc2fb14de0ba43dd84a085f72fcc4f6876114720d441ba828b206e1ae46eb886d0b6a360c53287a10e5e37cc50b8365020a0e9c17d8a288f77367c3b0c2e90f9e05e453685d313da29bc35c83591bd2131c52e44a18f9a29b2174ca7105d2280c00d8a5c85d329c43b0828309422cf450b87bb13da0d5417447bb9b2e1eea59ecb3d13da0a2c6998a38967b31f43dd44a194e21d845378bb109410ba614582e9147112864f68b3d06b20a0c2ef8b651472128416381b914512d9650b817914da16c45bc4b3d851628e459e8b6485630a8418c82b0976329bc538876105062ec450b83570f76080c1c38e0712063d845298d6f02f216c45364bb18bbe31f451c84a1234e28a2250c353094235c485f47bb990228e23b0ca710bbe0e0c5d88a17188228e41a783a110d635f46bb91591fa21ee43dd810b01661d6436d8761230628a266ac203051e2e42620cbb114e2310466a8d978fa6365c5364cd5876a285c4f6835505d30e1c1748cd49b2f0e1c2ef820305222e447038a53116e4052620cb65176229bc6208a709aff03f48a04d6f870e080c14890331c0e1aac8864c418b62285c5bcc8771b062de25d8ca710bbe0e0c1b28d6f14da16fc6208a6f0f2a3874514838d0542367478f834b13da07ec104817914720e8c1a8886b10da42f48558bb11aee20fc05986db02161ee43ac8c85038e071446c83af10ce1aac16d818d22c931062ef838302f228e4785835322a221ac4368a291afa35dc6c1838d054245643dc810b0eb20c540e28c7914ca410471080ab188135be538815b0bde05ec699ce1d19ab3dec5144b3d98fa27b42d089031b0635f459e90c1145131f61488bf5062e31f2640c28b13da2d1450191a718fb38745144be997d21f345374be997d2285c1a9837518f23edc532886d204e360c620cf6114a52fa61a98fb710d621b46be884f1b062fa25f9c5dd14b92fa61b483570e6e21dc72e85b70d56294c057907101d6297415c87e7031a280c1018240971f0d0408e4b79942e21b445c919d108228e45b2c17914d92cf64108915201e45643ac810b003d2cc634784c51add26f634089bc963b118c232893313452aae3ba801e937b37ac20489b380d2) (ReplayFast.packedGroup 6 0x426e1fd8070a127492c1d8508fa3d640942ad508b83220534752c1271d49421612187d4a10337ec47d4fcb80c6385c7e5507f91f619dc0fb48978ede225a47dc1f711f607ba544c1f703de193c72d437d86fa2a22173c5e71196100c173507da02a1592004c017001246d449550779e96156a83ac06700ba07da839c007033611a43109106a0cb066c0f84e778c2e39da751c3b3027d353e6a78ea29aa70e1c101835d133640f431b86ce9a9f35446a787031aa5354637f87091aa1418e11e82391f3e0d143544213842608f27e5cfcb03e13c4602e8f10a0b73c7c3985053840e00842339022a08b30ec5e0813d18c540fe8088ee8a07b08fc32a8238a073042477491949ddb27b47cf46f19dda1bc47cf8240a053467c7cf4df9870e0d74131847b109636fc6de806b0e6237e484e50258b4a46ac1a550238042064404a501d8b6216bc568501589d646ac84e81889fff049c39d83049ffb386c8e84ff7971628fa7c7c4c714693d16226803d08a93d0e1d786a89e4b165c8144ee9825e049c4024edd86e20dcc4fb4e9d81a239ba72cca59097e298a725c3e10cae392a5d6c7bf1759380e272855b00da3b926d4c6770ac1333e0cc90549763171c46c4bad9cde24ca25ac5cf08b612fc25a49718eaa002a4b7c775062123ee3278694917f00f4483480989d63e7a3a9c7530e46156a402c971014e0082256c4c7099a293a237c5d30b9e27421ffc9f90fce28d2120c207047d05a63cb8203199d054605786cd093504fe2f7817b0bde49d409f815102d224fc3ef41698ee21dac3ba83690bce1e5c27285c50b5240442f781690fbe0c7c64583ff1ffa135412085691f4e39ac4b7843d975a315a120cc6b224630ca0a8d275072e04fc3cb85e709ca17142d4901106d2268c4b69043002e08140518465025a0d2c820831f08de39640a885691e72147c7d081559a0a22fc68341518bde13546358e5b22d104fe2f7817b027e49d42f3879706d217bc1cb8c8b048248e426a81510aee10f405180a902aa1f7c38f88050ed61dc429f8549185616a474184690e5e020484e898721da412c14184510d1212b2402c5ef24ea04fc645824102a210f43ef871f02aa0534054857709aa48e41cb85e70f2e0da482188150952473c0c889652096114434486731e1a1bcc7418ff9213a1cbc8768283095b1e3447d88fd113e21d480a443d8bde49d409f8c8b048205442bb9239072e0da45b885cb0e3e2ca421e84ad1dd2410a256d27517622ca42e585ef09aa0e5c2f3879706d23f842d484a909da12b482584510ce63c347de8808895b2ca408080eb0bde13541b4873b1b520d2c1418fbd1e1a1144039901d0289126684e8932848341c43ef849919aa202a0a8d2750bde04fc12087710ed6179c3cb84d502a2028c054815516e21c7c3df8c2b1d0612b401083bb0a833fe471544ad9916412c034844f18d63d3475841518bde49d409f824119160e5c1b4902302a21f7c774843d9fee202a120cc8b0bce0da47ff85610abe2dec3ef83f907f613ac0c88c2b16523a0c1208e03136a3a72120c23f047a011439d413f8bde05ec08592750bce1e5c2f78397024a3b74095902501d609042bb854d0a82152c82187df0b963bac7d7843d09322ec46d4923909aa1c7c379828321c21144039901d027d10f6084800708d233541218f9b0de50906812812b025a3b740929275072e0da42f7852b095a201421e876b0ee23c94080873b057e090461587de9e4b0da47ad81091e86427449989210fbd10f60968edd024a0e5c2f3879706d2410c79c855b0b2e13ac7c78f45020200e40238e591e86113c3aa8f0d0879201609285e70f2e15442ac83f920861f7c2e585a91f5e1bcc66a8bb11e4a11a2256c15b0bde084463584d711022fbc7c78bc10fbe009460e804d095a020c68b809d100a21fc7a480bf048a22d465482531a920bf469884111d0d409676e90238bde2ca43ef4e598c2e396280ec81910de22ec80ac3a30bea173c51a4e598c3618641568e58a00f174c8ff4fff8ac2410c28c8c8a9ffb0e5c2f3816701223f844b6846921763d6c84e4ff98d8602047414ff782ce0e5c1018d6b0bce0da46d58267136a42ec7ad4bb18776179c5d880a91fd73b744b24bb186d20e5c101905f0f2e432c2e58b291dd23ef45d890429fc703ac87b8c8a9fc31a8c8dc4ee98ed61dc461588d91f7a427224cc3bb072e172c2f38369015e41c43668243212a3ba47c087471916081c24c89331fad3f762b291e3213a11a27edc12f024e0082633c13d18cd3f5e2b285611f52168c21d4fcd926615927e0c9d31df6271a7dfca611426255452d4fbd868a408a7d5c2a106293e7e36586c5031125c64b880209f2316c42d68a688a0b15dc282846504393e3e0b3817a9f13080c1478238893341c407d909506d212627c0c6cd0486380c120449980d2126439d905e8933425483880af0b920da403488670e76119415f82410d961b140c483f90c4a135c24c8ff909393da6848910b09d61592688c7770d0d13ee39a84fa97870fe4348844c857f028415f4b4f97861d445a78d109e8b04ac253873b01293b760518edc9e8738bc01c845292cb0e4c4b2495581ee25520b4c369024a04ac0b48167094e479439d80a321bd3cbe25285a8901736b48da880a9e4b001c0844f1b9f5e39ba785c3dd24f9)) (q (ReplayFast.packedGroup 6 0x2d4c6e2830d02420c441538725025e08fc82986cf0f9e17e445b8d77036a16bc5278a591dea273a0dac3f70845061e89e80cf1d4644f409f82950bde061c0da8ec1039e0764750910708e2185c17384d5095a33cc2b4923907830f04211c9c513fe406c50443f7895a0f0692f83c114c6276c4ea8a5885cf018409f835d00fe00dc01c8b29042506d60c38ea3027e0a542f781b500fa01ec26a84ad07ee034417387d50f2a172c2118569089607c40ce81991ff239cc71585450d0e06248d185631a9d108e7518e8a87ef12b42f784d5030e06d4751813f052a1f3c1fb8569089607c40cc86d91cfa33ea1fbc2e7027e0a542f784d5095a06d4205852b183a34c46548ccd0ce23a1c778879285cf3a8c2f784d5095a061c0da843719e506d67518187027e0a5489e85ef09b22d4c80f82e700e608442959153093203443ea8ed10bf233cc03f88bd117615dc025888b0fde3f742a287290cbe39fc34481e5084610940198fe510561bdc43f83f7148e06cc0da854705ca1e2a394d01f09b2190c0f884010f91190e4908694893344f40c391530bde04fc14a8ea309b22d4c1d482e706ba179c3e78fa91d3a01fc007801119e615dc29f85c5110e11a484e869f0672478a173c13f052a3f2a0c3c643030e04fc2f784d50806126433c8dfb00d61a4c7518ed3095a44f414a82e70faa1ca42b48c331b5a05346da472988de113c2b083c707d21d648c689591d061aac3948a1114461d844e7472988de16bc2fb88b7117221544478dc9142627446d28a248933424c2b4845485cf17bc09f83a90806135414a835d0bce1f3c46590590022070c173819d03a23f3411690ea85cf04fc3e785e70f2e44f42f783a908de3a8c14a835d03f205f43448693029a0b9c24c8ed91ed1061e3218ea3027e0a540fb86910d1207bc0cc819b033a44f4773813f0752028425685ef08de126406887d50e52061c84d85610ad217e47398ff9117606243f786672345151e5ff8c510492312a0c3c5cb095a17bc26a810b030e32c42a385691ff1126609f835d0752405425685e70f9e143c2fb88bb0fde41fc23887590ed612647358e7d0f0d41fe7c28f228933479424c4ee7827e0a54751864303ee10d4745c4ad0bde13546794729a31a1ca43bd4643895a17bc26a913d20fe407c2018ea3027e0a542f786431dce06740fc89211d161f52773c3e51dce2d3a80fca4113f6290c4ea89cc9d1717bc09f913d1d4642041d48403052a0d742f387cf11963ea40e1876b1d16074489f817c9d1700441d4829506ba0ec480f819d23c6427474550818752189414a835d21be478403587d5069642046fb867921ce2ca2878c401169d41fe751813f052a07dc0f7819d1b8a17bc89e907f11f62a2431084710faa189425685ef09aa172c2a3856100e23ea42bb859f21e244fe0a68c328a8f042c0c38cb10a8e3bac7158469001e04c2658ccb11839061e4fe89c5030e27da4b5c66f12d544f60b9813ea1e7073c619465d87ae1b2c0ce86930cb931fe879856098b7173c63f4c37986e04f462d501f863a407a843cc9b1d0e3322103c207210d44de1c289eca1d7114422a856921d543d610191ad040622cc0dd8755233e201257dc5e70f7e1592572ceeb19e5265e09f85ef04060e1c0b987d50f2a09f46b582a709aa0a441d9899b132e0534748830321de30ca13ec2911096071413e4a8f838e43d2542ca851a5d1eb65728a8f1c3a2bea10ac7ad0d860852899c3870522080c1ae89ed1f3e40ca897d0bb0eea27b41538755207a265e1d98191038a265a893d0fb025a09cc1884d53852211ec7c28d52910f1e5c44351219cde24cc238511f985608fa58ac4e51629445e3249170a1d30fe433a85609e473c8c874511592b21c7a886c5e72175370630d8dc0a1a7066c86950f58eee0c42879c4eb0ef5125e3ea86cd232e135c24b4fcd8faa084c0cc90150aca478c24c4f1b82e6033a440c7750fa914162e084e5015e135c8398f1b0b8241cc774862509ca41c444085150a0a054424d80630faa1b2c7e64ee989ca1484774807ea0e7179c6048ec89a230fe4688506d8bf241b445d4fdd8ad2170c3ca84e507520a541ae85a920e6397c03f800f0022018c49f8fdca0e7001c01e803920e611a429386211e9943c6594821d040a0252290c03d00721482874c2410de53ba602f8063190d3a7601b80050336232c11e91e90425363e86487d504861b348cb8ee91b1e1ddc74e818a8e4b04bc84542e78ad213943ea87970bce0b9c0fb81ef0d260664116834b0e4a43a46438ee51e123d6c29250e989ca05348f285251e12156a873c22d0761190e14a80050336420432183b0a1bf179c82c90dd83ee438447d5039852a1b348cb8243075202bc8388db51ff208f47cd9039033a4312864c5e721761dd486490d59dd2363a864c19b232e4a1c7914ed3852a00140cd90bc9d9b0a540b990711d9a37dc755806b1da5431e1a28207061e43163b78188912f13ac44b47298e5208bc74150bd876207bc3488dfa9b1f0c4485e830e892f0a543ea82430b8e1b346c784970bf6168c2cf90b10aca1dbc3bb81891e9a06741d850bd854e06fc402507d8bce0ea414a835d076207dc80f819d11962eb40e1907ca0ff100c83f50ad886a42b2430c311061e074443050b19bfa41fa856c437248d42860df812f00f6) (q (ReplayFast.packedGroup 6 0x135472885e90f021f743ef8389116a322c2e5812b1f8e12b46068c9b0102102c24c90871992220c6ee8041061224ac25888cf0e3e33146668b6b0186054c5f240418a56322c2e584990816421c44487ff1936056c5d2862f0066015c061804104fe445422740579652015c7d289a11d0502060048fc7052e17bc11f8081199a24fc2bb44b18b960db42f484e5127e15a42d48093211d12662f483f90aa215642d490430d461bca061c54d1dd620548214057981a334c5f28cc91936421c02b80830962094c0618884892f0c246dc447b90ce2ca2223c30903e50f0e0d4804500822ca2184c0371d85020618f8080847f4384321408183e23bcc0fb4067a04a221a004c13f00120a4449e80810bde0c243ea85c30f2a04fc0048067070e0a44101835d076627b45c884d5095a265c61581c7151e05b411f8ae48613019c09f80090bce42ec376913300ce04fc3e7800902e611bc256850f0bee22dc45c8d7d1b060c2421543b18ad23b92184c387052228a20e7c12d0eea25b2033c13f00120a4410185ef00ce073c5c887d4839f019c040813f0012170427283870522080c1ae83b302d2221c83884650a863fd410e8623225a43bc0dd88fa80cf04fc004913d095a17bc04083090faa170c3ca84d5070e0a44101835d076637e41a583c31c720ab46df816d1f5a019c11c8dd903a2073c67985f90ad212a445b83b11aee293454287ac87870d7423d884b1b7a36fc494854321e64152184c7cf0bce1e5c272835d02d217146a988871c723f848f18470847f36fc7f088150785020609f8009052224f409f8009227a08fc3e78309088e090c0408f9b0dde4692223c4ad027e002489e823f0f9e0c243ca838704060d7413e89ed23ce38e473983b3132e01945478c2a861311bc148820306122e442569239088d08fe09f8009070e0a44101835d0bde1f542f38169225e17bc3ea813f06ba0024148913d1f7e131c73e85e70f2e0e1c1019025047e02cc23d884b21ea354a223d00105cd08fe7c885f91172360c11f900706420dec21dc7a3145910ce50489db017a298a218ca071ede27d2215c9c71ede2762211c9db22e628ba1fbc6770ab50c264ed8a6b143a2cfc51742e79f3a27220dac1b5141108fe7e089d883873e7450441b594c61f9c4ed41878dc626ba0bed1e31ba105460c8814d1ed900260048f1b027d00260be813f0bde061c0048385063606d403d807d21aa2014838877501fa05420dac17d001204fc14a831b070a17bc8648d8f02a340e43ea4009830e06d40be813f0bde01f403d880509da0ea4057800920e203ec6fb80fd038630243ea8e83230a05442b28561088e41ca0a8c433085a05420e1c5e70f9e1b6432e8bad1f9215920dac17d030e04fc2f781b5052a0ecc11f80d11cde30243ea82e703322ec40e190bc85cf090c14a90711722081417381c3043a3e6a173cdfb031636b211fc3a90766100c14a835d0bce4164465907d03861a4c0e88207224106d60be8187027e17bc14a83b303de07dc0ce8691036a034460487d51cde090c0c5918d0b8e02bc766823f0ac23f5c2cf843a847f10c42158150836b0a541ae81b4830f05f409f85ef030e08fc0df82e700fe00e483842e7852a0d7418d838503820b9c1fb83091b1e125a1fbd0d5015a066c0fc8f4d20c50b9e14a831b070a432211fc18702fa04fc14a85ef047e01847608ea100fe11c46049196847f061c0be85ef047e0b9c33c842285cf08fc0c3817d027e0a542f78c0905ce31ac26b8d4e85cf0a541ae867f015e1bc211fc13f07523a8c0c3840302fa0a542f39059119641f40e182e6830f3a8c0be813f052a17bc0c3823f07ee07946048437815e08f21fbc5ef027e05f475183f7030d108e7a6908487ef0a540f89065033201fc83885051b5908fe1d482950bce08fc870877120ca11c433e807f061f017c7d4423f852a08fc0f882e78d2a02bc88b423f852a0d740ce81b5975a11c40578f22830f04fc14a8ea30752061c2f784d702fa0d740578c090faa3e5412141878bce43720bed13d019e04fc14a835d030e0c6c1c285ef036a0fdc03e807b21160b9c0be81c1039e08e411e834506923ffc863830f0d9222020bec29506ba0c6c1c2807b211609040be819d03ca08fc0688d1103110b9e211909c847f0d743e7877505ce048431086cf047d05f60f8823d02fa1a4461543f7836a04fc14a835d030e0c6c1c285ef07ee07040df81cf040e44343ea84370d923cdc24c44379e6e08f21fbcb530bde13640da813f030e0c6c1c2829506ba090421b87770eea1f540688c2b1a9e061c3ba87770d2a3d341fb443782420c448698e5e84831dbc8d441b5827e0a541ae818706360e142f781b50382090421b81f90d26081c88687d509321c94863823b13da30aa24cc239047a0d1486387a918560c243544207840e1bca21bc1bf03820d7418d8385014206740cd8fff218e44dc1a5818908470a9c8294241830e06d40e0813f227a17bc26c8b53203e37f41d881d11e9a090434a83f78bde192474187d4876343c41d84241852a0d7418d83850f9e1dd434a817d0c921c9443041b5827e0a541ae818706360e1489e85ef03de07dc0ce819b036a1a4417387d504821c9484d908a84830fdc3b78189185609021fbd1a90242447a173c5e721761dd47918725062106d609f835d070a) (ReplayFast.packedGroup 6 0x31c0d185af13d227842e7813b06e2494c45c88bb1b36223c3f787ff0cce2d2423d41a382ce0db42e5879707261dd488689b50dd609b41398e2513da0c243aa892103450ca687d8c8b021600242d789e913c2173c22d813b06e2494c45b88b91176366c44788190fde0ca419387ff0282199c408893f1b9213d44f542a98f92085c02085ef05520c543e78679143e218464580c5018e28d435d85f91172213c4478f01012e2ca423d821d141a1dac51b4861821628d435d85f9117222ec44788191e02254c0a046798f9e19e218ac2170bde444a154c5e9072643ec3ba910d025a099c1399127062a0ecc3ef82a9054e1d544b289210612068e0d181f290970e6493a480b89b620423ffc351069e277a3e4c2170f5b05cc93a476b86aa0a6c07b918a8d533f8435484688cf300244f145f78ba20ddc6cd44bf8db64432181c0b322f9085e18182170bde05ec00484cd0bf222e46c187cf23f90c0e26682170bde05ec2e985af0bee22dc6be8e5300820c0c35e87cf08b30e54516829314510c0e3d980090f9e127c22c42b586ee40da10bc2170ed503560dc80d504f6082c09087770ddd085e18188bd11ba22e4447884f116e35dc00485af0082270c4ed82e713a21aec26685af1b7634bc93c86e11e021d64190832b0e1e085c2648785056a271a181c5ef02f60d7c02083870cf21e5445b8d7d0ba6394c3d68a2f05260c6c0dc8241061a1ddc25f8127025e0c0c1a5894104122484010830903ed12fe0dc831b05260e1c45b8ddf1d6e45f41a280b304f21b6c25f8a62861b06e47be830d02162afc5be47ad9afa174c7298d7700821eb477a8a248f5b0ecc1da91dc8cf3174c45c8d83116e35dc00486791dea13343434787a4b228f23c0c38d1d091dae26685f88e4b000c3fb46a9841609e2333c6ab0e12199c74143c1862e126200ec6e5050e00721c0c28703fa0dfc22d86e51ec501061e089fd00820f041c0850f0f9e05cc52c86a9139d0e0602083c10ed612b41c087248ed70f04527872985f6030a392ca570f9e2962378c3590f751aa600d8a4e878312b41e0465f82e6276a1e0c6f10cbe0f043548a068de3197c00489dc8cbf01041e0865f0012127c00485af08b21aa453b82870bf22dac45c86db1b064434516917302e647f2354c0b11ea1116600485af13e227cc2fc88b9111e360c7318f6f0e6a277c4f584e50b8a410422c88868d0f27a435e8a608cf329dc7a889f2849b173c2e88a948497377c6be814708b612cc1f5855b0ac2136c085881106620582124c249049a30341258c068cbb197423443c1895a0f0231ec3af20f10f0631e85af078205cc020465f8b5e0e0232ec6a7069509266698cab0492307a31ec7cf008109fe260827e8c671cec811444586d2111209dc5af1681027e012809e80b3016409d44bf897e316a167c70b1aa10afe16782be8c5f0d8c7de45f386c63bda17dc5cf05f513fe1c284fe8a9b0d446ba42ff85fe47822a3c00905d115162168dc28a0b080c4a244c9871a269224cc29117e90d2634e8930827719bc09d4325846e18ca0b5c34902d504fe2d88b46818700244f340419ca20c9424c80c3001204fc02084c91602402c5814041827e14145668b0106e631e40208afc8a0b00242e7850f23ee366c190837306e22b4455e87bb039e2b3a264c9fd0be6396224cc325149e030c004813f13fa17cc2a28e58864b1334061413f8102030e728854701860c9424c813f15a62b441bb84c8827f0dcc09f84c9160104fe2e7813f0a0a17dc2d88ab114de2c22282c8b7118635dc43a8b8b09622aca24cc3250a8e030c24c8ad1203a2b342e785f71172230c6c1887515c62af40e7922289330c942a380c3027e0dcc24c84c986a649ca24cc50515610c962a380c3027e126419284c9153e2b5c56a85d10d7913262d785cf1682230c43a84c906a61af48c98aa489932b74551837724e10c962d78325099219742fb85d114c5132658784c91569126609f80c30a8e15344ff85af0b9e2d0445b88c31bbe21d424c863d0d7a18ba31ecaa315860d4485f454d827e030c2a3854d0c7a17e432ec8b91b063d444f4463d8a0a2ad22a6d1f70a9918be5718a988a9b0dcc2d785cf1eae2d022a3c545018604fc2a389fd0a9a293c2f9ca6f13cd15362828ab28a8f151c4ff80c30a8a151c50485af0b9e2d04461887506ee40dc09f89dc8a8f16bc09f854501860c942a385d10bee230c43a84b113d1151e55b8505850a494a192c5af0b9e0c945a088c310ea12c44f944c986a20a1472640c38a0a030c5758af50bf222e46c18f51027e2aba061c5052412173c0618ac715e217dc45b88b91aee360c5c58af3027e010455684c915d9030e2e785052412151c5a088b71aee00247fb80c28a8f14142a34041839e01022a3d2090b9e17cc45b8ddf0932010213fc6e504fd12662f490bb21f61b6c24c4505946616bc09f85450bde034426a85470a0a2b222a3c9f9052e1b947e38cd28a8b0db42f48009008242ec0e790fb230e35a47538e4910162ca2282c38115ed09fe35d827e89630d4448244998166316a13fc2870e2501062568041001202cc13f8a33146a278c4fc8a1f0b5e173c1bc85f7116e210c7e38bf084ff3f1c929415393fe1b8c53140c395962b2454d8b75158d020651984bf1469015e233863c8083002429585ef052e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc841bf901d0f462b4210fc34f17c61e24383821e88eb39441f885af0102010423a86591102010404085af0cb211d44308a830d0e2a32430cf1d116e35f4040925d1465196623a8b0715de2a4456f85b106ea49a4439889f10c111d6174850f1e3a22e46c188b71afa1e5c23a8b4b0276326419080b30cb2295a442c31b020519663d288930cb209f455d48818b6248349048e7515c111d623a8a8287e31f3c2d743ef87de0fc45b24861874a2bfa3bcc37f23b516be2d7808114b11af63708a4e8d0f39d44e745afa4ea05cc18a80812206273a27ac37b0eca391a25ac60f023613d223ac89315250e6e104802086630d3c1cd432f90ce05620d1c77912c9046622289f48103068c0408475023212b402082e9065e17e445d87ef103222e444788b71bbe17342f784d50bd60e642d792531f8e199c14589e91e02116c04b8b2901d603f40a08571096a2db45b78eb8865f17e4461887511761fbc40c88b9111e22dc42a85eb072e0db4197886124a60a0c3338289144a3c044fb81a5012e2ca407e8daa865f17e4461887511761fbc40c88b9111e22dc6ef85cd0f2e16bc29792530512199c4ff8f01088a116c04b89f5165249a4075832f0662050425a88108a5f0db4266c6bd02d111ee18c90e488eb02041cc8b7082332d5404040a986e649a204dcfd90de619fc1e24099800e0014054847a810302040d185af008217bc04c81190d0e0ba42e685f5116e22e445d88a3111e20643f783650136133423a8a1f12be0a8418c85711bce320414b8fc71975026e2d7809b05d112d6085852f191602cc25a443185420c6488c411982e6068c04c8081062a1f3c08c442b8236045c4e441198b5e17342fa88b91b0647f40d185af0b9a17d445b8d7d0862221418b810387160a4c50b40998102068c2d7804108561a1c2f582e90b9a17d445c88bd117620fc44783d111ba206408c89e3127628341aa88810d7628dc04c89f901fa2ca404b8f01146903f6075810301fa05040858964823316bc04dc5cd0bea22e46c1878681331aec7a98287012e026404d90fd165203ac0a0814502320444392468781023944215c1a300820ba43e785af0b9a17d445c888f099a1b5424f85af0bde13543438dc91e020ecc1e3909e810316bc020842b01020d8c46582e9143e17342fa88b7117222ec451888f10321fbc2668475823624943b290830e5e368429b80eb146e162c26d8474919701040b985af05d217342fa88b71afa232c4449226919717342fa88bb0fde206445b885506c604ec4e483792106249425780eb0e5e0a640cc82da91130c7424c40818856068c3cb85af008222241b482e90b9a17d445b88b9117621544478819143e283408d91731a66272c0a08a370bd603ac2e281590146232c1bc89f902d245ec0408a350b523e1422d8469208611d43108e1891970a6c25748898856068c18a87cf02e616bc2e685f51172360c44289c723362762442c5cd0b5e2d2c8b98321251628b2215c1a30f2e10ac6ce842b03461e5c2d78041110a0ba44fc813b088a272a442c42b03460c540d3872f02e61f3c2d785cd0bea22e46c18431184e27620d3c3910f2e0d8c150834b040a427418b90d7034e267c00f806b1c6110c62e685af169604ec190928b140d10ae0d185af008210c41b48169054e10ac18a85cd0bea22e445d83d11032283472885eb14a628f44408a3720222594085888488571e5c13e82e9016617342fa88b7117235f46c18c9902e61f3c2154431834616bc020843105d217342fa88b71176377c40c89f9141a04ec4e585cd112628f451a86e518e202cc645810b02462216094814103222532218c1a30b5e05cc02082e90b9a17d445c8d830f9e10ac09d84308e4b1c9403c48818e724732430c371124e42fa401c2090f0111d62e2815908ea149a3e4c855095d1ca6150831903320b4c88888ae8d7b0a9c2f8ce070c62141219dc34506760b5a296c9ab205d11b60cc8f888347068c93a44239d564654084419b8612066c0fc42a98dc228d20d1c1a305510c0e08b814285530aa44f9804105d217342d78e590d7a29dc1818a1d063a010417485cd1cb217c445b88a30f920a8488c8a6b0cbe045c09d8fb514121d642644303855227cc35d8e5900820ba42e685af0be222ec40c88b9107e22dc6be86bd14ee0d54296809722b649447a98a0902e60a4c4ed84230266326418d8302855316bc02082e91cb21f241548a770f2a1ca2154c5af112611b450e8a6b12be0aa23e4c17308451ca62e685f5116e35f40b989db0276326450485f7816609f2296cb2902e603ac8c789da8553276c211813b078228220d1c173008216bc17481a30ba217d445b8d771bbe22e426682a913a113d63b38ef8862b010417442a98f22116c3708dbb1a5e12cc296832f1005068e1c18b4a82770dfc5a540c38dc24292020c4f50276010425685f9118621d451180c3217d010618a85e909ea04ec02090fb025a0aa40d18a590bee030e1a880c28bef0ddc2fb919324e621ac6bb92550eb2293c91c84c307622902154c2a916e119e61ba905689eb0aa409d8a3286531a3c67a43158bde05ec154c17302760aa452c8a4f0e521f3c52b42a98276273c1c1813b095a17e445b8d771a5e293a10bc8411bb6168209dc4ad055204ec145925282770c5402082170f9200241548329018a) (ReplayFast.packedGroup 6 0x4142e782e9062a0ea4591872f0d7e16c450346bf8ba617d45a588b90642360c3d18a06862b045c18a45cf8c2a04144e285cf22860ea463586a59f2e255a30ac9c50ba6169c8b985f5075222dc6be85cf05d240141908a070ba6085c3dd8aa08b9f1e5c04d910c8b4f16c42d68ad887532b0c10b8a98811f42543ca835b0bde023c3a491570c8e24fc82081050d820ea42478ebf092a02944bb905f0a4a06242ba83fd0b131a4403d8450811f27142e9808f15522802047c9c50f9e1e5445b8d7d12ae023c2d68adb15820c5c49384fe811f22dc4e287cf14120e0c2c48317011d16267c5808f070a0a8408e843283873944045c1730115023e0e189f68117022c04789f889eb0a1c5f844b98c4645aa156c72b055912de41e861485f7286c17d8a128117022c04781731419117e4de8e4520850de626386e50b9e2aa445b88bd1086377c46e8b8109722dac12b8715096e016c346868f09ea117c489888306f2234c5f886be8b0f131c372828716d513e626e844582361d9429b408b82e6022a1f3d20f07cd026e04d86a509fd022e3d6808f0bde022c22287de811717bc1b285eb072e1e5c14b8fc70fbe172c51a85cf13c6040c37284c716d617e435588b71176455c42188551146206404582e90ae213e450f83191975022e84a8397040a22d450f837917e2022c059892a89f30de43b2811b095e14dc14c84db20dd022e2e58365072e1e5c052808b165203ac79982bf1bde05121dec765145d0e262d39104840b0c641de4137840a3222047c08f13ea04dc1cc85ef02060e2404783991f8e494c09fc4c713fd04de0478a0706a627fc2e787bb027e28044af8edc811f023c09b8a128987151c4ef44758bd20db43ca8b631c46191c58e408f811e0e6427c83991f8e212c26182e90b9a2ddc2d6858722ae257c82086ab012e393c23a89e089870e647e38367127e130c2d6858794b6131c92944c3808217ac1cb85cb0f2a0dcc5bb85830b0e16242e789e914b60d440fe84b124a621ac436886f097a130a27cc5ef088b040c1c4c09906ce1e543668243015e41c481387dd0e821d1c1c480fb0c5e0b3416884450bd6263c7c088b521c2457c39d44c390660f4440c8299069641a4045820f0c421b042fd861f0e5e13e2047c08f00120ba42e68103204e3e441448b76811f47dc2618373011e0a1454289e8811f16c480583a11aaa2c7c3b388730e5e17ac44f8f1d05d201040478a5b150b173c09f44c3a3ee0dcc53089f10b9e0a1408192731b36130c7c88a4b020a257c8a18a2d08ea0ba23b3ca630b9e2dda047c4e5020a410431291ae8117022c0478fe302b1183e3b3860f066a3ed2541c4c714c129be2638a6285d7215443a82ea91830dd44604a5386fe32da523c48704f128a624d8e3307ba266250bd203178126be02383e4935701b409949a58a620502364c6c90e8a3a0a4d0c3830ebe2cd24cec7e311c61cf2398c6a30e61239e473873c932f1394443489b8aaa493c3aa47c18e92002c6458367208641ac13d898711361f0416b4945822e42923fac3230fe924f62e384c9063224f492b83950e8e25124b8c2510ed925b623280208017002c36086c712e224cc4acc7411339002e2e3925720622ec43a386ed0015254e3a28f0a929b1b1c46c49458e8218b43aa8e31170e071c1d7487b82c235f443590368a4f191c2e387950dd61bb43aa818b09ce1f1475e82ef0a4d1f0632383950b8e1e545c38f7104f60d140de89410316139c43d8ebd0a4e1f04177462d8f7e2e1c316493d8d821b1c316493190d6161c90343c386da172c7aa83c292530d141528c1a924f0d145c7412183f645dc09049058982372236ec0bd17011a6e499899c8403117436e86ad04021a6a27dc4dd09f51a0e22d86e10d0523ee2ea8f7e91971a242284381898217741c0480b8bbe051c3c8880b2031230e2dc852286c3080c1b0852f226e071c0e281911856266a440c62d0f95218615082da8f93183467a46878aba15842758e97225119661b586c90c96110232ac36b0d923b2a297c203071a3812194c4cb065113d6345868f07e912b6085877513190f061b4816882330d8c23641038b5e0f0408c83f10206020402085ef05d2288c0bd8a3308ea1a1c1418289034a27f223ac765023617346b68b7710d615ec6c943f187e204660408a5700820ba404081030232288c2d88f1d118621d45718a32823305cc02082e9020602045118119095a15ec27a920c87830f0402082e9020616bc04087cf1446284414d8475146512b68b989ce88eb0dc45ad87c910d50c5627a857b22e5046608d8117150d040e2d781030bd60e443cb808100820c5423a836512be0a8481782e90a5e12b446188751466046483390cb1e3e082474186d30caa0b6c08080fb03450466157879707463f1c14481188a5f1964081847512be2c1402082e91e3a22e46c1808114ae3fec52844ada4723c7223ac4ad010216bc08183c10cb211d41d1852f0d0f0a2c4f3447588ea12b6439889f095a17e223ac3a308ea0a2455d4659862a0204519450f8e26088c36d914888eb49a41b989fc8783020402082e914ae224c508431582e6040e72885af0f9e02044e780810b5e11d418b83150a1e0f0445b8d7d200a0dfc2e6810315a2085c54e43c1834e0f0439786588a1f143c78e4659916e22e46be8d83200a)) (q (ReplayFast.packedGroup 6 0xea06ac2af003a0c7406a82af003a17bc020914b212a0c743ea838706b6097c75e899f169a18dc0dd827b1f86438c031807b0aee15542b0425f8bde1f54157801d0e8e1d0412f869704f606f4243425f8bde1f543a08747055e007418e82c9070e3ab416882d504bd0b4613581bb12ed097e13b825f068a121c0f8867d05a215847b6857705a6008216ac7410e8e0abc00e8041063a0e1c1ad810b05960bfc82d42cb80821b6c3a382af003a1d0416a825f05950b5653784c7214a2742169c1bb00f6097c0fb42cd882a34ea162c5971b99097e13d82770ce6121a04fcb991802027c5ed425d9a9a318c2988d3083bf42544bb41dd897a39546354071837601ec03841c3899206e43ab827a834b1a44349818881c717fc0e1827a8083040c2f782c9008214ac157801d072605cc3ef8367034a038c06280c704be42544bd40e38bde1f743ef836705920e4c07181d303b607a40f381dd0e92455c323889b020a3dc41a28fe683bb17bc64581a10bd6171c1b383930ae211e41a582612086077492b88e105a507762e382cd058a2ca4242848109f1038e49e8c8b209e3a041b385ef0592038c3a491570c8e226c88c899f068a41ea071cc8b127a17ac1c985ef0ae20774071847883bb322c0d0893d0bd6171c1b383931e3e09741a582612086077492b82d705aa2d347f981df05a73d742d482ef08fe13e20eec5c7058a0ebc87081dd1fe60b440fa41dd86ce2ca416984850902077427cc453247a31ac6548c1d1a62233c6a444798b8e0d1415290db0502118c376894d0ea90696157801d08f206940b38e21212a18c20d2c2af003a17bc0b987dd008214ac23c80c708be031427c87df127a17ac2e3836705920e4c2b88167212a0694464886712ca261c4bd80e904da13bc821877f21c215f492b82db091e078422a8c6b199a35143818d488afb14ac2f78571188e17b223cc2af003a17bc0b987df0fba24f42e38367008214ac1c98c8b08f23a048278f1f0afa495c363858911361f022c4c5ef02e61f7c2e382af003a1f741c98367008214ac49e8c8b08f23c7c2be92570d8e068408584f90ae216ac07585891c4d16ae2e3925706ce2ca416d848f03c607340f0845504f631ac599916289f30abc00e85ef02e61f7c3ee85eb06ce0b24020852b072616ac64580c5018e219c84a81a5133e261c4bd8749188e13e4136857121c217b686785ed0dfe1c0c6ab45ed9abe1c246ac45ab82ce010429582af003a17bc0b987df0fba24f41b3839308f23c7c2be82d7020a010429582af003a17bc0b987df0fba24f41c9847906ce3c7c2be82d701d6413c740810b1d06267c3638589a0d63b5c37687550c7a136c2c48b830b3f17e42638a5a8b13173445b88bb1146206429b89a50a6915f63a38741075e1d5489844ff868a0a943aa827885970b2c0fb44f987263c7c1d782d6894306f434881f688f30d146b743c598d633ca18acbb10d8e0622165c07320d90b061609256841f31fc2ae41c384ee36fc6de867d090d069e76a81b6834301b422f416384123222020c2af003a0ba404d8040820f1394083409b87260eec84a8631229624aa00fc11f18d9007600e81c3011e022c00f406b96224364573401f82060d6c29585ef034e0dfc08b9005027635f42bd88b71c8e17e43ac81a1070a0a8418b8163003e0f1476782d3077e01ac0508133002e25ec10787490faa0e1404d87cb0b3e12f48208ebf208e31aa107c31705420d6c10787cf0941083e2d59071059506860d3852b026a04ec2d881030a5617bc1078e2103420c54516420f827616b42d8820f0f9e0c548818ae8841f0c5457341a7834e040c81384f908f2069c081852b0bde1f5418b82a10b820d6c3ca91570e92191c3608b2322ba03fc501857d158a3ad4007820f09fd15f60df81c1004211942f6872689f311e42f787d5034e14ac09a8e21020617bc0d0d0410156041482091570e920ed41d986c1091e12540d085250aea42b42c44479834e15f423c9027020511e62d88f1d1172360c2d089c2834f069c4e98b83116e35dc23c89da834f040c1ad857d0b623c7445c83d11b06168427c83170c2a41c40d380eb0e5e368c4e9461585421e7453d84fb0b9203ac1658e4889f3040c2e685b11e3a22dc45188b91b06168427c88bb10320f4483880eb0c2a420c54546158b6213ea27cca7b09f229e22bec7cf13b10b2e0ac90910c5239a20b1c0eb06fe173408b8b50810311ac040401d85d200740e1808f011615f40b182ca8afb24fc0b184a18ba612842be85ad14b61b942638b3a89430dfc7c580bd0866054c5b34163801201042f3838b0f2e0dfc2e9835b02c613947119041020a118c83491af2286417c3a58c6b126606242fc84710cfa22dc8068afa82c71f3c00484a102c5173e8b989e08943128410b89e882c700241bf85d30b4e058c6be88b715522c2c4238ab8830f270c4e9846f0de100760e1808f011600244e1818713b200744e841878f9e24fc4e985ad0012173c0c38a7c8b9f24fc3e7879d049a17d445b8d770b9e061c54a45cf97162a5c219828706f1169e05e8a6087531f9c2638f96823b131c4e8408f93ea022c0e18103011e04742a3902720e217342d380eb0bea22e445d83d11032463c54084fb14fd04764e285cf141238741d4838505420c5c08e88b71082281a2e7c9c50c2a) (ReplayFast.packedGroup 6 0x1204594418f8d9a090c057907123661cfc28e851708c6119468c818b043a06941fe904b08a503c608180b1042e03c40c781f3069e131c08f8a5b051616b407b873916ee1fcc2c188a118f907ce1a792730bf2494c19588b905f60a2c4f5418f869e0abc3668243015e41c41e2872f01d623cc47e87f3109e0a0c62040f1803a3e3c00e82af0162085c1838547078603c451b85f911761fbc40c80f70e72365c0a081450f121a2408580730eb2322c82189b504e607ca078c547003a085c3ce8fc70bf222f446e88b907a2213c2a3893b146e278c4fc8a3501ee1ce463e80f106aa161c36f83790572137c35780bb016e063a183c01d060e28da1e2cff9048633543978f9b0de62fca1bec5e70eea0ec217dc84f17d1085e2f7801d0fbd02c6728801d82e600343e780b1030e085c2fc88b71afa00743cb800905d2271c1e285f71931085e3e7800d01620bec4ef41a3854e068a09dc9252106111439780eb170902c60b987cf01622a0c476811c816304ec05889d8827702c42e9801d0bf222dc6be895708b1023e101835d1dda266a00ec7cf02e60df4047801d1436271c09d821709850df61be83f10012224c17443f187e2002417489d9140e0dfc83880eb049d0df61be83a58b623dbc486889f10820e944e840b181623dba1e2c9c714362d64505413b938e286c2d8813a8737224c4ec43938b4e281a099c05f02650df64ec89f106b7281c4238a60863b1254644431590b621743f888ab22010c3e2c584b2860f173455485ad0e72146c8e642d78f7e157a16acdfd15f501c6014807085a70da426642d18b6a13ea160c5d70969036606c82c08597175c7ba401d855e0072156c0e7055904de0538136858709cc87a42158f2a0852160c345060d0a964a7803284c7098c4f940e993b229dc0748a2c84db2314789421b84da2f9c10d8be084db324c3ec8cd881e31ce427080f11fa9098e80d89e884bf48c446d424d98760acc6a542278d0223aa0e2ccf7043232e20e1c6e102a5061e2638a12823f131c4f440e9823e183a071c0ab02b103561508eb681930eb450f404180ca44ea006c0410bde05ec00682af11120072052c38d038a3eaa04fc1c71f550036006810280e3014482681b0801b0abc00e800d0bde01040bd9041020a0b241ad838707660ed403887d5013e029484a80d50192135c635857519e503560108e911c421be409a40c9837601ec0fb84a10d2613fc4a087431d51027e2e084e50bce221c8d784630e961d0c499875508e101c682080a5212a04148ab87490c8e24fc88c86c1092a14944cf82a5125215d40d29074801b01042f78f2b00e20abc00e85ef008205ec1d9835b0f9e425404f839505421be472481b9099211ec104800d2215027e02080d505d217bc038817b0f9e027c0598f910192045c113409f8082035409a85ef212a01c40bd83b30f9e0d6c157801d2296027c0dd898701c5027e2f78041055e00748a580d5026a0ba42b8909500e205ec1d987cf06b60e5413d82771dae0d1404f80e300f6018c26b8c6b04b9038e0108867133e03a43919090813f0abc00e807104f60354020813505d217bc2b8817b07661f3c1ad846b1512102c071814d013e045c06440e3855e0074038839504ee0d142e6804105ae1cbc0648f910bea173c45b88b91afa360c81692611459035603885ef008205ec3e780d5016611bc7c880c90bea3e2c2e788b906f6360c2d08a2c81ab061c03885e70bde010484a817b07661f3c1ad82af003a0e543cb914b0386179c157801d072a01042f7827b04ee1bac3df834501c6035403d8063061d035602080d481c71efc2f38a8903ee1a4c0d284eb0d36038c2af418780e2179c2f780410b9205ec1d982af003a15dc0c3824d037609cc6ec8e3f0a7e221a126c24d0d264082126c35b072a1e5c27f8f1f069624cc6b48470830f01c42f385ef008242540bd83b30f9e0d6c157801d072a1e5c8a58187038706ec1688867130e442c71f41878bde0104157801d229615dc84a807102f60ecc3e7839504f609dc3df8345030e01ec06ac867133e008439780d51ed9061e157801d00e209ec37585ef0aee179c02081f70d2610d40d284eb0d361594071c72f01ab042c06485d31f2217d490988b906420dec6c1843a8193061c4ec4071808217bc0bd83b50bde0b2403880d500820abc00e9095038638e41694071876a17bc3ea82c9055e00741c38041063a425403881bb037a03248a581df133e082c1d740718082035417485ef026a15c403880b300820c74071825f18ad038e2fc824d116e35f464c875f13b501c602080d505d217bc157801d212a0c743ea81350ae20e1c8a580e304c6267c03884d70789098e157801d04f6010421582ca81ab0ed4157801d008203542f787d504c603261c3835b019209cc0de905f170e0c52131c0d5055e00742f782c90faa171c84a831d008238e41c3835b04c601740108e9100fe08240ac905f06960afc16181f11d7a1b040d24263855e007406a85ef0592425402087d50b8e38e41698263063a02cc1c381f703de09b413c8b87068a0824010806905821d64126811d17fa29ba126c5f9116e35f46bb824d17fa174c7298a2e849b09344ed8dbb06fa1ee2160c5610aee12847a181a484db0e1c1ad826d0ce60d2c70082c085a70e1c1ad8317241e0e6c3c0425f898e))) (q (q (ReplayFast.packedGroup 6 0xb32243c933171912061b1886088ff0e444404479866e42ba237c5bd0cb1116622c8b4f0ea226c2230c65712a111665a78459083610345df4459976e105468a4447817a301452944438bb219e2165c2cb19cd11061b18728887713942768108886b1cdc1cd43fd871a35ca1cdc3531302260c1cd886c87e3154c60b85a887971cd42da88f4878b159c4dc433587561fd447842cb866a0b2a0aec115074624c40ae43bd8bba260a06ac31901a90ea630b912a874b11ec0e58e94856f0c3c17382b701c605cc17d8e0907131f3c14942b782e60bec1878115056e0a4c06182d0856f0c3c173817305f604541ab829b06f61cdc1c480eb056e361c63b884c87130b9c39b835f02e60bec66883030b8a0d5c0ac8b1b05d20e2423887591b4a1d8442b839b8af2343a1c4c2e716360ba427285e70f2e0b442ee8f851ca60b5c006c00d1041099e170879e8347038c35b8306818b0f0c1b690430bd60e443cb8d69018a099c13989ed06961d540d18921088d0e1e29785f08243240c4218120859f0b3c6a787050e1a35921bcc5dd02c10cae221803d1e79027e1c68777013d0026004895c861f0024515430d80122812185c00914750c1e0048a548607002453342fb8012275a173c00914310b5e00489ee85a3002452f4293801229d2148c00914910a167468f4c84c715b4292425588aa0954228419d851e06748d28369048109562b68efe833b090c1c68369040627b414791a50a0a1d541698e91033a3b2c324901284871f5c0bc87d48483080c8dd8db2843f17543de89171232229c3f8830f0a6504e62ae81390abd040e3ba8102842f1dc485b41fd87aa450c06e8df721c637a20f9c6490ff907763cc879b0311071e50b81c71a8a106c69041c7883e49120d5c009147627bc1428a0482bf033c0af418f8bce0b5a0c3c3690e76064411c416d80122864539867b14cd01ae0048a1900d629ca0afc0d109aa00245028a5513ae26fc52f413f8512281a09dc5b51bad047e3af83831eb104761bb889481d339b416840e3801229ca035cefb14cd00562eb8014803b1d7c1de400d9b0638da004c18f0bde47540718009001a00742d7813b141a28744e3835f220638741748a0b00d6061c59b40e381c6002400689c7142a16b40f940e38012003400e8a1c801300241cc815e80d735dc6be85c91fa245647b2900f0166042c36d8759229635c410e8ea501c500260b6813f02be05cc004806b02da003400e85af0bde03a44ec89c3023a27441e183550bf21b8445b88b9117a35dc42788dd1af21ed419582e9023e135c4e680330d1e133c10c870e823f450c8e0912c81d3057c0b6813b01d20ba40d58c6b0bf222dc6be8d7712ae3d94370811e835701ac0af816d0ba200742d7914301d6399c1c1813b023e131c7208d2e823f3dec51240e9a20605b2035c15f02da00742d7813b00d60d5c37d86ab0d7228e408f406b82be05cc035400982be05b400e85af0276151c0048cd5011e3a64516406b82be01ac0b685d101d22aa42cf40e9916e35dc07485ad13a63bd452d40e9916e35dc23080e90356077417341ab86aa22e442788b71aee04ec0e381fd13a603dc39c81aa83fb3dec09d41c79ef62742074c01d04c6270a035c01d0b5e04ec2a3800919aa023c074806b073505b60b681c702e60e920e3c01d147d069618d913882db0074537816d003a28fc51781730d4a276a0b6c01d147e197c0b6800d003a28fc53b854705d20f0c2e9801d0b5e04ec2fc88b71afa06920b6c16d003a197c51f416d803a28fc53b800d027614ac00e85af011e0f0c2fc88bb10320c0c039829306363e0a047c38d06d2080c4f69071015e0a444cd808f047240f40e380a1183605b4709856f063615547be41a5870e1724149831b037207bc0f8830d048224843bb8dc5090e0694221844904f21a742fd41f3a036284a0eed01b144906ae7a78d2e827704ec0c7c17302bf007493a413f8b6217443f6413b803a497c09d89c513b63b7c48d889f023a17e209dc00d003a04ec50489ff027e251a09dc13b0036284c09d815f0a8e006c3c8837f0ba6051c76f86e3122a246448d891d214a21144138875021627a4860919d050e07f48e38a2507fe095414c838503560c6c185415f82761b8c4a2413b803a0ea45314113a416272a081cfdb0abd0076006801c817328b45af8a2281170d8c0cc9017010330ac82a401d842e022c0818cd5003a02044ef828b030e494a00ec01d01022832058c1130172057a045c081011602c208fc95513d503c60c7817a810303c4058821701020d3c09d85ef0206063c23a82e90b9a0db432385eb098e047c14583a316ee21ac437857f0af616044518819088a28940ee80fd0c5a149c82141dd823e0a2c1d1886f0fde21b41cb85eb0f2e04fc4b8837303fa471c10f82990eb20d2c1c4896303b904ee2f7801d0206063c1b686470bd649cc92985f906e23f1c45d881901fa149c5c3892305162782040c01d1f1e0074081847505d217e42f7818f0b9a02042f58a3502763f1c0f9413b91761fbc40c88b7114611d4174836d0c8e170c2f580fd0a4e2e1c82189230eb2287c536813b07aa28c20f9c01d13c624ec2fc88bb0fde22f446e836d0b8613cc3cb829713f2161c36f86e50d561ad435784cf088228c439783d50f121d6c4318e1f0796331c66285170a06) (ReplayFast.packedGroup 6 0x418492b81f504660aea006c00d06160b9c1a7804305260ddc1cf804305260034185808f90d635dc28b404385ce003418580a9060603dc0218211069e023c436886f109e0f4440c87ef0e7226546cb814505720504347804f1cf5023e006830b05ce0d3c04790030619023e006808f00860c2c173834f217e0b4c18740a9801a1f7c006817b001a1f74006830b05a202a4187837105ce0a6c18f8043069e03c41cb85eb060e135411f84c1217e21ac42a84af018e0ba2054c043001a0c2c173811f0526036c05483870619036e006804301e20c1c22d84c10bd603f417485d506160b9c004886b10da21c44378ddf01b6237440c87ef02461cbc3c4878d0eb21d6c34682d320860c3436d8b81040212cc05b89a501e60fba091c6c91d061aac36187db08fe3a4c36d87550a361c4a08fc7b30fb903f6006830b05ce0d3c0e78db10525034e0488db6818b175c3af8f5880870b9c006830b069e010c149850321561b84168408f801a05ea021c00d02f60b5c006830b051617ac069839505ae003418582e7023e038c374886d109e010c16880c502e243ec047830f063e0c1c26a876b047e130418180c78ad233ca062c11f01c6034c0218167001a0c2c16b86e910de1fbc40c83c30bd6031c6a1878d0eb21a2482189b5018a09cc8d040c785ce1cbc39c830301fa0ee2021c00d06160b9c16b811f01c61ba4437881910e22374436883f10d62154069836d0bd60e543cb834f05d2048c64580c708be057c39787391d060c0c35580fd1652025c0218223025202aa0afc1231916034c08f80e3001a0c2c16b86e910de1fbc6a189250eb20314187412983f60cb4199834b095e0a9c187404385a20b5c18384d51d4e3b6c35d84c121fa010c38b88cb0249048e069811f01c6003418582e705ae1ba4437881910e22374436883f10d621541ca834f0216059c0a08d9101d60c3c59481b9024604a404b82d101560c1c35d84c10a1d047e16b82e70e6e1ae4006830b20563992069c2d7001a0c340d582d1001a0c2c17384b110d635dc5c5829310de206443888dd10da213c42183730012259c27a827f14ba0bec05980bb016e0c1c07183970bd605c40858b31011e0ba406d8141028603cc392408f85ce04b423a830f0ed60c0a035c1730a4e0bea006c06b0faa0b9c15b800d06061ce4035829302e60bec1c185df1eb21d6406982d7011e0ba41c2835f0b96047c3718f67122e1fbc6cb86890d1e049418d829503362f6421180b302b23a948508190823f0e140b982fb076a0a4418640d3870a05cc17d83550636034c7bd830c81a7177c0a386e31ece096c1438919108a3982035c00d011e0ba418182b705ce1ecc3e7910d0eea038c03586db120624244218851113a1fbc2da83570e720e1416f80f7075626544978d9717120ae438e868b0d1a063401a8769063606944748e611c363a3a047c2e706061ce40b982fb09ba03dc0b683890bb2047a006c17305f60adc17382d1001a0c1c260808f0526057c1c186e11dea1a0c1228915123202cc6c188dd2336038c3ca827d05ae0f0c35d81a50e1d023e006830702e60bec16885dd05ce0adc3e780e32336240c6be8ddf0dba2214186400d85ce05cc17d82b704120ba408b83b501a60c3404782d7063600320b2c7cf01c500360b982fb22060a4c00680b30df100360b982fb0f9e038c0068c9881a70b440b982fb056e0b9c12280bd0dca033c0b2831b052630543e78f3b04a2038c3a780d284130ed4168817305f60adc14e830d019e02f4372831b1816305414380d105ae40fc104429d87660adc1c2817305f60d7c164829d1ef60a4a14ec4e50b8a44344438e7908ca0d2c104812f16fa3a4414e432f86ca0cba14ec21d0a190a461b090d0824b0a440bc8125146104ae2728528824b0a440ba89cd024a373c1d1886b1afa04ac3f38a42825727ec092c345052204ac2c08211024a0dd461a8dd70a7e042c14e85790b6a21ac5228d7d131a394c3ba8a20868b04ac14887cd149504ae1a28a4c824b15fc4e641078bc61e5c2b38e23024a04ac083896c8b030d14526857f139a0a443e689e514960d4c7db83c105320a443e68a4b10da213c6c18b5f148241c405780eb1ff629148208a0f0e6e47622bfc1750521151e1bb926910d635dc2ef8e75201e151c4c14345852205d44e68e1d14420d145a289fa868b469c2ef8377071a0ac40dc857f10d635f46bb8f5f02c2403c1a290c285d71e2447882eb11f915fe7db919d06a22a9a2bec097111a2cb22bac5df070635f46bb91590f7249ac2a3c10b0eb2263417443358e6a0cd43c4453f86ea0d4c6cc83a0853b2c9c174411187ca4a341f140ed872a3c8206dc111053a03b427180da8a671efc13d452780360b420d2c3b5061a1a240d2451b85120c3228bd16705a1140e2ed82d089ff024c1a544fb9c3a0a4a25ac11b1b210b561ca8755148d08263ba85e709ca25bc88683b105a902561048fa3012a09dc6de8dbf0e610b3690f82cd096a2ef227cc1dd1281138665e87051a15137e67086fd19c505960b28ef489b326142ca80471b09135e2b383cf23ca321a267c369214d0ca614b8cba847f0c1c14884d9047e0ca2266c6c712b5131e18c86d689873acc2618d0d0e0e342a261ceb309861c0468444c38dfa3aca250c6cb094112d62098bcc89430f5c76242cd883e)) (q (ReplayFast.packedGroup 6 0x7440bd827302be05661678d4f02b2137a0afc68511d6057c77f849102f609a413780a1009237f421481cd0cb61a1417b8173033e16740bb81a3035208d481441a385460afc7b6419f8922120c05085a909d63e7c47782bf0879066e6f58153223905ee0af8eff039a028402486850cb6100c0bd81650336120c0cf854f019e17a428885a9101206a20cfc68511d5066e32d8dfd02be3bfc0bd8165084e10a434288eb08061a140378f2d031b0b14764849d0abe118c862417b88061a140bd812711d505ee024815f1dfe02846fe84270d0a01bc010808902ca21f447581738aa2155c17741658b7600220afc15f0a1205b405080491bfa109c0e6865b03a20594139826f04d20afc0d4817302ef01bc01080910012054c2d4417381be08bc261416580de02840b6815f0a3a37f421481cd03a20334342806f1bd602442a7815482bf37f421481cd0d0a0bdc21e80a10d0a37f4214816d00de059c0b2815e82db16e4004416b846a0c120afc5231e4e057a0b2c4e511d5057e6ec850682b3353c380870719c9054e342806f0c4d04a6595919c8247070c0a986e51411048601e80f0823f43a47c94101822e030a07ec73f207503ee0e38457024903d6265812481e703cc27087c881e703d40798cb881eb1c343818cf881e71c0466040f1920e11841f240ef8b7a0022071c5ff11d609da06dc3ed0249031e00e82e8818b15ac00440bb82ea0022035c17700d502de22a82cd024902a6177890681370ddc062408f8b5202440b8408b88a211640924079a47a0492006c3c902490026004806b0fb90026004800d063201ac0bd800d06ca002415080791d2a0e44035895f212e06642b8808f01163adc1d281ab1975023e0cf800c8117003400483650f2e01ac04d4079801a00241b28e490f2e01ac150810101f6041403c80e30b96022c84b8571011e05ac04dc52d03560ca2047c5eb0722322c4b283e6811701ac0bd4079801a041418180eb00120e44035830b1ff60f2c4848759103243dc79a406b81160ba403c829302e60bec006800900d60ac4186406b81160ba403c806b052501e60b982fb001a002418b82a106ca39243e78775221a2aac73c80e30db604bc093830d00f2379c39d837f06060b5c88482870241022e0b982fb22060a4c0b2817305f6440c14980790606003400483650b6a022c44c89030e52442416b408b8b6a1e3c26e81170bb2051c6be88a31022326429a84ab05a101e6006800906ca39240fd83170542410408284311d52025c74a80e30e5e06640c6808b05ae0d64112400b93522d7a004c00900f20c0c045800a808714ec2c185388017002c185830f06e200240718353001a01e4181839f10da360c43588a32082025c8e985790af616dc183902705ae393c186800d088a010c0bd40798012038c005830b135a0c3a005c3b302e60bec004800d00f20c0c820810500160c3404582d1019e1b9405e8847182a304c16b85f31e1a0c92045c0e3001a1ae40d1902705ad002e00480e30016003424c82d70d720d641da85c5020a41040b982fb061e04541bd838b0f2e0b442ee81611042208c6c188a71ec21e843d283070e5e15ec19d84451f5a0ba43e284e50926378203cc17305f60c3c08a837b0012038c0068079061a126416882d70bba442440f816080f30ed40b982fb061e04541bd800901c60cd43ac800b0eca0ba423887350b6a00341b2824500f2022c0cc808f0cfe081a047c19903e207bc3448dd31cb6112422582670e1633ca045c079048a0ed4005830f02e60bec08a837b0012038c19a876505d2179c279838b001a313c65d90590aee06640f8844b03dd01e612283b502e60bec187811506f6002407183350eb2002c3b282e908e20b5c35c8287197e37c46e5400b8526002c0b982fb1c3a0c3a021c09b05d1002e149830b011e0024071830b15c60c3a004c0090fba0c3c004817309f60bea004c7cf001a0c2c18783710b960d9471d82fb0bd60024045800b02b2040407d89650216050440c886f206e11b416b400b9c760bec18583710f2a025c0a680790606002c174908302361d9440b8819103a0bac42a886f11fa1cbc2578d6d0cce010a005c0970bd6002c006408b80120c3c2e5800d1c760bec2f5830b06e20d940758159012e01e4181808b05d2002e00582d1060e16cc05482d7206e1aec622886c81530eec04c8fea81170034187830b0b9638ec17d800901d601e4181836502b2025c1cb83710f2a14ac08d87650ae20bac39784f724ae1aac82880431a52317425787bf02ce21646fa886f206e0b5a03cc00d06ca172c0ac8097072e0dc43ca893f22ae1d2417486ab008612bc42c886f206e0b5c118905f0115010e006836505320c8c86582db217e0b5c0c6886d051620fc1104009861e172c0068e3b05f60e5c18583710f2a0d9418688b505120e8c4358855008603ac0ac8009060624fc8ab82e91d7e3dac257400981d60a241d1886f0fde03d4077875d05a20a241d1886f103221c446e886b1086002459880a9016602ec05b8c8b0006042c3fb8079028502a6372828906e213d412b90b304b20b5c0ff9071035a0c1c3468d608087172c0068e3b05f60c2c14483a310de1fbc40c886b10860e5c1b8879506ca0b443728141028a042c0398c8b016613d412b825905ae0b940fd878b0f120d2c344872f0332) (ReplayFast.packedGroup 6 0x9261228f1104910a9e2448cee838b33a40e28fe483ff33a467781ff17550a9619b884884330efc72f40759a4e35040ff8bd280ab0154306912500ab0cb40eb81ed0652193c32686490d2600cc16d8055061e190441586f700e9015602a82a7065207b432688c7043230dc5d9421980aa0fac15383290c921a4c30b82b304320b4c09e8c3c84330ca40eb8055118e0acc153864f03da193416d8033065a192c34986350c8208644188e1f054a0f4c27985730a920cd427b8c66866b30b4614896b187d0ace02a82a70c9e0ca40f68033065a19243258bc517922e5c10c82b309ee20dc152c2a500110156327832903da193416d8033065a075c32486930c362f041958ca91a8e190441586f71f76352428c8c1d00aa1e4c16f866f1d2e3532195cd17178207fc69842a78676193c1948033065a07b432682db0d261924187864110561bdc153430f8656346a153c32d03ae07b4194864d0d2601d619a8693065207b4326832d03ae01d41aa8fbb061e3cec12281b3036219bc16f8345054d0d5665081ff19490d1630d8fbb1d2e0c3e1878d1c866b2ecc5dd8b9f066a12241228f3a86771a4c798864d0c920d5431286930c32185c19d432d83d207b4194864d0d260cf46628ccd174a2d0c19688c718a204f46178f31068a19340f481ed0d260cf41948ccd198a2e9419688c718a204f4617864906ab053424d433d8d263b82164c2c919950a9623581d703d207b4194864f0c921a4c2698033054a084419e91171fca20ac37b846f0b7e0d141aa83351e763b2c0ce835d06c60c7a1aac6190c2e49bc7078f4b001e11a4254814d20890d1630c8617199a2e940ff8cc9067749bc707928f09510cd619a8bbb173e3bf45e3433583fe0c3c7dd8ca4854b193c23584d3001a1934324864b0c2e0a94490846b093d0cb65d281ff19910a96195926f1c1e16548ad82a513d50cae69a81ff17890ca6349822101ea293c3498329044212f432686490c963c940bc8a3500120884344832b164a296a195c5bb0c16147a194c69304422484530404d809a3ee2192c9af04520b5e30b82d7001e383a18ec5b509750c5e07d831709350c6e18e831b042e08545d7431d99d22eac1118cf486372ea40f88cec862f214c34f863e861f07fc10b8d36861b2f446a481f1042e08246ac8d251e1234fa185d0b924b90c1e1a788c0860b2f3c1048d3c8607128c6a442fb9bfa2e345ef808719090bde5ef8b8d0f950bae27f85a885cf085c69142db8066499401a8bb285af18641ee846885a7351c69a840718c90b460ef878a82a70a240a942cf8c52150c84e41a1834226cc22f42cd83be335a165c4630c7d0b265d381ff198d0b0e66b8cc703f6332a15fc5c10b310aee07290e2856f183407d42a79a3e34e40ff8bca85471374414429d84223632069c5b909ca321c06985a8852b1efc7f642938c1a0022148c5e11c450a1e305800884ff001479e427d8d161d8c3c542738aea21aa138cc5719e214c4683425784ae35020bcc179001109ae44b84cc84d303d413340e981d21f82133c1df0e2d08ce1a888c083ab02dc1198ca903aa33ca119c44d1a6202dc119805b1a8a199412281b3106a386c1358ccd1a8a1c246a385551a9a33cc3c28d4b03c21ea401983b304d21f5a119cd3100b611346a280b704e200cc31d8233105609ac66687090dce351c5f786531ce212543fe8d4d0f52099a138c0b703c233ca135c1e719e509a63cb87091e2a351c5f787c50f7e02348288d4d0a0e099e3c28d4a846721fc37b86710466099c6a48b9d0a563b5c3b28d4c84cf016c33486f710fe1224372823084b703d40ef8d4484b31cd40d28a3c84af2c646b1424b9a82352c0fa8d26847f16e4217423588160f32119c40b07e908c620583f2824b109409242258842049203bc0770249088e20e81248443131409242178836049210ac419024901d603a8124841b105c0924209882a0492103c413024907fe208812483f7103c09241f5881a04920f8c41f0249077e3478124833f0a3c0cf40f381e634ea071ce0b01c507762ee84468207179c08141c38f66070a0e5c5e109ad071e1bb82ca8163177405840fd8b8603f20d6c0ef11b106ae326832a8353179c10b41a58f9a00220d1c5dd0495067e1ca82c283371b3410a417381221aa20b5c1dd1285058e1c989d882bf3b94272907682a7323c71640f398d214c46ae406f8cba16a202bc60d016d0126342865b009207440e580a11bfa109c0b9815900de057c0048e9b02a610a4079840300ae0fa40b1869f031237ac23488970ede024c3a18f8d02d606a20b1c1630b51015e74d8deb02f60624231911d0042083418e805682f7225c3b78e571f1a11947ed417381e61a1437981730012054c32d80491d3637f4213868500de118c34e8faf093a37ac27680aa82e700240a9865b00923a6c079868500de0fa43798faf02c713946f540f382be02840248dfd0852196c0b9816307d203cc49a84e700123a6c0a98fef0f9a14a2079cdfd084e072c0e681d101e600220b1c68500de1254241849102c600240cd802082e70024050865b009207440e58dfd037205cc214868500de3a6c0a9817b07d237ac2728faf0dde38ac0c78175026105ee6fe81d10396057c0b9827104d601bc05090332296077c4774177809a02fa0b9c42702b1057e6fe84270396)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c065828f0102080c5448d8904f1061e00485e10b7e0a3419685a882fb287473a8a3e81970a1c06540fda0a23bfc82a40cb851e00240c3806506d2080c0ba80cb01fa36cc82a913503c209dc1ca825502ab018c72240fd81960194040817906d203f47c480af03e6468207ec0090196061c174806501fa07940aa8c8d0aaa18e4079860d0e1a09720aac00903c202840658e07030e0ba403280fd06d2080c0ba807b1c8a055413b839504a9055613a8e3902fa09c2065c0091c0e061c1b4820302ea09ec13c91350686446c11c81e103ca1804004805d01963b8c4078dd90b7e08a42d4850b11be089c0aa41878012019407e8369040605d42df85e1030e00e421d855d0abe018c7ad8151051e08e46d980a10aaa16a46ec827a830f0a3c0048369223605d42df913520e2178403280fd040609ec13b8815067e0d0c1ca81510b52018c27589110ac103f60048369040605d409a82bb21c60a3c2f080dd1c72446c13d827706863e12040c00900ca0da40ba85bf0f2a335404080fd0bc20a3c14380f10576438c02f85a901ba446c748881504f503c60048cd50f9a03f414785e1061203c424b880f0d0d03c6004830900f6061c93f842d07f203c20c3c0090bc21e542df818681fb00240bc831f0f9a05d40e54081850e0024040806502f20c7c66a83690f9a05d42df82550bc207dc32c8e07051e07bc1598345079e139433a877b231a03f446689510262003c0cd4345801217841b48eab223608dc74191850ea50ace00485e1056610f4643810884ab0ba409a877d04e107de00485e10f2a16fc03c871f079e49fc1f8800f1b1502060328179063e020478480d2810301940bc831f010219dc069408180120204032817919aa1f340ba82871c0e0c7c07881cb85d204d43be801d803a10ac62c40f180121e542df85e107f603c40c3cff91c5639ca078c0090bc21e542df86c909ca03f47d385a90312119c10e40d3851e07da040c06502f20c7c66a808101a6190c1a240d381020c7c33b8344810300241b4871f202203c2032c00906ba14bc1c682031ad633541b489ed234a381c282828f0caa01940408ff90e3e39cc305818900ba01a43398078810300242978e070a0a469466a828f06d21f343ca8203071a27b406980e30eae0c44040818706d2072a040c1e30ce602020e5c00900ba072c809418780120da40c381e303c2072e306800901160954078406580120da4032856f0a0239cc49a81ca86c303d4052407988a601e215bc2b7001100d601a8eee86bf00240578f9f0c1a28a21aec203071a0da44f68179033a469445987550fad0d5e004860b00af015c00443559b3e0022069c0090bc2159c069434589a60c6a19ec04b0d290b8639b82e11cb90cee5d3820919950cd609b892a865b01a46ec42eb9c0e06ec0104089812202246f142b389da0a32135cc4704d509ce0258dc48417182404540a5814a05e451940a5865a284405d89cf05d6296470e8a2304e6295c3ca80a510d63edc1a889e71b3a2d144fe40a5865a28441758a5904e6295c3ca80bb139e387451182a122060ba42ef83651afa35dc8ac8fd11e063d9408580b30eb21b6c4ac82b310061e04052820b013e0ff443383af216a06b2159c2eb14b202ec4e78d7d05663f42139c0bb139e0dd40048c79130209cc52842eb865a284400483650b7e02ec4e783750f2e178c1758a2305420e443e68a57164e31e41748a5109ca01ba196c179146602ec4e78009065a29441728a5905d6288c3e68a57164e10d425682e8865b05e4519834f0176273c1ba8c7914ae069452c85df0d7a42aa194c7d300110bae0d28a5706a60bac22182e885d7069452b8371001231e45288115073610d4397898914210b661ba887a840b1274162849b1f1a118c1db828c80d705e44f1806b05d2002416c89f30f9a081427280090ace1f348fb89f10176270c4c0886b1afa27a484685dd13c2260c886810b031d08168fb89f113d61f844878875135a264c7db89e113be08144e142d982f2278c1bb80090176270c16c89f118f2260413989ea85b302ec4e1817913c601ac174800905b215d443582eb1f6d0b6605d89c31c3a27840bc89e3001227ac305860d02520b644ef412986ee1ce4434897902520c3e1e380730d1203ea175c93f0ffd0b96139919c85b32d1415889dc80d70b644f180090fa201aa16dc04b132101ae4f9806b2206270a035c2d900d6278a16cc2d913e202ec59389c285b300243e689f31e0e246c41380bb24ba270a169ca25017a27da159ca4f017a27f20eec11503b90a9e1b98fce8493080c6e3827684633cdc31541ff81b634ea0e2c00d08e501be175806e836706cc778823080b300a47dc405585b218bc457404b86520cf43268693009637f40ec805503fd012e194833d00aa192467b833d00aa0ca43268693038a092402c8f3b048a36f43d987bf06520cf402a864b0d26185c9378e0f1e9614ac0258c9f054e20e44588cfb18aa33f4337871b05ca1da2153c1b30cde33f202cc1c506520cf402a864b0d26185c31a82a705ba3d2c67d8c9f19f2304462a869904a60164679866319f90a9e02a83290c9a1a4c124ccb903d607fa0e2c64f06520cf401980550c9a19243498617050607bc18981c510561bdc15982490506071441586f7054d0ace30b83131e760914153c2a7193d) (ReplayFast.packedGroup 6 0x4440d28a62822303fc05d89d101b2440c174832905760444131893f1425044607f80bb13a2036425e910305d23874512836106520aec5a289ff018a296c09482b1142503fe26080a481b302ec05284c114c2274406c8179057503665af890f10ea2602065c0d902e1011606e80450041030614b8fc7011502fe07e82b680ef05b407f843e80b33d1c6ea8196809f20b402c402d8ff63ee2003c0070526013c10482871a8d001e0038293005a34d2027c00705262f14016c2870609001e0038293050e351c1e382e7179d001e00381df00ee030402780bf1bfa32d46ab87eb0cc631bc0168185106a386c06581090a7a03f409e849301ae310c5fd8c971c2a009431a8617032a383c1578dac8197355c3f58c6f034e145409e8c42817f013c6fe800703be01dc33b926f1c2e0b74002923301fa088c23e84851f4232bc6118d5f1a8e4a745fc404f83be34ac007c6770679001e0ef8077018237f40038d2b194619dc9378e171e960b740078c1909a6346c17380cb08d21a8c0274007931604240db8111000e001470784a50c2e0f8428381ca80ef2dfc5ae864d123d013e69682530cd6317c0278077027a02fc61c8083029a2fb2065c0cb095103060ef8bb917aa193433b80c11fd20f92060c6770c9a2c5c9378e171bfa0b740028ba3172a3cf4111847d090a2f145c98fa1010603045eb41b7864a1ec20d3ce111d8e185c13f411587520c4a087c33b1999043644b8188817f02fc086810f034d02fe0bf87e90fca20ec40681b7022a02fa171c1651bda148406e8020849337f412442d78ce60cf2126c6210c2e410c23f8df6842f0ddc3994215938a27e450389611401083666b8ba7041a332a0fdcfc7052e0b0a0b7c1fb19e1022e0458cd6824305bc79f8293050e085409087a91cee0c4a090cf3f05260a1c09086170ca60c4c07d41219e7e0a4c1438121042b08a407d412186c20b8c79f8293050e085c36786d306d604848b08214842f1884189416f85260a1c16b86491f8a37141b0833d0422353473b879d0f52352c38d821703ea2f04200921b02de499401984f3049a20ba10bcdff042d0b5e1498287011222fc1ab42298656262c31284e5021205b42d482d707ca26bc002822886571cb41f0866d07c6185c7f480b684df04240b68ee8842f07b413741f58656085c5da81f51779085e1958209042e344a1a2c0ed00cd0d0e14489c483f733fc0fd8cea863732b46ac825318410a5608485a31f1a1a8c14a855c862f1c343858d5685ff0dac92642eb9d621c0437e8d56816b02d451a422982da08a40038f2e85cb177406182d9147d0b3e0b28dae857702942608a348257042409542b382120cf413983f6855b26b44e442ab942a271c50d8a0d06ea252a148c4e5044d08566a58d5b042a349a146c109244909e61bb801311ae298213ac33d04e636a2095c16d0255081e6ac8d49040e34fa137ccf119e607d467540898112345c68982071a4102260448d3103f63512044c1f5042a34ea004c0890011098e172800884bb0f140044205840a002212acb610011090618b8008847f49fc0044229847e0022113ce3d0011088e1488008820f041c004412182420022105c575001107e62a3800883ef35fc00441f390a600220f7ce290011074646180088223044400441cb89b200220dec4a10011067e1318008833726340044191879e00220bac595001105ce6c2800882a33b1400441319bc60022084c5e1001103f62b3800881e315b400440ed8bc6002206cc5e50011034e26880088197180c00440a18c02002204ac5bf001102462ef85dd1619022e6638223174d0206076800880cf0e5416d4065801216ec3398f0d0bf61bca024c14d087900760048065037a06ec0dc8e0702f20da41018175063e019c04080490b4616941a5826f0c6613b407284ef0f060072024c00902ea05e4147806700ca06e40de81bb1c0e022c3be8dc100923fc42b3856b1e7a01fc19e820a809300240328067037205d40bc8e07051e06ec0de808b21f21e643be85e10c5216fc024855d1bee04c48388e2a8093019c03281b90efa05e41478081063e06ec1b4855900920a4c3eb815101e23e240e880fa8117002418f8369012204d46fb81310bc2446c838808b0ab6012404a87d6809301242a28f0903f10256004879520e217842df8b150a81022e00485670ad6397c2a586091e0a0cf40454091801200742f0855f0aca15ac03f90b0810300240338065037205e418f81bd03760a3c1b4820302ea16fc19f8347055a0bfc0408e131eb60bac0c88969012a263404885ff0bfa0952040c0091c0e0da40ba911b20e20644155877b003a17842af898d0c1215ac07e807f067a0c6a00ec01d05d1019e004806503720da40ba8797072a05a415682ff00ce446c04080d9014237d43058186814300242f187971f09020600485e30f2e3e1471f40678012019c1b48169072a178c3e6879700ca06ec14781b90406384c7ad8191048238fa033c00906d205a42f180650372067c8388f5b1c7d0196004806502f20c7c14380cb01020da410181750b7e0a3c0509071087a04d41218d8900ce05cc13b40a1852601940bc831f0196034c0cd828f03de02840258e0706d205346d9800902f216fc0408287029a01941b482030fae36240b482cf1c263fd4367810907aa16620cdc06502f2)) (q (ReplayFast.packedGroup 6 0x4ce4e883431381040600d85df17b242ac1a981f702c503de06d85df168a42ac1a789f481b727444e3834f18f5024602c801b017600c40918091037a0a1c069839904a60632048c9c905a62f6200cca5b14c228944f485b50031016605d8a6b0062006c1cc830900b227cc00d813b00e229da02cca6b0122016453b4091850e3354099405980360e641848c7880630ba405d80310122016406d89a114b5036e08082e880b30a1c00d8399061211ac4e889d322ce1b842a6910f122a24744e189c907a221d483880af24d203ac4e382a1063204640cc88af01a23254397805909f9024605d82e913b602444ed828700360e640be81b313e604cc05781188063006c05d803114d6298c4ed8091050e0ba4099813d0166036c11082a3145e0bec07b413d85d2036c26e89db07320c2481a8823114e25ca099c0cf024603442198c2480630ba401886e10442036c00d839901760c243af821e8063006c05d82e913a249ac4e8803105d103de1498d3081ab177416c810b06ea0d44145894b1be6285433c80d5144d02f64ec831d13a5027e4e889d9138a1b941108152806304f448d402b8216035200dc0bb02f200ac51f89cb0552006c17481790056251451f401b817a05e405d89cb0062034c0158a3f146a006c4fc80c5056228346bd80b321423bd448b87ef103224541e887d72296027c1ea821d0695027e51b80f7132a365c187814480fb0d9c1508795013e367478f826b035900c6149828702f200ac51f8a350dc208840ef8d4505ae3522015c0a1017a05e41c88a350056077c16d822105260a1c6a2402b805602f406980c5017600c43ba812f026605ec1fc81a5221a1e5c0cd85a308ca118c08182610de60f6400e807d0481066e050816503e604e42d484eb041105ee0508775025e03140b280d3034a44343cb8f39223a07cc09c83470c663aba097c0c5025e42a2099c0bd005604cc093c127015504ce05080bd005603140b2910d0f2e0a54074d11d015500c6062877500623c5c8548e90806302840628165034a44348f380cf006205ec3aa403181a60f5c0de826f048100ae14382e9017a05e41c88a3501d2066c06983d50056412453280890cfa03b2015c2e9017a05e41438391146a066c07480d30176272c08b80f107aa11ac015835501f604cc13781d903ca07ac8a5829c80571a2417489cb022e069451e8391006217fc4d58c6308f6313462e8b99141a00ac35882e0833702840ef82db05ee07fa074c0a1017a05e451b81a5147a096417488f7141a0a8418c836501d203ac848910b099225c2074c1790176272c2da80e906422c8205ec1790179047e2468078817b02f41748a1f0eca02ec4e5837b02260eb41278975104628dc07584db0fde0cec16840bd817602841c28a3f0f2e02f451a80d3018a069451e8a1f139617741c38a3707aa44b40fe819b1c46450c08f87210ca2053410243879ca620846c18e67221203ac83889e2817b0e1451f8a1f146a02f40ef80fd146e09643c688f11afa02ec84689ca817b28d41108385147e0e1c1ca839701790e1e05081df05b60af205ec1df146a27e406780bd0dca309416b8c20870b02ec0bc8a1f1c3a272a1c1c9c901862892065c3651bc9017602e805f019507f60fe81348073034c01c42e380be0b8a102c16504090c6e1c6831a825703f409542eb8db60baa153c34f054d01560cc8054823f031408f437f818a2f0a044c44d01110dde0b6899681231764048434b81fa2c52078c0f109d10d1e06989ba867703c48a0432f82da3eca195c1650bf50a4607e8290847f03f411f4329812a133a192c16d0a3d07f607881fc862b175418a431b83720d9423d83190542200c6f38fda86130c241c18375147d0c264e5837713b50c168158b5e85cb1d7c6a642bd85263512132c3d5043a383c25c8f1884c3025419740bd939602f44fc41b594020a2451b41719d3e0ea47f4410989a605c207dc07d00f60082038ca6309e60a2c1d1887110de23743f78305018a01c407d8739143a0a2c1d1886b1afa02ec1cc89db036a0b94846810b01aa28ba07dc7a9018a04246828cdd0f1a079c344829301f6453438f84830c3d01c614583a310e2237443787ef060a21ac6be836d09e60e64108924d0e5e1e34344868d04c23364680829703ce0a4c05d81d303b609145e780fb13b632bc64983c706ea4234434807084c31a241b6924d0d761c1c05280d3017633cc6668eb1036a24b413282611b7e0af48de430583be08844bf878c85cf116c49b428da21a0a343aa418d82ca21f424e8fdb031a1ddc7c641b3822e0b6202dc67100b606ca16ec0fb02aa113210cc219055e012c0ec81ed05ba371418842dd855e07b409a8c5708560ba214ecc6118ba314c6248c4d18020a747e342af85260a1c04442ad815e08a2076c0ed243900e601c83d9006e3d144dd830920e20b2c24d427f852607d2137c0091b01094e36687d6847b0e8c6ca8b3c845305940c48f9f2501086e14981588413194c49a41f183e2335a0fac44f03e907c65d381f11999072e1498ccc836f077c18d41978c5246c20caca5b18f229820c2c0fd04dd05c607d8229016d02fe15980be819301ac07f821523e235f443584b1019228da09ec82724b9044611e81108273059424e4129821204e2088c21b00d503fe4e989d9055a272a06cc0ff01b2) (ReplayFast.packedGroup 6 0x4601882d701da2dca007c00500620a1c00d839900d60a2c007801100be01fc79b803d003e3ce414981f2803f006c002806b05160a1c13982c303ce05ba008c0a100360e641438031000a01ac145800f0f2e059400882730aa6047c05b4011850e004416b80568023028400d800500d60a2c0188287073238fc0d28297041a0b2419e80d724860ea4088400f81421e5c0b2840900da3d2c2a88e0f05fa06a48869043052e45540f885a908fa022a002c01100460014031807f1e820ca2002c005050e004402a8022800b011c00f8011000a0a1c011800f1e7a3a7c30b831305260bac186400580620044011801f0f8e0bf400280691e7a3cec147824880d3008c143801105fa018c02ac00f056d008e050801f002200c40d282870046015416d8285067e0cdc1a088af1cfa01a4125807503d6079466f82a480d348cc023c04706510156143805700d2008c00f801102ca269c28980af20e20da411880551b5901a600882ae804700c400f8011050e0a4c0118089016e079c06b89a7086d008e05082db03da078c0f48337068208e41529243091e07d200fc0a1002200c41438023003e057c93782db066e0d0403481ed03c607a411c82a5091e12540fa4069814200c4008801f00460b5c82180ed050e057c937804585d20a1c09a8270803f028400d828700620044011804505d2013402b8dfd15f2021c0d082f717be0e441ca801f21720a1c0db9226809b0ba41438c8d055e0f7c72f81df01e5011605081911dca380c70782fd049a41c2011c03100461c84022877106bd011601881a50022008c1398b8d055e409c75d402385260044018828704e61f0c3df8e6f00460f7c1ee8487008a142483840458142081c011879701520baa011c0a102ea0bdc0444011814200c414380d300220f540118045009a1f0c53290e11c321dfc2738324809b00441ea828701a60134292814d057d0136011801107aa0a1c01880d3034a01348249027097101360508287006201348218e3f01a600441ea80230e5e006c02282e9034a1a24057849b0d5601a409f8b27068501a600d83a310d621b44388d7d1b0623749138e650e221b94530404d850e034c00883d5004601a4018804505d21f1c16e806504061d5414784e701c60cec1aa8d671fe609c2022c045009901a630b864b20910136050839107aa034c73787cb0eda11fc3b98a651f3e192c12a404587aa034c0d280af20820afc00e84b9032e1bca011c0a1002200c43cb84e522860b3c0118775025e0872011c0a10022034c896914309ca0f541438023029a07f4820849b0b36157a011c0a100360e64018801101a644b48a18b390f2e0a1c71184e5059e0f5427981a5042211ac0ad839700d201dc3df8295019e380c4d180a7020e3ca417180450e9e008c1288245009a2ea401a8b9a809b02445f58c0f010605dc0e4804c812300d411a8c0317ba21e40418f4902ed01de2729043175a0cbc32584c280d3139403b80dd16f624e40c7859b0985004605080111cde00c405781bd08fe01a401881a520e20da407f80df02d1005e6f5828701a63e646b381eb19e632ec3828d02802302bc05080310f2e069403482870f7e1f1c04880d3037a1d3411490e10cfa113405682c50ab60ba40088e7d04ae037483840118022005c13040ad814200c40d28797050e059424182ef223a038407280e705d2095c1178f0f1cf9024612891a321321b62034c2870062034c0348091015e126c0de834904a2252400e40a7815a029c01084a72151033e0de8f3b015a029c318892a812301a40508e6f050e034c01881a5015e06f423f810101fe2eb41e08b1314c901a605080690d8a0f5c01881a50f2e02ec83882ef1c5e024408089490de6033c33e80f682030284018847f010203fe00d8399017603fc1ba821505120e8c4358d7d0fce0652048cbad1eb901a605083d70062069400d839900d239bc23f80bb01fe0dd4057907101d638bc04887cb175a093c1744091833211e2034c3d701a601a43148621055901a601887c707b2034c048867d0de60404099832d00d23a4409c4133812200c41ec87c70cfa1bcc101880507f60a3c0714101834218c419a4091814200c414387c70f7e0f64069879701ee024431881670de609442b090e109e202dc16780fa81ef00c414387c707b2034c09b880501f6028405b90e10de6080c1478fde8123033c7e982032065007e143801b05120d0c00f89f6806302ec01840598442099a018c01b07320c2402c8a6313b61774048801b0062409c4f9828b0bba0e9c51784310485024600d8a1d01220a2c14489f3003a2822048c0a1003600c4143839906620c1c43582e91afa13947298161145e042c77287770ede1f5c3ca89531332088a02cc0310036016403e83510a9a27440fc8a1280fb01f400e812301ed01f63ff89c303f2277a02cc01b204e01ac15a854d10d6082c4e840318062006c04887ff00b201f46d889e880fb02ec00d8059056a153443589d11afa35dc8a88fd122b2403c7b38f65144a02cc085875913fe1b6c8c1403181220a1c00d839900623f1c14b812301a2336a018c0910176006c02c803107321f5c03583510a9a27442ef915105b22894085838d00f90246048801b073233543eb4091803602ec02c8101015e048c07b90950122433409941018176006c02c81230202))) (q (q (ReplayFast.packedGroup 6 0x1aac361801b003e12f404689d10b52116c2ed914709b60c9c2c94017938a0d0c37a87b6802b066400280a50b660c6c18c84c7138a0d0c06580eb07461cbc435886d1aee0f4487f401189ba3dcc1608015038e0d0c4e4802b138d003e1cc80bb0612001405285b3001e0ba4881817d2112497459a83511042031c03583d10881003e002839901760c2405285b3001e004400b801914ee01c4517836d00d6080c147801d0232066411d80970d56298c84688251659007e0cc811906fe158c0a6921902d5006e00281208033001405d80a50b66177c70e8f59145a1d6438f801906c2003414982871a2d006605085df0f22051c00280a5018a0e0c512810b08b6459c38c855e802f0284008800f000a02942d9872f0e72005c70e8a2d14163a0c3558121018a28947bc845b00d6202c2be8118802f028439c872f0022003c0028a7700e22874741806b03320264090828f02320314051890103760fec03d906111fe1a44020820e8023003c00280a5003638745a289f6801f00141cc80bb06120294008872f002e003c00c801b9412275453140198bbe2d147ac8759003227d41a781c3215500661cc831912b20064263819901d62d5c0858f35062206fc0e0908b185611e200cc005014a01ac14b8fc70d76330a00bca77002e0ac436c4011912e02ec0028399001e005c0088287052e3f1c0044017873229dc5a2821480231c7c7418e4305260dfc090400f800a02940078283051e0e8c03588710d76237413480c500221c7c0388293125a0472008c005014a09e453b400f837200140078a77033a47dc163400f83721e5418d801d0ffe01ac1638070801303640e54007827e067451640058176001c00483d500360014018806b051606948fb8399017a48a44368d83001e1ae459e8a5b108e035410a400f803600141438031000e06948fb806b051648a44358d7d06ea00241ea801707ae29841ad83792112042c14682e880130a1c018800701a60694002800f04820024008814d22850046003800901a60a1c00781f507f600c40d28005048200440f780170eea049c7c64017800a00c403581a5002e007c35c8a2c802f006c002803100d60a2c0d283a310d635f400c908d017602f2008c0a1050e001c01880d3034a00140078241001207d41fd879702ca0234074400f801200c400381a5000a01cc00783f907f600440a881310d562de43288465225a005a00fc01b000a00c4035828b034a28b411e8a26802f006c002803100d60a2c0d291f7073202ec13080bd1cfa0aac1ba922910da360c3d0897914d1004600383fb00360014018806b05160a1c0d280370022168c232810301f602ec07883a3017a21ac1ba80191afa4234513813b14590046050879702ca03a2007c0a1050e001c004803101a60694002879702ca113400f800f011a01ec074400f81423c94195855b009624ca004c0a10062001c14380d3001e00442268009072a43846b3804b03d6076416a9217017604d400b401f82a20b2c0984017801e001c1378031050e0044069844d0012359c0f581d90a660112004c007001e01ec143800f0022001c00d8399000a00c4035828b052e0ba4069844d00ca007c3e18017001200e46b381d9004602ac01084650261008e003801b073200c40d2800501e238d4064400980ba322c00480cc802f001c069828700221134018801b000a01ac14582e907320a5c032800f003e19d402f8016803f410c07681350c71004600782870062001c06981a5000a006c1cc815508722994824808107520a5c0ac400f800e034c143801b000a00c4035828b034a09047cc81f5029a01b4007892d1861003e1438048800f006c1cc8287006200140038011003e008c007926f04fd007e2728185017d004600d8005006201ac14581a523ee02ec008836f07220e541d0887103be237404f835b0d7230d402c803a8023028414380070526006c1cc8031000a0694035828b07ba0f7c16d801105ee02dc026807f101e1efc030801f0da21a8414082970599007e1758206802302841ee879709ca388c0c282cf0926118c05b9041090e380c132400f814201e4060839505ed001e00f8005006200440358287001e09d401e8079016e122c0d280070d72011a01ec031034a00f400f800500d6011c35c8171000d011e1438011001e09d4530822103be0af201ec01f00220a1c0078275056d007e008800f000a00c4143801f00c6151430e81292146069408a401f801e004400f800500360e6414b828704ea07ec4d3803d1e7a3cec10d401f80220a1c018800f04ea06a41898561003e269c01e807f101e06ec3df827b03ce0a4c2614011801e00c41438011004600f479e9123008e006c002806b05160a1c0188023007a3234174807f101e01540f381bb006201143df826d20b901167be804480ab00c414390090f7e18e2023c01b07320a1c01880050022008c01e8f3d134e06ac14b8f3b0bd9008e0508c8d055e0b6c1cb8218802302840028031050e006c1cc801100460bdc1ca81a70181008e00d8399050e00c40028057002302849378046801f02840028031050e006c1cc800f010e00440118047808e01540338fc7052e0b2202ac0a10f2e0594326834505ea3f1c14b848d021d011e311833c8047003c04383570023003c04380110c0a09cc1574011801e021c0088605055d) (ReplayFast.packedGroup 6 0xa4c6a287051ab21a743fe8189034a1ebc2738a091f1205340e840078526005c003801903ae07b40f181e9067a1a240028001014a006c010803100660a2401b8011051600aa008ccb30022352a01bcbc100222e82019c1cb193a1304639402b80a60a240198c750c8a00a40154033973a004441a803324ca3ff2018cd411906332c5de8ca70c8a00a414580510057013c0c94021802a0ba43448007002e006400d81e303d2192410b833d1e12067c0758b2f004e05340104027834a008e05d89da8043001436a814f0425006e00080050e5e1ea43c6815711e60c646c180b88033001414980d919e5001e344800705260014052801505d2340435d806b0d6e33cc38580190745001e0028293000e03646a34007800a00541748689042e029435b86bb000e01ac00cc86b10de35f43f7925d0f1a1cbc17f8020800f001405286bb00d61adc00083a30512001c1b581a51412078c82a40178526005c00280190d22048200cc6730036006467981e916d1006600280190149006e00280a51a8e006634880f4802f001406c80170526351400c8d491d621c0c30381cb0036069473b401b851e048a00cc67d03a9005e00280a50526096a00ac0a10002001427280170036156c3bb8771145e006400a80bb13910066050801709ca001400d855b0eee006200dc3f90cee06140844017802e006c00cc001000a28b405c890b112202942db86b702560e6406c8a25120a0f1c14881751672006200dc0050732005c00d80d909ca05b43eb8797221a0ddc1be8391039e1b6c3518fe108d21bcc0498023052633ca011c0a10216001406c80a505f20bc413b806f05060d344688a61077a276200dc4e5000a006a00bc4e5000a005c00dc1850566042200bc0a10f2a13940b68005002e006c12e838f21f604b42d4808f1fc215742348f8701b21a9c149802302ea3c2475840238f2a0a4c3d582f319e5006e0508399002e06943ca84e502da0db449f85a90036493439f874503161a9c7d780a107320c242728005014a008c03e90371ef221ac80c89d08047028427289db143a298c1a782a70bba260c504810b071a13e41d8818706020a0200dc4e50d3e0cbc309810c802f000405d89c9002a069451740158002098c49f8a0a80170a4c6a4400187320004174800b002a005c0d282df127e007406881a5127e0c7c00e800501b2048c1498cf8802f0284002839900020ba400a84e501fa002c3ca80ef002e0b7c49f85a9063e036400c869f065e1b4a00cc29319ed0056005879d001a0054005879d001a387400d400b800a029400c800b003f003453440198176006400f806a80330dc41459037002621ac00c89d8803f001400082e90256029400589d9003e35b443580199afa006200fc369027e333c00e4017800a029435b800d0d56007c70e80170046455c00a40239c3a008200bc005003e029435d806b003a02ec70e8016803f001405286bb00d6007c01181a5143a007405d8a0913b60a240ae4023800a029435d806b0d6e286c00e80bb027e281c0ae89d8803f001405286bb00d61adc00686ab00020ba41b1801f14d229dc011802702e605a414790ec804f00340828a688047001405286b7140e001405280d914c2116c37281dd004302ec4ec401fa2ae006e0d28a6a802b02ec4e94001802a0dc40008289002600343b280050236383405284af05da0c8c0c1829f035e400c435886f04021fbc492878b0d1a267200ac00105120052009c00500260292000c00502361d941b880a500023834009800d0002046c3b2837100360e74435886f10aa228c3f784af05da010c492878b053e122434688e6803700041b88323095e005642c886f1ad90006002811b0eca0dc4052828b00360054191834f06a612bc006885710ba215444788ab103623c4021814102860b443c5802700a61c347dc87f91bba201c409824701f211dc000809c802b1d940028371014a00542c2858b0b1e164422e8445114a22b44518d8310be23c45af84b5095e24943c5827d053e1a3400681811339005600d876506e200543818be28037001408d876506e2029435986ad0e121e2c4788855114612bc176804303060a7c33884b70911005608d87651f62422408d876506e20054257885710ba215445588f100860b4413e801100b60c542ea88d50a6e052c042858d100100560bf800502361d940528333053e0a6c00a8043114a228c6c1814911e22d7c492878b04fa1a343f188e30e7a0036279800c802b0a6c14f833302fe001408d8765014a19c4244883511ca004400a81df0d1a016c53885d510ca242c45488f916be368439e8924802b097c3874011800a029407a84c100b5003e002819d1391003600280a5001e00441ba81a5002a0e8c438888b11ba006c1b0800d03be09a4092822510d2127c03983eb1436392c143827e803700140078011034a00541d1886b1afa497417480a50b66031400c8a2d0eea443436d80a1000a35f492e82e906ea029406c81a3032900668468a60802b003c00881a5000a0dd405285b305060a2c09f806b072a080c1e0819d003a0a6419c8a2d1b4e1aac8bf8097111a2cb40ca4011801e02ec0d289d8801f02ec00789d913b6004417489db000a02944e88f790dc201ac06d80a106da001438f879513b61e4404a80a50b66066400a89c9002e195408c9055012e)) (q (ReplayFast.packedGroup 5 0x5e43c88001028e3bd406189151232042c3f882e707d608fc2ae8a3709b63dda001c179000228fc0d2800905d2001c05d8002800f001405280011206001c3c340038002272c0a38005146a002417485d5014a069451e85b70f1e116c6be88fb1022138c0008a37000a00241748117014a069451e85b70d6e28d449d9005193202c419080b50f4a2424485881911222cb44828097005e0034820800313c6283443c8e89048e050a004c005014a00040d28a3d0b6e1adc15d800b146e09643cf89031212242c6be889d11220024062800d0daa0042006c001146a1e5c05d89cb0bba394c1ff8013143d002e00280a50002069451e85b70d6e28d407e84e50176272c2ee800b2022003404b80a3165a040c4469207143d00360008005014a410400e89d513f1002e00080bb1396139407e8005014a069451e85b70d6e28d44f1878706b20e04484890b10a222445968905012e0f1c8208175044e283439780eb0572361c01f8a1f097e1982004c005014a16dc35b83610389001e00080bb139600140528a3d0b6e001c506801d10ee27e43bc8902800f000405d89cb000e28dc00280a5147a16dc35b87972082041400488211046360c42c8f610f3e0c84191872f095e287c4be822d0901002600089cb022647c46ce89f8800f00140528001147a16dc35b879704b21e9c1d6879f141a287c4818d9d1afa47c44fc4001800a0294003800f0012002c0038005014a1e740068a6b000201ac7bc8a5a8003002c003879d001a29ac0008a270f2a02ec4e98b4500262802007c00700020e64145806b001e1e743ca800d144e06d4009cd9d0039003e4db800b800e000400280a5034a007c1a98b5f121e21d400580bb1f6e2722005c007034a002c145806b05120e641ae80bb0429002e0038005014a0026182801e800f0a1c00a82e900120a0c185800700020e6400581a5001e001424f8297048a1b546808d5703a6079c0ed81df195e2f3c6498051036200a4308400f8506000405d89d900260dcc00789c480170024141801505d20e643eb800b00d6005c1b59157249a1cbc04d817d0045005e00a82e900120a0c1cc87d7001601ac00b80010c261ebc615822b09ce07440758b2f1ee628bc4ed838f13d9002e1a8823323ea008a004c005002a0ba4052800904220a2c1a886bb046647d466c80270da900260028009000e002c18b82bd000e0c5c38480118526351a005c005002a0044381870d00323b5c0054019852635246a68785080a352a008c005002a0ba40038121042e33fc144806b002e000400d8011046e07340f08bf7195a2f34012805100590046002812109e6324401a8d2107b6) (q (ReplayFast.packedGroup 1 0x1c17485d705260a1c05287b512321fc463882e701660fac1728ed70605001e0bc8001146a001c05d89ca800f028400185db0dc20014052845b050e) (ReplayFast.packedGroup 0 0x18179000228d437080050576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30499 : (runProg 6 (evenMask 217) (s30499,get4 s30499 0) p30499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h56 h60 h64 h72 h76 h78 h80 h84 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30499 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3365,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1057 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1812 u103 103),(R Z7061 u44 44),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u128 (R u80 Z2471 80) 128)⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨Z1200,Z5233,Z1200,Z1200⟩,⟨Z1954,Z7531,Z1954,Z1954⟩,(R u113 Z2615 113)⟩,⟨⟨(R u78 Z502 78),Z3868,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1401,(R Z5794 u103 103),Z1401,Z1401⟩,⟨Z2164,(R (R Z7713 u28 28) u44 44),Z2164,Z2164⟩,(R u56 Z2846 56)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z6660,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 Z2301 45),(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z4839 u8 8) u72 72),Z1118,Z1118⟩,⟨(R Z1839 u44 44),(R Z7152 u44 44),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u113 Z2511 113)⟩,⟨⟨(R Z270 u8 8),Z3715,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),Z5424,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z7589,Z1976,Z1976⟩,(R u113 Z2714 113)⟩,⟨⟨Z538,(R (R Z3983 u8 8) u72 72),Z538,Z538⟩,⟨(R u29 Z1468 29),Z6068,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2184,(R Z7748 u44 44),Z2184,Z2184⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z924 84),Z4486,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6811 u44 44),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u109 Z2320 109),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z4859 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1859,(R Z7275 u44 44),Z1859,Z1859⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z323 u8 8),Z3763,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1342,Z5525,Z1342,Z1342⟩,⟨(R u56 Z2033 56),(R Z7639 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z2768⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4008 u8 8) u72 72),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1490 93),Z6460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2219,(R Z7779 u44 44),Z2219,Z2219⟩,Z2979⟩,⟨⟨(R u84 Z971 84),Z4706,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6856 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u109 Z2360 109),(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1178,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1178,Z1178⟩,⟨(R u45 Z1886 45),(R Z7363 u44 44),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z441 65),Z3837,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,Z5623,Z1374,Z1374⟩,⟨(R u45 Z2090 45),Z7673,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u56 Z2795 56)⟩,⟨⟨(R Z747 u16 16),(R (R Z4031 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),Z6560,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2239,(R Z7825 u44 44),Z2239,Z2239⟩,(R u60 Z3006 60)⟩,⟨⟨(R u84 Z1029 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1759,(R Z6952 u44 44),Z1759,Z1759⟩,(R u109 Z2409 109),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z7103,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u80 Z2479 80)⟩,⟨⟨(R u65 Z221 65),Z3651,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),(R Z5250 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1961,Z7541,Z1961,Z1961⟩,Z2628⟩,⟨⟨(R Z509 u76 76),Z3876,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1406,Z5816,Z1406,Z1406⟩,⟨Z2171,(R Z7718 u28 28),Z2171,Z2171⟩,(R u56 Z2853 56)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4340 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z6681,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 Z2305 45),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R (R Z4843 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1846,Z7180,Z1846,Z1846⟩,(R u113 Z2515 113)⟩,⟨⟨(R u78 Z290 78),Z3721,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1293 93),Z5434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,(R Z7605 u44 44),Z1989,Z1989⟩,Z2731⟩,⟨⟨Z555,(R (R Z3992 u8 8) u72 72),Z555,Z555⟩,⟨(R u29 Z1472 29),Z6096,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2188,(R Z7752 u44 44),Z2188,Z2188⟩,(R u113 Z2934 113)⟩,⟨⟨Z934,Z4512,Z934,Z934⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6829 u28 28),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u109 (R Z2328 u77 77) 109),(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R (R Z4863 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1863,(R Z7313 u44 44),Z1863,Z1863⟩,(R u113 Z2549 113)⟩,⟨⟨(R Z347 u72 72),Z3773,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,(R Z5534 u103 103),Z1347,Z1347⟩,⟨Z2041,Z7652,Z2041,Z2041⟩,Z2778⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4016 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),Z6480,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2223,(R Z7799 u44 44),Z2223,Z2223⟩,Z2991⟩,⟨⟨Z988,(R (R Z4772 u8 8) u72 72),Z988,Z988⟩,⟨Z1723,Z6860,Z1723,Z1723⟩,(R u109 (R u78 Z2364 78) 109),Z3254⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R (R Z4887 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R Z7377 u44 44),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z455 u77 77),Z3852,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1382 u28 28),Z5692,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2116 109),(R Z7689 u28 28),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2807⟩,⟨⟨(R u80 Z756 80),(R (R Z4044 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6580,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2270,Z7844,Z2270,Z2270⟩,Z3025⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1763,Z6979,Z1763,Z1763⟩,(R u109 Z2421 109),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3403,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z4829 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1822,(R Z7120 u28 28),Z1822,Z1822⟩,(R u49 Z2493 49)⟩,⟨⟨(R u65 Z233 65),Z3675,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,Z5279,Z1229,Z1229⟩,⟨Z1967,(R Z7546 u44 44),Z1967,Z1967⟩,(R u84 Z2664 84)⟩,⟨⟨(R u12 Z516 12),Z3880,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1410,Z5852,Z1410,Z1410⟩,⟨Z2175,Z7733,Z2175,Z2175⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z901,Z4368,Z901,Z901⟩,⟨(R u93 Z1592 93),Z6696,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u45 Z2310 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R (R Z4849 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1850,(R Z7231 u44 44),Z1850,Z1850⟩,(R u113 Z2519 113)⟩,⟨⟨(R Z296 u72 72),Z3735,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1316,Z5479,Z1316,Z1316⟩,⟨Z1996,(R Z7614 u44 44),Z1996,Z1996⟩,(R u56 Z2745 56)⟩,⟨⟨(R Z559 u76 76),(R (R Z3998 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1476 29),Z6272,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2209,(R Z7769 u44 44),Z2209,Z2209⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z957 u20 20),Z4616,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u128 Z1650 128),Z6839,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u45 Z2332 45),Z3209⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R (R Z4869 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1867,Z7335,Z1867,Z1867⟩,(R u113 Z2553 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3806,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,Z5557,Z1353,Z1353⟩,⟨Z2067,Z7662,Z2067,Z2067⟩,(R Z2782 u120 120)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4022 u8 8) u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1502 29),(R (R Z6508 u28 28) u44 44),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2230,Z7804,Z2230,Z2230⟩,(R Z2995 u124 124)⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1736,(R Z6865 u44 44),Z1736,Z1736⟩,(R u45 Z2385 45),(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z139,Z3617,Z139,Z139⟩,⟨Z1192,(R (R Z4893 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1943,Z7390,Z1943,Z1943⟩,(R u49 Z2591 49)⟩,⟨⟨Z469,Z3858,Z469,Z469⟩,⟨Z1389,Z5723,Z1389,Z1389⟩,⟨Z2133,(R (R Z7698 u28 28) u44 44),Z2133,Z2133⟩,(R Z2835 u120 120)⟩,⟨⟨(R Z776 u77 77),Z4194,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1554 29),Z6608,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2291 u76 76) u124 124),Z3042⟩,⟨⟨(R u84 Z1037 84),(R (R Z4811 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1783,Z7010,Z1783,Z1783⟩,(R (R Z2456 u44 44) u64 64),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z4833 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1830,Z7132,Z1830,Z1830⟩,(R u113 Z2507 113)⟩,⟨⟨Z257,Z3707,Z257,Z257⟩,⟨Z1254,Z5419,Z1254,Z1254⟩,⟨Z1972,Z7559,Z1972,Z1972⟩,(R u49 Z2682 49)⟩,⟨⟨(R u12 Z521 12),Z3884,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u84 Z1441 84),Z6016,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2179,Z7742,Z2179,Z2179⟩,Z2893⟩,⟨⟨(R u84 Z920 84),Z4442,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1606,(R Z6772 u44 44),Z1606,Z1606⟩,(R u109 Z2315 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z4853 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1854,Z7252,Z1854,Z1854⟩,(R u49 Z2525 49)⟩,⟨⟨Z318,Z3759,Z318,Z318⟩,⟨(R Z1333 u28 28),Z5492,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2002,(R Z7635 u28 28),Z2002,Z2002⟩,(R u56 Z2749 56)⟩,⟨⟨(R Z563 u76 76),(R (R Z4004 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),(R Z6424 u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2213 u44 44),Z7774,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u84 Z967 84),Z4670,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u109 Z2356 109),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R (R Z4875 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1871,(R Z7351 u28 28),Z1871,Z1871⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z415 1),Z3827,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,Z5570,Z1357,Z1357⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7668 u44 44),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4027 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1509 29),(R Z6544 u44 44),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2235,(R Z7819 u44 44),Z2235,Z2235⟩,Z2999⟩,⟨⟨(R u84 Z1025 84),(R (R Z4782 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1751,Z6876,Z1751,Z1751⟩,(R u45 Z2395 45),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3632,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1196,Z5210,Z1196,Z1196⟩,⟨Z1948,(R Z7505 u44 44),Z1948,Z1948⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z484 u14 14),Z3862,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1394,Z5752,Z1394,Z1394⟩,⟨(R Z2157 u44 44),(R Z7708 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4246,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1564 29),(R Z6632 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 Z2297 45),(R Z3046 u124 124)⟩,⟨⟨(R u84 Z1041 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1799,(R Z7017 u44 44),Z1799,Z1799⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),(R Z7084 u28 28),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u80 Z2474 80)⟩,⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z5238,Z1201,Z1201⟩,⟨Z1956,(R Z7532 u44 44),Z1956,Z1956⟩,(R u113 Z2616 113)⟩,⟨⟨(R u78 Z503 78),Z3873,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1402,(R Z5795 u103 103),Z1402,Z1402⟩,⟨Z2165,(R (R Z7714 u28 28) u44 44),Z2165,Z2165⟩,(R u56 Z2847 56)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z6668,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u45 Z2302 45),Z3051⟩⟩,⟨⟨⟨Z35,Z3463,Z35,Z35⟩,⟨Z1119,(R (R Z4840 u8 8) u72 72),Z1119,Z1119⟩,⟨(R Z1843 u44 44),(R Z7153 u44 44),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u78 Z281 78),Z3716,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1286 93),Z5429,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,Z7592,Z1983,Z1983⟩,(R u113 Z2719 113)⟩,⟨⟨Z550,(R (R Z3984 u8 8) u72 72),Z550,Z550⟩,⟨(R u29 Z1469 29),Z6080,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2185,(R Z7749 u44 44),Z2185,Z2185⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z925 84),Z4488,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6813,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u109 Z2322 109),(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1147,Z1147⟩,⟨Z1860,Z7278,Z1860,Z1860⟩,(R u49 Z2530 49)⟩,⟨⟨Z326,Z3764,Z326,Z326⟩,⟨Z1343,Z5530,Z1343,Z1343⟩,⟨Z2035,(R Z7640 u28 28),Z2035,Z2035⟩,Z2769⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4012 u8 8) u72 72),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1492 93),Z6464,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2220,Z7789,Z2220,Z2220⟩,Z2982⟩,⟨⟨(R u84 Z972 84),(R (R Z4769 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 Z2361 109),(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1179,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1179,Z1179⟩,⟨(R u109 Z1905 109),(R Z7370 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1377,Z5652,Z1377,Z1377⟩,⟨(R u45 Z2096 45),Z7674,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u56 Z2796 56)⟩,⟨⟨(R Z748 u16 16),(R (R Z4032 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z6564,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2240,(R Z7830 u44 44),Z2240,Z2240⟩,(R u60 Z3007 60)⟩,⟨⟨(R u84 Z1030 84),(R (R Z4802 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1760,Z6956,Z1760,Z1760⟩,(R u109 Z2411 109),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R Z7107 u28 28),Z1818,Z1818⟩,(R u128 (R u80 Z2480 80) 128)⟩,⟨⟨(R u65 Z226 65),Z3656,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1216 56),Z5251,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1962,Z7542,Z1962,Z1962⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1407,(R Z5821 u103 103),Z1407,Z1407⟩,⟨Z2172,(R Z7719 u28 28),Z2172,Z2172⟩,(R u56 Z2856 56)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4342,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z6683,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u45 Z2306 45),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R (R Z4844 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1847,Z7207,Z1847,Z1847⟩,(R u113 Z2516 113)⟩,⟨⟨(R u78 Z291 78),Z3722,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1299 93),Z5441,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1990,Z7608,Z1990,Z1990⟩,Z2734⟩,⟨⟨Z556,(R (R Z3994 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1473 29),Z6140,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2189,Z7754,Z2189,Z2189⟩,(R u113 Z2939 113)⟩,⟨⟨Z936,Z4546,Z936,Z936⟩,⟨(R u128 Z1645 128),(R Z6831 u28 28),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2329,(R u128 Z3197 128)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨Z1155,(R (R Z4866 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1864,Z7324,Z1864,Z1864⟩,(R u113 Z2550 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3774,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,Z5540,Z1348,Z1348⟩,⟨(R u56 Z2042 56),(R Z7653 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2779⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6484,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2224,(R Z7800 u44 44),Z2224,Z2224⟩,Z2992⟩,⟨⟨(R u84 Z1016 84),(R (R Z4773 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1733,Z6861,Z1733,Z1733⟩,(R u109 (R u78 Z2365 78) 109),Z3263⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R (R Z4888 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1924,(R Z7380 u44 44),Z1924,Z1924⟩,(R u49 Z2588 49)⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R Z1383 u28 28),(R Z5717 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2121 109),(R (R Z7690 u28 28) u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2828⟩,⟨⟨(R u80 Z757 80),(R (R Z4046 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),Z6584,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2273,Z7846,Z2273,Z2273⟩,Z3037⟩,⟨⟨(R u84 Z1034 84),(R (R Z4806 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1765,(R Z6982 u28 28),Z1765,Z1765⟩,(R u109 Z2424 109),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1096,Z1096⟩,⟨Z1824,(R Z7123 u28 28),Z1824,Z1824⟩,(R u49 Z2494 49)⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1232 84),Z5283,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1968,(R Z7547 u44 44),Z1968,Z1968⟩,(R u84 Z2670 84)⟩,⟨⟨(R u12 Z517 12),Z3881,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1411,Z5984,Z1411,Z1411⟩,⟨Z2176,(R Z7734 u44 44),Z2176,Z2176⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z906 u20 20),Z4378,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1593 93),Z6726,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 Z2312 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1137,(R (R Z4850 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1851,(R Z7240 u28 28),Z1851,Z1851⟩,(R u113 Z2521 113)⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨Z1998,(R Z7615 u44 44),Z1998,Z1998⟩,(R u56 Z2746 56)⟩,⟨⟨(R Z560 u76 76),(R (R Z4000 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),Z6372,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2210 u44 44),Z7770,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2956⟩,⟨⟨(R Z959 u20 20),(R Z4647 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6840,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u45 Z2334 45),Z3211⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z4870 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1868,(R Z7336 u44 44),Z1868,Z1868⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z352 u103 103),Z3811,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,Z5558,Z1354,Z1354⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7663,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4023 u8 8) u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1504 29),(R Z6512 u28 28),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2231,Z7808,Z2231,Z2231⟩,(R Z2996 u124 124)⟩,⟨⟨(R u84 Z1020 84),(R (R Z4777 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1737,(R Z6866 u44 44),Z1737,Z1737⟩,(R u45 Z2386 45),(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨Z1193,(R (R Z4896 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1945,Z7493,Z1945,Z1945⟩,(R u113 Z2602 113)⟩,⟨⟨(R u12 Z473 12),Z3859,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1390,Z5724,Z1390,Z1390⟩,⟨Z2136,(R (R Z7705 u28 28) u44 44),Z2136,Z2136⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4202,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1555 29),Z6616,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2292 u76 76) u124 124),Z3043⟩,⟨⟨(R u84 Z1038 84),(R (R Z4812 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1788,Z7011,Z1788,Z1788⟩,(R (R Z2457 u16 16) u44 44),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3437,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,(R (R Z4836 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1831,(R Z7138 u44 44),Z1831,Z1831⟩,(R u113 Z2508 113)⟩,⟨⟨Z266,Z3708,Z266,Z266⟩,⟨(R u29 Z1255 29),Z5420,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z7570,Z1973,Z1973⟩,Z2705⟩,⟨⟨(R u12 Z522 12),Z3885,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1444 84),Z6020,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2180,Z7743,Z2180,Z2180⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z921 84),Z4444,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6795 u28 28),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u109 Z2316 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R (R Z4854 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1855,(R Z7265 u44 44),Z1855,Z1855⟩,(R u49 Z2526 49)⟩,⟨⟨Z319,Z3760,Z319,Z319⟩,⟨Z1336,Z5512,Z1336,Z1336⟩,⟨Z2003,(R (R Z7636 u28 28) u44 44),Z2003,Z2003⟩,(R u56 Z2750 56)⟩,⟨⟨Z564,(R (R Z4005 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1486 93),Z6428,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2214 u44 44),(R Z7776 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z2965⟩,⟨⟨(R u84 Z968 84),Z4672,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6848,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u109 Z2357 109),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1173,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1173,Z1173⟩,⟨(R u45 Z1873 45),Z7354,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2558 113)⟩,⟨⟨Z429,Z3828,Z429,Z429⟩,⟨Z1358,Z5571,Z1358,Z1358⟩,⟨Z2083,(R Z7669 u44 44),Z2083,Z2083⟩,Z2787⟩,⟨⟨Z724,(R (R Z4028 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1527 93),Z6548,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2236,(R Z7820 u44 44),Z2236,Z2236⟩,(R u60 Z3002 60)⟩,⟨⟨(R u84 Z1026 84),(R (R Z4783 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1752,(R Z6925 u44 44),Z1752,Z1752⟩,(R u45 Z2396 45),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3633,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1197,Z5215,Z1197,Z1197⟩,⟨Z1950,Z7509,Z1950,Z1950⟩,(R u113 Z2612 113)⟩,⟨⟨(R u78 Z491 78),Z3863,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1395,(R Z5767 u103 103),Z1395,Z1395⟩,⟨(R Z2159 u44 44),(R Z7709 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u56 Z2841 56)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4252,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z6636 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 Z2298 45),(R Z3047 u124 124)⟩,⟨⟨Z1042,(R (R Z4816 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1800,Z7022,Z1800,Z1800⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),Z7087,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u128 (R u80 Z2477 80) 128)⟩,⟨⟨(R u1 Z206 1),Z3645,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1203,Z5248,Z1203,Z1203⟩,⟨Z1957,(R Z7539 u44 44),Z1957,Z1957⟩,(R u113 Z2617 113)⟩,⟨⟨(R u78 Z504 78),Z3874,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1403,Z5800,Z1403,Z1403⟩,⟨Z2166,(R (R Z7715 u28 28) u44 44),Z2166,Z2166⟩,(R u56 Z2850 56)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4332,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z6676,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2303 45),(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1120,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1120,Z1120⟩,⟨(R Z1844 u44 44),(R Z7154 u44 44),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u78 Z282 78),Z3718,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1287 93),Z5430,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,Z7597,Z1984,Z1984⟩,(R u113 Z2720 113)⟩,⟨⟨Z551,(R (R Z3990 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1470 29),Z6088,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2186,(R Z7750 u44 44),Z2186,Z2186⟩,(R u113 Z2928 113)⟩,⟨⟨Z926,Z4494,Z926,Z926⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6821,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u109 Z2323 109),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z4861 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1861,Z7285,Z1861,Z1861⟩,(R u49 Z2531 49)⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨Z1345,Z5531,Z1345,Z1345⟩,⟨(R u56 Z2036 56),Z7644,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2770⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z4014 u8 8) u72 72),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1493 93),(R Z6468 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2221,(R Z7797 u44 44),Z2221,Z2221⟩,Z2989⟩,⟨⟨Z979,(R (R Z4770 u8 8) u72 72),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6858,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u109 (R u78 Z2362 78) 109),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1183,(R (R Z4883 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u109 Z1906 109),Z7372,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z447 65),Z3843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,(R Z5664 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z7678,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u56 Z2797 56)⟩,⟨⟨Z750,(R (R Z4042 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6572,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2241,Z7833,Z2241,Z2241⟩,(R u60 Z3009 60)⟩,⟨⟨(R u84 Z1031 84),(R (R Z4803 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1761,Z6974,Z1761,Z1761⟩,(R u109 Z2412 109),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1819,Z7110,Z1819,Z1819⟩,(R u128 (R u80 Z2481 80) 128)⟩,⟨⟨(R u65 Z227 65),Z3671,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5259,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1963,Z7543,Z1963,Z1963⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R u12 Z513 12),Z3878,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1408,(R Z5827 u103 103),Z1408,Z1408⟩,⟨Z2173,(R Z7723 u28 28),Z2173,Z2173⟩,(R u56 Z2859 56)⟩,⟨⟨Z883,Z4346,Z883,Z883⟩,⟨(R u93 Z1590 93),Z6684,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2307 45),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R Z4847 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1848,Z7219,Z1848,Z1848⟩,(R u113 Z2517 113)⟩,⟨⟨Z292,Z3724,Z292,Z292⟩,⟨Z1304,Z5455,Z1304,Z1304⟩,⟨Z1994,(R Z7612 u44 44),Z1994,Z1994⟩,(R u56 Z2737 56)⟩,⟨⟨Z557,(R (R Z3995 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1474 29),Z6148,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2203,Z7759,Z2203,Z2203⟩,Z2942⟩,⟨⟨Z953,Z4556,Z953,Z953⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z6832 u28 28) u44 44),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u45 Z2330 45),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,(R (R Z4867 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1865,(R Z7325 u44 44),Z1865,Z1865⟩,(R u113 Z2551 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3801,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R Z5551 u103 103),Z1349,Z1349⟩,⟨(R u56 Z2044 56),(R Z7660 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2780⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1500,Z6488,Z1500,Z1500⟩,⟨Z2225,(R Z7801 u44 44),Z2225,Z2225⟩,(R Z2993 u124 124)⟩,⟨⟨(R u84 Z1017 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1734,(R Z6863 u44 44),Z1734,Z1734⟩,(R u45 Z2383 45),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,(R (R Z4889 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1930,(R Z7381 u44 44),Z1930,Z1930⟩,(R u49 Z2589 49)⟩,⟨⟨(R u12 Z462 12),Z3855,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1384 u28 28),Z5718,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2122 109),(R Z7691 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2831⟩,⟨⟨(R u80 Z759 80),(R (R Z4047 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6601 u44 44),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2279,Z3038⟩,⟨⟨(R u84 Z1035 84),(R (R Z4807 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1770,Z6996,Z1770,Z1770⟩,(R Z2433 u103 103),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R (R Z4831 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1825,(R Z7124 u28 28),Z1825,Z1825⟩,(R u49 Z2505 49)⟩,⟨⟨(R Z244 u77 77),Z3684,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u84 Z1238 84),(R Z5291 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1969,(R Z7548 u44 44),Z1969,Z1969⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u12 Z518 12),Z3882,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1412,Z6008,Z1412,Z1412⟩,⟨Z2177,Z7735,Z2177,Z2177⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z907 u20 20),Z4422,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),Z6743,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 Z2313 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1139,Z1139⟩,⟨Z1852,(R (R Z7241 u28 28) u44 44),Z1852,Z1852⟩,Z2522⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨(R Z1329 u28 28),(R Z5486 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z1999,Z7618,Z1999,Z1999⟩,(R u56 Z2747 56)⟩,⟨⟨(R Z561 u76 76),(R (R Z4002 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1483 29),Z6404,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2211 u44 44),Z7771,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z960 u20 20),Z4654,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z6841 u44 44),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u45 Z2335 45),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,(R (R Z4871 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1869,(R Z7345 u28 28),Z1869,Z1869⟩,(R u113 Z2555 113)⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5564 u103 103),Z1355,Z1355⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7664,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4024 u8 8) u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1505 29),Z6536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2232,Z7810,Z2232,Z2232⟩,Z2997⟩,⟨⟨(R u84 Z1023 84),(R (R Z4778 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1749,Z6869,Z1749,Z1749⟩,(R u45 Z2393 45),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3619,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1194,(R (R Z4897 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1946,(R Z7494 u44 44),Z1946,Z1946⟩,(R u113 Z2603 113)⟩,⟨⟨(R u12 Z474 12),Z3860,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1392,(R Z5730 u103 103),Z1392,Z1392⟩,⟨Z2145,(R Z7706 u28 28),Z2145,Z2145⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4206,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1556 29),Z6620,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2293 u76 76) u124 124),Z3044⟩,⟨⟨(R u84 Z1039 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1789,Z7012,Z1789,Z1789⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z4837 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1834,(R Z7145 u44 44),Z1834,Z1834⟩,(R u113 Z2509 113)⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3710,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1260 29),Z5422,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1974,(R Z7571 u44 44),Z1974,Z1974⟩,(R u113 Z2708 113)⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,⟨(R u84 Z1450 84),Z6024,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2182,Z7744,Z2182,Z2182⟩,(R u49 Z2907 49)⟩,⟨⟨(R u84 Z922 84),Z4462,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6798,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u109 Z2318 109),Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R (R Z4857 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1856,Z7267,Z1856,Z1856⟩,(R u49 Z2527 49)⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨Z1337,Z5523,Z1337,Z1337⟩,⟨Z2030,(R Z7637 u28 28),Z2030,Z2030⟩,Z2754⟩,⟨⟨(R u12 Z567 12),(R (R Z4006 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),(R Z6452 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2217,(R Z7777 u44 44),Z2217,Z2217⟩,Z2971⟩,⟨⟨(R u84 Z969 84),Z4686,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6849 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u109 Z2358 109),Z3237⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1175,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1175,Z1175⟩,⟨(R u45 Z1879 45),(R Z7355 u44 44),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2574⟩,⟨⟨(R u65 Z434 65),Z3829,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z5586,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R Z7670 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u56 Z2791 56)⟩,⟨⟨(R Z745 u16 16),(R (R Z4029 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z6552,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2237,(R Z7821 u44 44),Z2237,Z2237⟩,(R u60 Z3003 60)⟩,⟨⟨(R u84 Z1027 84),(R (R Z4799 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1755,(R Z6948 u28 28),Z1755,Z1755⟩,(R u45 Z2397 45),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3639,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1198,Z5221,Z1198,Z1198⟩,⟨Z1951,(R Z7514 u28 28),Z1951,Z1951⟩,(R u113 Z2613 113)⟩,⟨⟨(R u78 Z492 78),Z3864,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1396,(R Z5789 u103 103),Z1396,Z1396⟩,⟨(R Z2160 u44 44),(R Z7710 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u56 Z2843 56)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z6640 u44 44),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u45 Z2299 45),(R Z3048 u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1801,Z7029,Z1801,Z1801⟩,(R u128 Z2467 128),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z7099,Z1815,Z1815⟩,(R u128 Z2478 128)⟩,⟨⟨Z218,Z3649,Z218,Z218⟩,⟨(R u56 Z1205 56),Z5249,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1960,Z7540,Z1960,Z1960⟩,Z2626⟩,⟨⟨Z505,Z3875,Z505,Z505⟩,⟨Z1404,Z5805,Z1404,Z1404⟩,⟨Z2170,(R (R Z7716 u28 28) u44 44),Z2170,Z2170⟩,(R u56 Z2852 56)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4336,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z6680,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2304 45),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,(R (R Z4842 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1845,Z7165,Z1845,Z1845⟩,(R u113 Z2514 113)⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨(R u93 Z1292 93),Z5433,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,(R Z7598 u44 44),Z1987,Z1987⟩,(R u113 Z2726 113)⟩,⟨⟨Z554,(R (R Z3991 u8 8) u72 72),Z554,Z554⟩,⟨(R u29 Z1471 29),Z6092,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2187,(R Z7751 u44 44),Z2187,Z2187⟩,(R u113 Z2933 113)⟩,⟨⟨Z927,Z4506,Z927,Z927⟩,⟨(R u80 Z1640 80),(R Z6822 u44 44),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u109 Z2325 109),Z3183⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1149,(R (R Z4862 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1862,Z7312,Z1862,Z1862⟩,(R u49 Z2532 49)⟩,⟨⟨Z343,Z3767,Z343,Z343⟩,⟨Z1346,Z5533,Z1346,Z1346⟩,⟨(R u56 Z2038 56),(R Z7645 u44 44),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2777⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4015 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z6472,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2222,(R Z7798 u44 44),Z2222,Z2222⟩,Z2990⟩,⟨⟨Z980,(R (R Z4771 u8 8) u72 72),Z980,Z980⟩,⟨Z1712,Z6859,Z1712,Z1712⟩,(R u109 Z2363 109),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,(R (R Z4884 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u109 Z1917 109),Z7374,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z452 65),Z3847,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1381 u28 28),Z5691,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2115 109),Z7680,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2803⟩,⟨⟨(R u80 Z755 80),(R (R Z4043 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),(R Z6576 u44 44),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2269,Z7835,Z2269,Z2269⟩,Z3018⟩,⟨⟨(R u84 Z1032 84),(R (R Z4804 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1762,(R Z6975 u44 44),Z1762,Z1762⟩,(R u109 Z2420 109),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R (R Z4828 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1821,(R Z7118 u28 28),Z1821,Z1821⟩,(R u49 Z2490 49)⟩,⟨⟨(R u65 Z232 65),Z3672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1228 84),(R Z5269 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1966,Z7544,Z1966,Z1966⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u12 Z515 12),Z3879,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1409,(R Z5837 u103 103),Z1409,Z1409⟩,⟨Z2174,(R Z7725 u28 28),Z2174,Z2174⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z900,Z4364,Z900,Z900⟩,⟨(R u93 Z1591 93),Z6692,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u45 Z2309 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R (R Z4848 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1849,Z7230,Z1849,Z1849⟩,(R u113 Z2518 113)⟩,⟨⟨(R u78 Z293 78),Z3733,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1307,(R Z5456 u103 103),Z1307,Z1307⟩,⟨Z1995,(R Z7613 u44 44),Z1995,Z1995⟩,(R u56 Z2738 56)⟩,⟨⟨Z558,(R (R Z3996 u8 8) u72 72),Z558,Z558⟩,⟨(R u29 Z1475 29),Z6212,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2204,Z7761,Z2204,Z2204⟩,Z2946⟩,⟨⟨Z954,(R Z4592 u103 103),Z954,Z954⟩,⟨(R u80 Z1649 80),(R Z6833 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u45 Z2331 45),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1160,Z1160⟩,⟨Z1866,(R Z7332 u28 28),Z1866,Z1866⟩,(R u113 Z2552 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3803,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,Z5552,Z1350,Z1350⟩,⟨(R u56 Z2047 56),Z7661,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1501 29),(R Z6504 u28 28),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2229,Z7803,Z2229,Z2229⟩,(R Z2994 u124 124)⟩,⟨⟨(R u84 Z1018 84),(R (R Z4775 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1735,(R Z6864 u44 44),Z1735,Z1735⟩,(R u45 Z2384 45),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R (R Z4892 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1937,Z7383,Z1937,Z1937⟩,(R u49 Z2590 49)⟩,⟨⟨(R u12 Z463 12),Z3857,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1385 u28 28),Z5719,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2128 109),(R Z7697 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z768,(R (R Z4048 u8 8) u72 72),Z768,Z768⟩,⟨Z1553,(R Z6603 u44 44),Z1553,Z1553⟩,(R Z2290 u76 76),Z3041⟩,⟨⟨(R u84 Z1036 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1782,(R Z7009 u44 44),Z1782,Z1782⟩,Z2435,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R (R Z4832 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1828,(R Z7125 u28 28),Z1828,Z1828⟩,(R u113 Z2506 113)⟩,⟨⟨Z247,Z3688,Z247,Z247⟩,⟨(R (R Z1251 u72 72) u120 120),Z5297,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1971,Z7552,Z1971,Z1971⟩,Z2681⟩,⟨⟨(R u12 Z519 12),Z3883,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1440,Z6012,Z1440,Z1440⟩,⟨Z2178,(R Z7741 u44 44),Z2178,Z2178⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z908,Z4434,Z908,Z908⟩,⟨(R u93 Z1595 93),Z6756,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u109 Z2314 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R (R Z4852 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1853,Z7249,Z1853,Z1853⟩,(R u49 Z2524 49)⟩,⟨⟨Z316,Z3758,Z316,Z316⟩,⟨(R Z1330 u28 28),(R Z5487 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2001,Z7625,Z2001,Z2001⟩,(R u56 Z2748 56)⟩,⟨⟨(R Z562 u76 76),(R (R Z4003 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),Z6420,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2212 u44 44),Z7772,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u60 Z2959 60)⟩,⟨⟨Z962,Z4666,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u45 Z2337 45),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,(R (R Z4874 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1870,(R (R Z7346 u28 28) u44 44),Z1870,Z1870⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z414 1),Z3826,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R Z5565 u103 103),Z1356,Z1356⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7667 u44 44),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z2785⟩,⟨⟨(R u78 Z715 78),(R (R Z4026 u8 8) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1507 29),Z6540,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2233,(R Z7818 u44 44),Z2233,Z2233⟩,(R Z2998 u124 124)⟩,⟨⟨(R u84 Z1024 84),(R (R Z4779 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1750,Z6874,Z1750,Z1750⟩,(R u45 Z2394 45),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3620,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1195,(R (R Z4903 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1947,Z7504,Z1947,Z1947⟩,(R u113 Z2604 113)⟩,⟨⟨(R u12 Z475 12),Z3861,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1393,(R Z5731 u103 103),Z1393,Z1393⟩,⟨Z2156,(R Z7707 u28 28),Z2156,Z2156⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u80 Z813 80),Z4208,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1557 29),Z6624,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2294 u76 76) u124 124),Z3045⟩,⟨⟨(R u84 Z1040 84),(R (R Z4814 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1791,(R Z7016 u44 44),Z1791,Z1791⟩,(R (R Z2459 u16 16) u64 64),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1117,(R (R Z4838 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1837,Z7148,Z1837,Z1837⟩,(R u113 Z2510 113)⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3713,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1267 29),(R Z5423 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,(R Z7580 u28 28),Z1975,Z1975⟩,(R u113 Z2713 113)⟩,⟨⟨Z531,(R (R Z3982 u8 8) u72 72),Z531,Z531⟩,⟨(R (R Z1462 u76 76) u124 124),Z6036,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2183,Z7746,Z2183,Z2183⟩,Z2916⟩,⟨⟨(R u84 Z923 84),(R Z4484 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6810,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u109 Z2319 109),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R (R Z4858 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1858,Z7270,Z1858,Z1858⟩,(R u49 Z2528 49)⟩,⟨⟨(R Z321 u8 8),Z3762,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1341,(R Z5524 u103 103),Z1341,Z1341⟩,⟨Z2032,(R Z7638 u28 28),Z2032,Z2032⟩,Z2759⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4007 u8 8) u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z6456,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2218,(R Z7778 u44 44),Z2218,Z2218⟩,Z2978⟩,⟨⟨(R u84 Z970 84),Z4702,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6850,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u109 (R u78 Z2359 78) 109),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1177,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1177,Z1177⟩,⟨(R u45 Z1885 45),Z7357,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2575⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5619,Z1360,Z1360⟩,⟨(R u45 Z2089 45),(R Z7671 u44 44),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u56 Z2794 56)⟩,⟨⟨(R Z746 u16 16),(R (R Z4030 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6556,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2238,(R Z7823 u44 44),Z2238,Z2238⟩,(R u60 Z3005 60)⟩,⟨⟨(R u84 Z1028 84),(R (R Z4800 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1756,Z6951,Z1756,Z1756⟩,(R u45 Z2398 45),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3641,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,Z5228,Z1199,Z1199⟩,⟨Z1953,Z7523,Z1953,Z1953⟩,(R u113 Z2614 113)⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨Z1400,(R Z5790 u103 103),Z1400,Z1400⟩,⟨(R Z2162 u44 44),(R (R Z7712 u28 28) u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u56 Z2844 56)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z6656,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2300 45),(R Z3049 u124 124)⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1811,Z7060,Z1811,Z1811⟩,(R u80 Z2468 80),Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30499 ok30499)
