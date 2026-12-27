import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s35437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 1080976068271767619) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926090784102505085681668) (lf 810743595673223214) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 9076842994153359736840) (lf 6510338137) (lf 6510338137))) (node (node (lf 9814001136677396004875) (lf 3211591) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 91277957880799342247591950) (lf 7527136358968959959068) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044953874296258756) (lf 8855446060660679245876) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 7305649325995941199894) (lf 16040911047) (lf 16040911047))) (node (node (lf 810733704834072708) (lf 774708756574732316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8929043885775664726162) (lf 7896026205547059920926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 8265105225299742343240) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856897071) (lf 8781695104366632828964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15033680028) (lf 954858784151855150) (lf 15033680028) (lf 15033680028)) (node (lf 499739) (lf 963862685006020648) (lf 499739) (lf 499739)) (node (lf 123709622509781) (lf 1062946279485440048) (lf 123709622509781) (lf 123709622509781)) (node (lf 1103514964915290292) (lf 9002983994349209714758) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 7822338317239982850094) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8781388847497343172622) (lf 1990885) (lf 1990885))) (node (node (lf 112161729888388) (lf 3391835) (lf 112161729888388) (lf 112161729888388)) (node (lf 8781442908838841073806) (lf 9298077833243826683932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 954863182198456374) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388457) (lf 1071957876451164182) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782210711) (lf 1080949679992627228) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025301) (lf 7896125284738862252062) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 9298122895628379537484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1080995317913796782) (lf 9003056034351061729318) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99517413531813) (lf 1080962877555081268) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575901) (lf 7895990184446622285868) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 828743704423596040) (lf 680011) (lf 680011)) (lf 7986913369))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1135039055815114819) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1044936278150021134) (lf 7047258181) (lf 7047258181))) (node (node (lf 95668115988614) (lf 3260777) (lf 95668115988614) (lf 95668115988614)) (node (lf 7583703085) (lf 7084306415907579953182) (lf 7583703085) (lf 7583703085)) (node (lf 7584096335) (lf 9298059838636526469184) (lf 7584096335) (lf 7584096335)) (node (lf 1071986469458493610) (lf 7305703376888051138596) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 253979) (lf 963859941058854942) (lf 253979) (lf 253979)) (node (lf 101717107957911) (lf 9298239963929923944478) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 8855446078252865290324) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 9002983982254581809200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30239724199943) (lf 105564055650368) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 8389402717) (lf 7969741112153366380552) (lf 8389402717) (lf 8389402717)) (lf 139104597410012))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 11611234469) (lf 774704903049543708) (lf 11611234469) (lf 11611234469)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 9076536755975767752724) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946329107) (lf 3449251) (lf 1946329107) (lf 1946329107)) (node (lf 1080961229026328744) (lf 7379481342685233922078) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916691) (lf 8855446067257749012544) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823949) (lf 7969876235535350530084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551816850382935736334) (lf 1134999476013858856) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076653869361651925142) (lf 8855247895680004816936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 738668412469018638) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 1062968271664152664) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 127005875298439) (lf 954873085252239432) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575609) (lf 9298077842039919706156) (lf 12953575609) (lf 12953575609)) (node (lf 14832738461) (lf 1098979473275912200) (lf 14832738461) (lf 14832738461)) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 117653516173379) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 819750794927980590) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 6493929531958414721038) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 8855301932278463594524) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044953874296258696) (lf 864791189248278582) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 8781388851895389683734) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087519248516) (lf 819740898585133084) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363464594523139899412) (lf 7527136360068471586846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134704470319253) (lf 9298239987019668127816) (lf 134704470319253) (lf 134704470319253)) (node (lf 13503521126143666995278) (lf 828759099599880230) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 516123) (lf 8265096200508301541416) (lf 516123) (lf 516123)) (node (lf 123159866687700) (lf 891820488761327684) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986798679) (lf 8781713147352444665944) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 4630683653) (lf 4630683653)) (node (lf 6789194545579406164104) (lf 1008923977362178134) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768226848834) (lf 9298077843139431333934) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 828753600431046670) (lf 1990887) (lf 1990887))) (node (node (lf 3154239499) (lf 3408225) (lf 3154239499) (lf 3154239499)) (node (lf 1450033) (lf 1080949679992717340) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464516) (lf 1135007169977630774) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110461608) (lf 9076770944255903072278) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 963870386419851410) (lf 783715955963707422) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1098979476296319124) (lf 954849988058923038) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761367) (lf 963886874261880910) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 1044936280431722544) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 125906229469349) (lf 100066497511478) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107765) (lf 6715425585324827770924) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 8559964864919107715080) (lf 1810635) (lf 1810635)) (lf 206716105818216))) (node (node (node (lf 1543626759) (lf 3457327) (lf 1543626759) (lf 1543626759)) (node (lf 15771984011) (lf 7084261378811794538524) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 6051207677487115059220) (lf 7315693605) (lf 7315693605))) (node (node (lf 401417) (lf 3162479) (lf 401417) (lf 401417)) (node (lf 7583834161) (lf 7895963155152276619294) (lf 7583834161) (lf 7583834161)) (node (lf 630857) (lf 8855355995265201438784) (lf 630857) (lf 630857)) (node (lf 68727060930637) (lf 8781442902787499622436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1302683) (lf 1008913529518686238) (lf 1302683) (lf 1302683)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 9298167937122211463254) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177905) (lf 8781713125362212110384) (lf 16175177905) (lf 16175177905))) (node (node (lf 88859811084653856798556166) (lf 963875879145463872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 8855301941074556616748) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7231916385199915925512) (lf 6241820701) (lf 6241820701)) (lf 1958079))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 8264925057125391384604) (lf 15906250925) (lf 15906250925)) (node (lf 7047028745) (lf 8265060178308352278580) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 9002803822876323872788) (lf 7986815079) (lf 7986815079))) (node (node (lf 5704491029) (lf 3187075) (lf 5704491029) (lf 5704491029)) (node (lf 1466419) (lf 8855220868584682405918) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 7822338331533634011208) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057627309) (lf 9076680879959936892964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86441664369572064459407374) (lf 954857684640227372) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719541) (lf 864783492666884136) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 792714901499109396) (lf 6510288983) (lf 6510288983)) (node (lf 7852433461) (lf 1099005864776204392) (lf 7852433461) (lf 7852433461))) (node (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581241) (lf 1080958476085739564) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 8560172030501967134728) (lf 6510338127) (lf 6510338127)) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 123158389325902) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111478853765) (lf 7822284274044454305838) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 6125057700878335901710) (lf 876645) (lf 876645))) (node (node (lf 13758603403) (lf 3424597) (lf 13758603403) (lf 13758603403)) (node (lf 131403519221927) (lf 8265042150715703230492) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 8265042165009354391606) (lf 13758980235) (lf 13758980235)) (node (lf 7584161865) (lf 7305703369191469744150) (lf 7584161865) (lf 7584161865))) (node (node (lf 5838725143) (lf 85767142006812) (lf 5838725143) (lf 5838725143)) (node (lf 101716973740197) (lf 7527172388865490616350) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 1080976068271784012) (lf 134704738771141) (lf 134704738771141)) (node (lf 13503521126143398363182) (lf 972878685722574886) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1400995) (lf 864790088998453300) (lf 1400995) (lf 1400995)) (node (lf 1564851) (lf 8855401018067335692328) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 972886381565771846) (lf 778333) (lf 778333)) (lf 16577880247))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 1080987063388209187) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023060679) (lf 1080959575597367342) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 7969786151448175050766) (lf 1925315) (lf 1925315))) (node (node (lf 5301985295) (lf 3539297) (lf 5301985295) (lf 5301985295)) (node (lf 35737416622121) (lf 9298113862040845713436) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302181903) (lf 8855401025763917086774) (lf 5302181903) (lf 5302181903)) (node (lf 1925227) (lf 7305658340891777351716) (lf 1925227) (lf 1925227))) (node (node (lf 5972877333) (lf 918823944785068062) (lf 5972877333) (lf 5972877333)) (node (lf 30239992635415) (lf 1134993975838097438) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1008923970718318670) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194665) (lf 1107986675215024176) (lf 7584194665) (lf 7584194665))) (node (node (lf 125906229436549) (lf 1008906383028650038) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 7231862342004387381256) (lf 1826971) (lf 1826971)) (lf 1024123))) (node (node (node (lf 4764917767) (lf 3424565) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 8855148809891132719132) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528713) (lf 864790089736650804) (lf 4899528713) (lf 4899528713)) (node (lf 16443580645) (lf 6493992585651732906004) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 6715389548831227346974) (lf 106114751783081) (lf 106114751783081)) (node (lf 925769) (lf 1008911876090347584) (lf 925769) (lf 925769)) (node (lf 68726792233005) (lf 891813892295540772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1279055281468424212) (lf 1134996726899245086) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 135801968418983) (lf 783718699374067752) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 747682759421771784) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 1044942878038360132) (lf 16443662547) (lf 16443662547))) (node (node (lf 96218610196615) (lf 1008913531800387648) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564831) (lf 8265042159511796252716) (lf 1564831) (lf 1564831)) (node (lf 15101305045) (lf 8781442887394336833544) (lf 15101305045) (lf 15101305045)) (lf 2072769))) (node (node (node (lf 598025) (lf 3522881) (lf 598025) (lf 598025)) (node (lf 26941189316623) (lf 8264952078723155656732) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 963869282075787316) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1098979474081218580) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691405331) (lf 7896017198347805163550) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 954873077803106376) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127393965) (lf 8781541981979301953572) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12819095695) (lf 1008913530458210348) (lf 12819095695) (lf 12819095695)) (node (lf 864792845495992488) (lf 9298023796645367906344) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 729175) (lf 882795697320525860) (lf 729175) (lf 729175)) (node (lf 134706483601589) (lf 1108019661100728436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 22542605918217) (lf 954875284275494988) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 8855392013067104190508) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 8707754990291166740488) (lf 6375989279) (lf 6375989279)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 1335435) (lf 1335435)) (node (lf 97318121808009) (lf 138546787237955) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 8265042160611307880494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 7305649321597894688782) (lf 942147) (lf 942147))) (node (node (lf 13758734469) (lf 3408215) (lf 13758734469) (lf 13758734469)) (node (lf 131403384971407) (lf 7822338307344378200092) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315628109) (lf 7896125297933001785398) (lf 7315628109) (lf 7315628109)) (node (lf 132506789404873) (lf 8781442895090918227990) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118208171532435) (lf 1008895937198424092) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322573477) (lf 8265042151815214858270) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 8855392030659290234956) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192058031) (lf 1098979475289178150) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29140078338053) (lf 954862082686738484) (lf 29140078338053) (lf 29140078338053)) (node (lf 1400987) (lf 6641611587432091074604) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 6493893499862860808200) (lf 761883) (lf 761883)) (lf 16577650871))) (node (node (node (lf 1613957) (lf 3162407) (lf 1613957) (lf 1613957)) (node (lf 3020251147) (lf 1135030262339436640) (lf 3020251147) (lf 3020251147)) (node (lf 1035945575462789314) (lf 9298113871936450363438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 9002803819577788989454) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206178758790) (lf 3342691) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605737) (lf 9298167905236374257692) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510207053) (lf 7527172407557188288576) (lf 6510207053) (lf 6510207053)) (node (lf 15906726059) (lf 9002758795676143108132) (lf 15906726059) (lf 15906726059))) (node (node (lf 153937533648916) (lf 86866653634590) (lf 153937533648916) (lf 153937533648916)) (node (lf 11437512784544503578662) (lf 8265105202209998159902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511405016791359471638) (lf 1135030259721961550) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510992432) (lf 7969885249331675054128) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 8412526037914533249156) (lf 1135007172595253302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 8855256905078282829868) (lf 4228309039) (lf 4228309039)) (node (lf 999920077649821850) (lf 9002749773083725561864) (lf 999920077649821850) (lf 999920077649821850)) (lf 14020088513050675216444))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865974057410602) (lf 756690504540028956) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5973286981) (lf 9298023803242437673012) (lf 5973286981) (lf 5973286981)) (node (lf 15906676933) (lf 7969732111551181389844) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 3277175) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 7895981169550786134046) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 8855392024062220468288) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873069) (lf 1071957877390688292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1286293) (lf 92369916117032) (lf 1286293) (lf 1286293)) (node (lf 135802505322647) (lf 9297942731852075089960) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 1044920334828765192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 1071965575314260038) (lf 16309182643) (lf 16309182643))) (node (node (lf 127004935774343) (lf 1135012667535679552) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926223028284) (lf 7822338316140471222316) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 972878683709308936) (lf 14832804045) (lf 14832804045)) (lf 16980517089))) (node (node (node (lf 109960357789828) (lf 3227973) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810471) (lf 819740899323330588) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 8265096207105371308084) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 6125057705276382412822) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 7084369466302363254814) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1135017065582280776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007368015970476) (lf 8707836070477622345764) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15100797085) (lf 918829992434565166) (lf 15100797085) (lf 15100797085)) (node (lf 105565532881064) (lf 8265060171711282511912) (lf 105565532881064) (lf 105565532881064)) (node (lf 729173) (lf 101166211096614) (lf 729173) (lf 729173)) (node (lf 134705544077493) (lf 8560262135479863541828) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 57727112241161) (lf 1008918477656555596) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 8855446056262632734764) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 8781623031379431981064) (lf 1827031) (lf 1827031)) (lf 3358987))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 1135019269370642508) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 8264952088618760306734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 6051198666989325418510) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1171595) (lf 3227975) (lf 1171595) (lf 1171595)) (node (lf 91277957943850287122169870) (lf 864776895597117468) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972888033719779464) (lf 9298167918430513791028) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 7969732112650693017622) (lf 16040911015) (lf 16040911015))) (node (node (lf 954848892909928580) (lf 810737553593761820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 8264961087021922041886) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 8855401035659521736776) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856700463) (lf 9003056033251550101540) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 123158188507292) (lf 1008901980485435427) (lf 123158188507292) (lf 123158188507292)) (node (lf 1007677) (lf 1008898681950814248) (lf 1007677) (lf 1007677)) (node (lf 119311441764553) (lf 127555698122856) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041811574325428) (lf 8707908156658962727000) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 2483101701) (lf 2483101701)) (node (lf 128105521225897) (lf 1080980466318344259) (lf 128105521225897) (lf 128105521225897)) (node (lf 47834058006599) (lf 7896125293534955274286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 9002749776382260445198) (lf 1876163) (lf 1876163))) (node (node (lf 112161730035850) (lf 3440987) (lf 112161730035850) (lf 112161730035850)) (node (lf 8781505959783715651726) (lf 954848888547295260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832738501) (lf 963870381587415094) (lf 14832738501) (lf 14832738501)) (node (lf 128108474212521) (lf 1098979474215436310) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118209782145159) (lf 1134996726765027356) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702322458773) (lf 8265060166213724373022) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 8855446073854818779212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974385) (lf 882806693846089776) (lf 1974385) (lf 1974385))) (node (node (lf 95119098552453) (lf 1135006073083625524) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 6493929528659879837704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 7986815065))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 6198817663272125448220) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1071957875914293262) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457225) (lf 3309929) (lf 3288457225) (lf 3288457225)) (node (lf 4362477609) (lf 7379454321087469649950) (lf 4362477609) (lf 4362477609)) (node (lf 794703) (lf 918839882334961728) (lf 794703) (lf 794703)) (node (lf 1941613) (lf 7969786163542802956324) (lf 1941613) (lf 1941613))) (node (node (lf 221203) (lf 963857187447791646) (lf 221203) (lf 221203)) (node (lf 135802102669491) (lf 6420241649148895789096) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 9298167936022699835476) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194289) (lf 9076770958549554233392) (lf 16175194289) (lf 16175194289))) (node (node (lf 56628540203047) (lf 105558351306816) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 8560036922513145774088) (lf 6510321693) (lf 6510321693)) (lf 2023663))) (node (node (node (lf 11208417415) (lf 3522875) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 8264916049926136627228) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 9298059832039456702516) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 6494001592850987663380) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3556941843) (lf 3473785) (lf 3556941843) (lf 3556941843)) (node (lf 1080969475564880044) (lf 783713201815928862) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309215443) (lf 9298167925027583557696) (lf 16309215443) (lf 16309215443)) (node (lf 132507057823917) (lf 8560172045895129923620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960965571011592206) (lf 819749701120606252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076626847213796245654) (lf 9297969753449839362088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 101164599435278) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566565) (lf 1071975470918910040) (lf 8389566565) (lf 8389566565))) (node (node (lf 6715398561535624495238) (lf 963880284506996808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581247) (lf 954857684640317484) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 1107986672530669576) (lf 16980353181) (lf 16980353181)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 101716705222823) (lf 117660831105102) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907840344261) (lf 8264961095818015064110) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 828744804337893390) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624270987) (lf 3178833) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221931) (lf 9298023790048298139676) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044953874296242312) (lf 8265006136212335362102) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908841) (lf 9076536757075279380502) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 864780749122306076) (lf 1237015) (lf 1237015)) (node (lf 11363716799950764785700) (lf 864777995108745246) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 121510599237829) (lf 954875276826361932) (lf 121510599237829) (lf 121510599237829)) (node (lf 13503521126143666995246) (lf 7969786164642314584102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 319523) (lf 1080959579020197934) (lf 319523) (lf 319523)) (node (lf 1007679) (lf 8855392010868080934952) (lf 1007679) (lf 1007679)) (node (lf 119311374647496) (lf 972885277557686299) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986667575) (lf 9003083083436616695896) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 1080981565829988419) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217785703672605851654) (lf 954858784151945262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 828759097989267470) (lf 1892547) (lf 1892547))) (node (node (lf 3154239495) (lf 3440993) (lf 3154239495) (lf 3154239495)) (node (lf 35737416622125) (lf 1134992876326469660) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 1049465172316979368) (lf 6494001601647080685604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 963870385950048390) (lf 819744752982736926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1098977826827436180) (lf 963857187447881758) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426915254343) (lf 1008922871206674510) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 1062950678941237296) (lf 7584211049) (lf 7584211049))) (node (node (lf 125905424130181) (lf 100060793167926) (lf 125905424130181) (lf 125905424130181)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 6125057697579801018376) (lf 1810587) (lf 1810587)) (lf 206716105818200))) (node (node (node (lf 2617368583) (lf 3506479) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 7822131141761518780444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 8855256909476329340980) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 6493929535256949604372) (lf 7852564549) (lf 7852564549))) (node (node (lf 149536802717704) (lf 3211631) (lf 149536802717704) (lf 149536802717704)) (node (lf 97318524526761) (lf 8264898036627138740254) (lf 97318524526761) (lf 97318524526761)) (node (lf 794701) (lf 9298077853035035983936) (lf 794701) (lf 794701)) (node (lf 68727060930605) (lf 9002803831672416895012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269907) (lf 1080953531370700830) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 8855211866882985787432) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 9298239994716249522262) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175145137) (lf 9003074054247129382960) (lf 16175145137) (lf 16175145137))) (node (node (lf 88859811120682653817520134) (lf 1008911876090232867) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564855) (lf 9298023798844391161900) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 7305703361494888349704) (lf 8389369933) (lf 8389369933)) (lf 135255903944894))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 15906218149) (lf 8855220867485170778140) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745161) (lf 8855355988668131672116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 891813891221798932) (lf 7047274567) (lf 7047274567))) (node (node (lf 3556941829) (lf 3219847) (lf 3556941829) (lf 3556941829)) (node (lf 3691421747) (lf 7379508364282998194206) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8265060189303468556360) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 7969885242734605287460) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546511) (lf 1008900880973791267) (lf 10671546511) (lf 10671546511)) (node (lf 101717107974313) (lf 7822284270745919422504) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288983) (lf 747687708499165220) (lf 6510288983) (lf 6510288983)) (node (lf 68727329169461) (lf 1108013064030961768) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8486322024707295297670) (lf 1080973869248479299) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581233) (lf 1135001672419491884) (lf 1581233) (lf 1581233)) (node (lf 6510338079) (lf 8781532959386884407304) (lf 6510338079) (lf 6510338079)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 131948912164931) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377247941) (lf 8265006131814288850990) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 6493992582353198022670) (lf 827459) (lf 827459))) (node (node (lf 13758734475) (lf 3490133) (lf 13758734475) (lf 13758734475)) (node (lf 131403519221903) (lf 8855337961075482624028) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 8855337975369133785142) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161833) (lf 7969786155846221561878) (lf 7584161833) (lf 7584161833))) (node (node (lf 5838921751) (lf 954852741669879836) (lf 5838921751) (lf 5838921751)) (node (lf 101716973740181) (lf 900806792127774750) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 1135019264605536332) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194347) (lf 1044936279760633894) (lf 16175194347) (lf 16175194347))) (node (node (lf 1466531) (lf 918833290969448500) (lf 1466531) (lf 1466531)) (node (lf 1564843) (lf 8855446054063609479208) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1099005862830047336) (lf 761939) (lf 761939)) (lf 135805995245751))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 1080987066810892384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118210990497927) (lf 1135002771931119662) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 8560081961807954444302) (lf 1925283) (lf 1925283))) (node (node (lf 43433863667727) (lf 3162467) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719401) (lf 8265105201110486532124) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 8855446061760190873654) (lf 7449731087) (lf 7449731087)) (node (lf 7449976939) (lf 7969741127546529169444) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972877321) (lf 918821190502998046) (lf 5972877321) (lf 5972877321)) (node (lf 65424633258023) (lf 8265096195010743402526) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 1080981565829988430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695729) (lf 7305793455477668479024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6641602578041397330052) (lf 1008906378532118582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 7305649318299359805448) (lf 1728715) (lf 1728715)) (lf 2072701))) (node (node (node (lf 4765048839) (lf 3522869) (lf 4765048839) (lf 4765048839)) (node (lf 11068316686594672508964) (lf 9297870667660967264284) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 57730333745223) (lf 7822284277342989189172) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 828752501322055700) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 7379472335485979164702) (lf 132503030849705) (lf 132503030849705)) (node (lf 925793) (lf 1080969471202017344) (lf 925793) (lf 925793)) (node (lf 110016824881924623630630988) (lf 972878685588357156) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1279072873654468628) (lf 1134993975838007326) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 135801968418967) (lf 7822203205952626606120) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 792708304429342728) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 1098986073566904388) (lf 16443662515) (lf 16443662515))) (node (node (lf 127005338443943) (lf 1080969474624847936) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 9076590792574226530312) (lf 15101305037) (lf 15101305037)) (lf 1974497))) (node (node (node (lf 110512261111943) (lf 3547567) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026184060967) (lf 8855247889082935050268) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906183) (lf 1008905279020580916) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1107986673335975956) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (node (lf 7717969971) (lf 8264952079822667284510) (lf 7717969971) (lf 7717969971)) (node (lf 51132995510293) (lf 963880277192065096) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007368016167116) (lf 9002902910864219226148) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14966579343) (lf 1080958479508570156) (lf 14966579343) (lf 14966579343)) (node (lf 105565532897460) (lf 7527172394363048755240) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 891802896575283236) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 7969885260326791331908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57727112241189) (lf 963882476215304259) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 9298113870836938735660) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 8781541966586139164680) (lf 15101321431) (lf 15101321431)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 1597579) (lf 1597579)) (node (lf 128104984289445) (lf 138551552344142) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 8855337970971087274030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 7969732108252646506510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758734493) (lf 3424599) (lf 13758734493) (lf 13758734493)) (node (lf 131403384938639) (lf 7896125283639350624284) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 8265060179407863906358) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404841) (lf 891813891356016662) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118209782145171) (lf 1008892084880957468) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322573461) (lf 8855337962174994251806) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 9298113888429124780108) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194287) (lf 8560262118987189125158) (lf 16175194287) (lf 16175194287))) (node (node (lf 88255274414894044227608610) (lf 963869282075697204) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 104465551409306) (lf 7084333445201925619756) (lf 104465551409306) (lf 104465551409306)) (node (lf 778323) (lf 828740405888663560) (lf 778323) (lf 778323)) (lf 135805189939383))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 3154468875) (lf 1135030259721961539) (lf 3154468875) (lf 3154468875)) (node (lf 963880284776317062) (lf 8265105211006091182126) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 882806691564388366) (lf 1876069) (lf 1876069))) (node (node (lf 86871016292486) (lf 3178857) (lf 86871016292486) (lf 86871016292486)) (node (lf 3288703017) (lf 9298239962830412316700) (lf 3288703017) (lf 3288703017)) (node (lf 7583948877) (lf 900825483825446976) (lf 7583948877) (lf 7583948877)) (node (lf 16040943819) (lf 9076545771971115532324) (lf 16040943819) (lf 16040943819))) (node (node (lf 153937533648904) (lf 107212987547678) (lf 153937533648904) (lf 153937533648904)) (node (lf 11437512784544503578646) (lf 8855401012569777553438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215052822) (lf 1135039055815114830) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 8560262124484747264048) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8412526040113556504708) (lf 918839882200645667) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 9297978762848117375020) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 6494001586253917896712) (lf 1810525) (lf 1810525)) (lf 14020088513050138345532))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865974057410596) (lf 8264898035527627112476) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7047028805) (lf 900818886755680308) (lf 7047028805) (lf 7047028805)) (node (lf 15906676901) (lf 8560027921910960783380) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161436819) (lf 3375481) (lf 14161436819) (lf 14161436819)) (node (lf 132504104607917) (lf 8264916051025648255006) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151123) (lf 9298113881832055013440) (lf 5839151123) (lf 5839151123)) (node (lf 139104127639757) (lf 1098979475154960420) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14832345237) (lf 1008898686447255592) (lf 14832345237) (lf 14832345237)) (node (lf 135801968320663) (lf 7084360464600666636328) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1062934733338279944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1108019665060905138) (lf 1098987173078532166) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100617059360903) (lf 918844288233209928) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702576) (lf 7896125292435443646508) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353237) (lf 1044936277747367944) (lf 16980353237) (lf 16980353237)) (lf 16980517057))) (node (node (node (lf 900812293645844612) (lf 3293509) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049777679) (lf 8264961085922410414108) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 8855392017465150701620) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 6493992586751244533782) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 7527091324072197799966) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298226494919463764140) (lf 8781623046772594769956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15101075615) (lf 95668451000366) (lf 15101075615) (lf 15101075615)) (node (lf 516157) (lf 8855355982071061905448) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 1044926383417786406) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980628) (lf 8707836088069808390212) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26940786647049) (lf 1008918473160097859) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 9002983960264349253640) (lf 14967038111) (lf 14967038111)) (lf 3522827))))) (node (node (node (node (node (lf 1106053) (lf 3391763) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 116553870327875) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 8855247898978539700270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 828743704826249230) (lf 15101321433) (lf 15101321433))) (node (node (lf 1400971) (lf 3293511) (lf 1400971) (lf 1400971)) (node (lf 91277957943850287122137102) (lf 7822284264148849655836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044945627757707400) (lf 9298239976024551850036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 8560027923010472411158) (lf 16577781959) (lf 16577781959))) (node (node (lf 954862087519248530) (lf 810733699330375708) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 64324987412517) (lf 8855256897381701435422) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530389) (lf 8855446071655795523656) (lf 119311307530389) (lf 119311307530389)) (node (lf 61030076637231) (lf 9003083054849314373668) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 15033958558) (lf 1008901984982138926) (lf 15033958558) (lf 15033958558)) (node (lf 516147) (lf 1080956277062484008) (lf 516147) (lf 516147)) (node (lf 123709622509769) (lf 129754721378412) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 8781695132953935151192) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 1135023665269669972) (lf 128104984289417) (lf 128104984289417)) (node (lf 56630687948871) (lf 8265060175009817395246) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 9076536752677232869390) (lf 1876131) (lf 1876131))) (node (node (lf 112161730035844) (lf 3318163) (lf 112161730035844) (lf 112161730035844)) (node (lf 8781505959783715618958) (lf 963856087936253980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480325) (lf 1008906378532208694) (lf 15906480325) (lf 15906480325)) (node (lf 132506789159081) (lf 1107986673470193686) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 819742003734659206) (lf 1134992876326379548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 828761849185206420) (lf 8855355976573503766558) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002017000365523092) (lf 9298167931624653324364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946281) (lf 891813893100847152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 125905692598437) (lf 864791194952532022) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074925) (lf 8855220876281263800364) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 828744803935240200) (lf 1827037) (lf 1827037)) (lf 7852597337))) (node (node (node (lf 2617319431) (lf 3359023) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 6346391615862070296604) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 7527091336166825705524) (lf 4899528773) (lf 4899528773)) (node (lf 7852630117) (lf 1098979473678565390) (lf 7852630117) (lf 7852630117))) (node (node (lf 122889) (lf 3195245) (lf 122889) (lf 122889)) (node (lf 62126769446953) (lf 7527028273677414498334) (lf 62126769446953) (lf 62126769446953)) (node (lf 925775) (lf 7896125303430559924288) (lf 925775) (lf 925775)) (node (lf 62129722712109) (lf 8560081973902582349860) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 221195) (lf 1008895937332641822) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 7084324435803647606824) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 9298239993616737894484) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177961) (lf 8707908134668730171440) (lf 16175177961) (lf 16175177961))) (node (node (lf 88858040197222780681601030) (lf 107215269249088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581247) (lf 7896071249239915102252) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 9002758780282980319240) (lf 6241820749) (lf 6241820749)) (lf 2023647))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 15906218155) (lf 8855211860285916020764) (lf 15906218155) (lf 15906218155)) (node (lf 7047159881) (lf 918833285265195060) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 828759098391920660) (lf 1892455) (lf 1892455))) (node (node (lf 1946329093) (lf 3506553) (lf 1946329093) (lf 1946329093)) (node (lf 1080969475564880040) (lf 7895990176750040891422) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134419) (lf 9298239982621621616704) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091597) (lf 8707745998485074772004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10551960982613777399830) (lf 864785697394393132) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653869361651826838) (lf 8264961092519480180776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 1062934733740933134) (lf 5973401685) (lf 5973401685)) (node (lf 8389566549) (lf 1098997068683182168) (lf 8389566549) (lf 8389566549))) (node (node (lf 8486322024707362447522) (lf 1008916274136809507) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953526449) (lf 963864884029276204) (lf 12953526449) (lf 12953526449)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 123156241842254) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713432342661) (lf 8855256906177794457646) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 7305586271203111387150) (lf 1843421) (lf 1843421))) (node (node (lf 13624500363) (lf 3244369) (lf 13624500363) (lf 13624500363)) (node (lf 105015240155303) (lf 900805692616146972) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302231115) (lf 8855301946572114755638) (lf 5302231115) (lf 5302231115)) (node (lf 7584161895) (lf 6494001593950499291158) (lf 7584161895) (lf 7584161895))) (node (node (lf 5838659603) (lf 864776894858919964) (lf 5838659603) (lf 5838659603)) (node (lf 11363716799950764785684) (lf 8265006123018195828766) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134705007239381) (lf 963882476215320652) (lf 134705007239381) (lf 134705007239381)) (node (lf 110620845065368920025317422) (lf 8560081975002093977638) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 417835) (lf 9298113868637915480104) (lf 417835) (lf 417835)) (node (lf 123159866687688) (lf 972885282054144068) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798700558169410289718) (lf 8781713156148537688168) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1122437) (lf 3178789) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 1135024764781297750) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217821732469624815622) (lf 963865983540903982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 7231916388498450808846) (lf 1892515) (lf 1892515))) (node (node (lf 3154370575) (lf 3490145) (lf 3154370575) (lf 3154370575)) (node (lf 3288719405) (lf 8265096193911231774748) (lf 3288719405) (lf 3288719405)) (node (lf 7449731147) (lf 8855392018564662329398) (lf 7449731147) (lf 7449731147)) (node (lf 1080992019110232232) (lf 828753601907441700) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 963870386419851398) (lf 864780749256523806) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1098979476296204436) (lf 1008893184392675358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106488855) (lf 1080980466318344270) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 1071957878195994672) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99517413499013) (lf 954863182198366262) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 7822230229749414133804) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 6493992579054663139336) (lf 1827027) (lf 1827027)) (lf 206716105719896))) (node (node (node (lf 4764852231) (lf 3375413) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 7379562419573154644020) (lf 5973286983) (lf 5973286983)) (node (lf 6778560549) (lf 828744804740546580) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 3244399) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 8855193846986918133790) (lf 106114751783085) (lf 106114751783085)) (node (lf 925773) (lf 954868679756595264) (lf 925773) (lf 925773)) (node (lf 62129722466349) (lf 9076590807967389319204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269899) (lf 1080950779504255006) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 9297933724652820332584) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 9298240000213807661152) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587504) (lf 891820490707484740) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88859811120685952352403462) (lf 1008911880586788928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 900814488709169196) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 7969786148149640167432) (lf 6241755165) (lf 6241755165)) (lf 2072817))) (node (node (node (lf 73733) (lf 3473729) (lf 73733) (lf 73733)) (node (lf 1062946280693907620) (lf 7379508363183486566428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119310502125765) (lf 9298077846437966217268) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 972878684514615316) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704687637) (lf 3375485) (lf 5704687637) (lf 5704687637)) (node (lf 3557187603) (lf 7527082316872943042590) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 8855355999663247949896) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127590573) (lf 8560181053094384680996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12819095703) (lf 1008900885470511148) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719529) (lf 8265006128515753967656) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401673) (lf 792723704772952100) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576213) (lf 1099008063799459948) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1384489) (lf 112155421147203) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 7896161321232462676012) (lf 565315) (lf 565315)) (node (lf 6376054863) (lf 7969885227341442498568) (lf 6376054863) (lf 6376054863)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 131954482479182) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 8855301942174068244526) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 828752500919402510) (lf 876647) (lf 876647))) (node (node (lf 11611119749) (lf 3539285) (lf 11611119749) (lf 11611119749)) (node (lf 96218744414351) (lf 9298059818845317169180) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 9298059833138968330294) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 8560081966206000955414) (lf 7047028777) (lf 7047028777))) (node (node (lf 47832447049751) (lf 954848888547205148) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025331) (lf 7822320294045380313118) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 7896161338824648720460) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192090799) (lf 1062950678270148646) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1351717) (lf 918833285130903604) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 9298167911833444024360) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 6051171642093026263048) (lf 761931) (lf 761931)) (lf 16577781975))) (node (node (node (lf 1220741) (lf 3309861) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 1080987063388209219) (lf 1400875) (lf 1400875)) (node (lf 127007083520135) (lf 8265096203806836424750) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990851) (lf 8707655914397899292686) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3195235) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477615) (lf 8855401011470265925660) (lf 4362477615) (lf 4362477615)) (node (lf 61028197523471) (lf 9298167919530025418806) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 8560036937906308562980) (lf 16040960235) (lf 16040960235))) (node (node (lf 5972860937) (lf 918841536971112478) (lf 5972860937) (lf 5972860937)) (node (lf 65424633159703) (lf 8855392005370522796062) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1135024762163740750) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584194609) (lf 7969876242132420296752) (lf 7584194609) (lf 7584194609))) (node (node (lf 8412526040113757855906) (lf 1008913531129298998) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 7527091331768779194412) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 7969732104954111623176) (lf 1728667) (lf 1728667)) (lf 14020088513050675347548))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 7084306414808068325404) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 8265006135112823734324) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 7231862348601457147924) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 774706002561171486) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473472877428808) (lf 1135012667535769664) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 110016382146554406048989228) (lf 1044936279626416164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10478164998020038606868) (lf 774711505823563816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015642742935) (lf 8264925063722461151272) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 101165472743432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 972886383511928902) (lf 16577880275) (lf 16577880275))) (node (node (lf 100616656707719) (lf 1080969471201927232) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 9298059827641410191404) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980386013) (lf 882806691161735176) (lf 16980386013) (lf 16980386013)) (lf 1974465))) (node (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060943) (lf 7379517370382741323804) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125705) (lf 1080962874132250676) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 9002893894868871446548) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 3473789) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 8855247890182446678046) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1008916274136858696) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167084) (lf 9076689887159191650340) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 8191210140077751713934) (lf 1135001675037114412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717040857256) (lf 8265042157312772997160) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288981) (lf 1044925283906158628) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 8560181070686570725444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26940786663433) (lf 963882483530252364) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 8265105209906579554348) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 8560262102494514708488) (lf 1843423) (lf 1843423)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 963886874261880899) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 9298059828740921819182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 8560027918612425900046) (lf 1892581) (lf 1892581))) (node (node (lf 94568470102148) (lf 3539287) (lf 94568470102148) (lf 94568470102148)) (node (lf 7010555477762724118670) (lf 8265060165114212745244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980293) (lf 8855355989767643299894) (lf 13758980293) (lf 13758980293)) (node (lf 128108608430249) (lf 972878684648833046) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 100615985488007) (lf 1008913529384468508) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973625493) (lf 9298059819944828796958) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 8265105227498765598796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040943791) (lf 8707836071577133973542) (lf 16040943791) (lf 16040943791))) (node (node (lf 88255274378863047984037892) (lf 1008905279020490804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 783720898397323308) (lf 4362575925) (lf 4362575925)) (node (lf 1007711) (lf 7969633025762309292040) (lf 1007711) (lf 1007711)) (lf 1112522164304265398))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 1135030264486920288) (lf 7181033515) (lf 7181033515)) (node (lf 1035937878814244998) (lf 8855401021365870575662) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 891813890819145742) (lf 7315726437) (lf 7315726437))) (node (node (lf 95667109314694) (lf 3211625) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362477613) (lf 6346436652957855711262) (lf 4362477613) (lf 4362477613)) (node (lf 647245) (lf 8265042170506912530496) (lf 647245) (lf 647245)) (node (lf 16040943787) (lf 828759099465662500) (lf 16040943787) (lf 16040943787))) (node (node (lf 153937533632520) (lf 954852741804097566) (lf 153937533632520) (lf 153937533632520)) (node (lf 11437512780695877238806) (lf 8855446048566051340318) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 8265105231896812109908) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194349) (lf 8707836077074692112432) (lf 16175194349) (lf 16175194349))) (node (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 7379562415175108132908) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 828753600028393480) (lf 6510321749) (lf 6510321749)) (lf 114852565098911132447113276))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 8855193845887406506012) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899512329) (lf 7822320306140008218676) (lf 4899512329) (lf 4899512329)) (node (lf 16443547845) (lf 8781388850795878055956) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 8855211861385427648542) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150867) (lf 8265105220901695832128) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 1107986674409717796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1810589) (lf 1008898681950724136) (lf 1810589) (lf 1810589)) (node (lf 7010591510958326464662) (lf 7822230227550390878248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 738668406630473742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 1107994372333289542) (lf 2007157) (lf 2007157))) (node (node (lf 127005875364007) (lf 109956397858883) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028272) (lf 8265060173910305767468) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 1062950676256882696) (lf 14832803997) (lf 14832803997)) (lf 16980385985))) (node (node (node (lf 109962438189190) (lf 3342661) (lf 109962438189190) (lf 109962438189190)) (node (lf 91276186993368266130636814) (lf 8855256896282189807644) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 8265105214304626065460) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 828752501456273430) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 734173611149213724) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 819741998834958366) (lf 16308953267) (lf 16308953267)) (node (lf 102762974708232082422267924) (lf 8855392028460266979400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298240007367613317292) (lf 9076770951952484466724) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15101075613) (lf 95662746656814) (lf 15101075613) (lf 15101075613)) (node (lf 499763) (lf 9298077839840896450600) (lf 499763) (lf 499763)) (node (lf 794713) (lf 101166881308699) (lf 794713) (lf 794713)) (node (lf 1135041812513980596) (lf 8560262136579375169606) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 57727649128485) (lf 1008918479804039244) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 9298239971626505338924) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 9076770936559321677832) (lf 1826975) (lf 1826975)) (lf 3375377))))) (node (node (node (node (node (lf 1138821) (lf 3178773) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 116561319460942) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 9297969756748374245422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321433) (lf 6051207674188580175886) (lf 15101321433) (lf 15101321433))) (node (node (lf 1663115) (lf 3342663) (lf 1663115) (lf 1663115)) (node (lf 97318524510375) (lf 8265006121918684200988) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 8707601875600417259542) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087049461892) (lf 819744752848519196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987297813) (lf 9297978755151535980574) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 9298167929425630068808) (lf 134704470319301) (lf 134704470319301)) (node (lf 61029808201775) (lf 9076870031144286797860) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 15033958556) (lf 1008901980485607470) (lf 15033958556) (lf 15033958556)) (node (lf 516139) (lf 1134999473396236328) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 134152767569947) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986896983) (lf 9003056061838852423768) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 1008923970718318659) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834057990151) (lf 8855355985369596788782) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 6494001589552452780046) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1008892084881047580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611405) (lf 1080963973643878454) (lf 15906611405) (lf 15906611405)) (node (lf 1080992019110461640) (lf 8781623039076013375510) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 963857191810515078) (lf 756694358199435294) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1098979476296319140) (lf 9298077834343338311710) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834291348) (lf 9298239989218691383372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584211053) (lf 972878686393663536) (lf 7584211053) (lf 7584211053))) (node (node (lf 99517145063557) (lf 864791188510081078) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074909) (lf 9297942734051098345516) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 7969669054559328321544) (lf 1810643) (lf 1810643)) (lf 1693418338862825560))) (node (node (node (lf 4764803079) (lf 3408175) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 6715326497336932417564) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 819754093462863924) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 9002983963562884136974) (lf 7315693637) (lf 7315693637))) (node (node (lf 401423) (lf 3244397) (lf 401423) (lf 401423)) (node (lf 7583703081) (lf 756691604051656734) (lf 7583703081) (lf 7583703081)) (node (lf 6510190665) (lf 8265060184905422045248) (lf 6510190665) (lf 6510190665)) (node (lf 68726792478765) (lf 8707655926492527198244) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1286299) (lf 1008893184392585246) (lf 1286299) (lf 1286299)) (node (lf 135802505339063) (lf 7527046293573482151976) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856689) (lf 8781695110963702595632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88859811120685952419553314) (lf 954868679756505152) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 828759097586614280) (lf 8389369941) (lf 8389369941)) (lf 1958111))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 7895990175650529263644) (lf 11879686309) (lf 11879686309)) (node (lf 5973286921) (lf 7896125296833490157620) (lf 5973286921) (lf 5973286921)) (node (lf 7449944167) (lf 7969786154746709934100) (lf 7449944167) (lf 7449944167))) (node (node (lf 3557007381) (lf 3539321) (lf 3557007381) (lf 3557007381)) (node (lf 1080969475564863656) (lf 8264925058224903012382) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16309182611) (lf 918844280381472840) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091565) (lf 9002893903664964468772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10551960982613777399822) (lf 954857689941966892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653868811560468630) (lf 7527136365566029725736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 738675560972320788) (lf 5973401685) (lf 5973401685)) (node (lf 8389566517) (lf 1108004267937939544) (lf 8389566517) (lf 8389566517))) (node (node (lf 8486285992611741450374) (lf 1008916274136809539) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953526449) (lf 1008900880974069804) (lf 12953526449) (lf 12953526449)) (node (lf 6510338135) (lf 7969876220142187741192) (lf 6510338135) (lf 6510338135)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 1138823) (lf 1138823)) (node (lf 128104984289447) (lf 123151745400899) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377215173) (lf 864786791201767470) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843417) (lf 7969669057857863204878) (lf 1843417) (lf 1843417))) (node (node (lf 11611119755) (lf 3391829) (lf 11611119755) (lf 11611119755)) (node (lf 97318524477583) (lf 7822320292945868685340) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 900819986267308086) (lf 15772262603) (lf 15772262603)) (node (lf 7584161893) (lf 828759098526138390) (lf 7584161893) (lf 7584161893))) (node (node (lf 3691241495) (lf 89620667285532) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764670996) (lf 8855301933377975222302) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 121510599237781) (lf 1008918473160114252) (lf 121510599237781) (lf 121510599237781)) (node (lf 13503521126143666798638) (lf 891813892429758502) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 8265105207707556298792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866671304) (lf 972885279906660420) (lf 123159866671304) (lf 123159866671304)) (lf 16577880279))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 1135024762163740739) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98531217821735768159698950) (lf 1008901980485697582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 7305703364793423233038) (lf 1990891) (lf 1990891))) (node (node (lf 5301854223) (lf 3514795) (lf 5301854223) (lf 5301854223)) (node (lf 62125695688749) (lf 8855392004271011168284) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 8265105215404137693238) (lf 7449731143) (lf 7449731143)) (node (lf 1080992018976014504) (lf 7231871364596804927524) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1543675913) (lf 864777994370547742) (lf 1543675913) (lf 1543675913)) (node (lf 1499191) (lf 1080950779504345118) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1135023662652096590) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584210993) (lf 1098979475960266800) (lf 7584210993) (lf 7584210993))) (node (node (lf 125906229502117) (lf 963870381587324982) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 8264952087519248678956) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 828752500516749320) (lf 1827019) (lf 1827019)) (lf 206715971502168))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 8264852999531353325596) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028807) (lf 7527136372163099492404) (lf 7047028807) (lf 7047028807)) (node (lf 15906709733) (lf 6125057704176870785044) (lf 15906709733) (lf 15906709733))) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030849709) (lf 9297915704756752678942) (lf 132503030849709) (lf 132503030849709)) (node (lf 794697) (lf 963875879145553984) (lf 794697) (lf 794697)) (node (lf 68726792429613) (lf 882806693040783396) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1286173) (lf 1134993975837745182) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 7084333443002902364200) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 738675560167014408) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 972885284000301124) (lf 16577896691) (lf 16577896691))) (node (node (lf 100617059377319) (lf 1008911876090257472) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564847) (lf 7896107278036934131756) (lf 1564847) (lf 1564847)) (node (lf 8389369885) (lf 8560081958509419560968) (lf 8389369885) (lf 8389369885)) (lf 2072801))) (node (node (node (lf 335881) (lf 3506497) (lf 335881) (lf 335881)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 954862082686828596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1062950677062189076) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 7717953587) (lf 7822230222052832739358) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 9298077857433082495048) (lf 64327403610181) (lf 64327403610181)) (node (lf 130307497500845) (lf 8707755005684329529380) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14966579351) (lf 1008900880973979692) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 8855301938875533361192) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973401673) (lf 101166076878884) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 1099009163311087726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 26940786663461) (lf 112163272900684) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 8560181037701221892104) (lf 6376054815) (lf 6376054815)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1204363) (lf 1204363)) (node (lf 101716705222821) (lf 138546787237923) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 900815588220796974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 7231862345302922264590) (lf 843843) (lf 843843))) (node (node (lf 13758603397) (lf 3359063) (lf 13758603397) (lf 13758603397)) (node (lf 131403384971431) (lf 918820091125661724) (lf 131403384971431) (lf 131403384971431)) (node (lf 7315497029) (lf 918834384776822838) (lf 7315497029) (lf 7315497029)) (node (lf 108807456308923179341512744) (lf 8707655918795945803798) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 100615985488019) (lf 963859940924637212) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 7896107270340352737310) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 8265096220299510841420) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194343) (lf 1071957877524906022) (lf 16175194343) (lf 16175194343))) (node (node (lf 29140078370853) (lf 954862087988478004) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466523) (lf 9298239969427482083368) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 6124958618387998687240) (lf 1007709) (lf 1007709)) (lf 16577781943))) (node (node (node (lf 1351813) (lf 3326245) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 1080987068958376032) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 8855392014166615818286) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 8781442890692871716878) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583703087) (lf 8855446047466539712540) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644899552838074382) (lf 9298239977124063477814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 8781397866791225835556) (lf 15906726091) (lf 15906726091))) (node (node (lf 153933104447496) (lf 89620801503262) (lf 153933104447496) (lf 153933104447496)) (node (lf 11437260579116744491030) (lf 9298113863140357341214) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151126) (lf 1080987063388209230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161841) (lf 8560172052492199690288) (lf 7584161841) (lf 7584161841))) (node (node (lf 8412490009117514285188) (lf 1080963977066709046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 8264961094718503436332) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131)) (lf 14020088513050675347516))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 11068532859376786292772) (lf 7527028272577902870556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 57729259986953) (lf 8855301945472603127860) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 7305649324896429572116) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 7822194193255813709854) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 132507057873101) (lf 1062950678135930916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1279072875734867994) (lf 864783498371137576) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 135802505322663) (lf 8855220874082240544808) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 882790748243132424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 1044943977549987910) (lf 16577880243) (lf 16577880243))) (node (node (lf 127005875314855) (lf 1135012670153392192) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702576) (lf 918828887218683948) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 891813890416492552) (lf 15101304989) (lf 15101304989)) (lf 1843393))) (node (node (node (lf 92368171745412) (lf 3195205) (lf 92368171745412) (lf 92368171745412)) (node (lf 25841409253391) (lf 7527091322972686172188) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 1135006070466002996) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 9002983966861419020308) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 9297969747952281223198) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1080973869248528456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8855504637150434525356) (lf 8560262117887677497380) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12953313437) (lf 864786796906020910) (lf 12953313437) (lf 12953313437)) (node (lf 105565532897448) (lf 918826688195428392) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973385289) (lf 1071946881670430756) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 8707755023276515573828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 57727649128487) (lf 1008918473160097827) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 8855401020266358947884) (lf 1630403) (lf 1630403)) (node (lf 15101321375) (lf 8707836055084459556872) (lf 15101321375) (lf 15101321375)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3522845) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 1008922871206674499) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 918829986730311726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 8707601871202370748430) (lf 1925349) (lf 1925349))) (node (node (lf 112160656146564) (lf 3359067) (lf 112160656146564) (lf 112160656146564)) (node (lf 8781505959783715651750) (lf 8855355975473992138780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480331) (lf 9298077847537477845046) (lf 15906480331) (lf 15906480331)) (node (lf 132506789388489) (lf 1062950677196406806) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118208171532423) (lf 1080953531236483100) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702591025317) (lf 918821190637289502) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 8855401037858544992332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040911023) (lf 8781623047872106397734) (lf 16040911023) (lf 16040911023))) (node (node (lf 88255274414891845003001860) (lf 1008913530995081268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 7822203208151649861676) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 6493920521460625080328) (lf 778267) (lf 778267)) (lf 7986913385))) (node (node (node (lf 13221798021) (lf 3375405) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 1135039058432458864) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 8855446057362144362542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 972878684111962126) (lf 7852597349) (lf 7852597349))) (node (node (lf 95668115988618) (lf 3228009) (lf 95668115988618) (lf 95668115988618)) (node (lf 62126769446957) (lf 6420223629252828135454) (lf 62126769446957) (lf 62126769446957)) (node (lf 647241) (lf 8855337980866691924032) (lf 647241) (lf 647241)) (node (lf 15772246187) (lf 7231916400593078714404) (lf 15772246187) (lf 15772246187))) (node (node (lf 237595) (lf 954849988058832926) (lf 237595) (lf 237595)) (node (lf 11437512784544503480342) (lf 9298167906335885885470) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415315) (lf 8855401042256591503444) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194345) (lf 8781623053369664536624) (lf 16175194345) (lf 16175194345))) (node (node (lf 30239724216359) (lf 918839882200670272) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 7527136367765052981292) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 7231871349203642138632) (lf 6510321741) (lf 6510321741)) (lf 16980549869))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 11879686315) (lf 7527046286976412385308) (lf 11879686315) (lf 11879686315)) (node (lf 57730333745221) (lf 8265042163909842763828) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 864788446912544936) (lf 7084333437505344225310) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16309199059) (lf 8855401031261475225664) (lf 16309199059) (lf 16309199059)) (node (lf 130307900154029) (lf 7305793448880598712356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 8264952085320225423400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 738675560569667598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566579) (lf 1044953873154637912) (lf 8389566579) (lf 8389566579))) (node (node (lf 127005338427527) (lf 109964249645128) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223011888) (lf 8855355984270085161004) (lf 175926223011888) (lf 175926223011888)) (node (lf 16980353229) (lf 1071957875511640072) (lf 16980353229) (lf 16980353229)) (lf 138554573062336))) (node (node (node (lf 109962438189188) (lf 3162439) (lf 109962438189188) (lf 109962438189188)) (node (lf 91277957943850287122169894) (lf 7379562406379015110684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906121) (lf 8855401024664405458996) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 7231862349700968775702) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 711654507528044572) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308920467) (lf 7822239229252087496734) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400518164) (lf 9298113886230101524552) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1957999) (lf 8707908128071660404772) (lf 1957999) (lf 1957999))) (node (node (lf 12886196380) (lf 954858789453594670) (lf 12886196380) (lf 12886196380)) (node (lf 499755) (lf 954855485617061928) (lf 499755) (lf 499755)) (node (lf 729161) (lf 101166881923120) (lf 729161) (lf 729161)) (node (lf 1135041812513849524) (lf 8707836089169320017990) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 57727112224777) (lf 1080976071694614604) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943860034904130) (lf 7527082325669036064814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 9003056017858387312648) (lf 1843297) (lf 1843297)) (lf 3408145))))))
set_option maxRecDepth 524288 in
private def p35437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d40e550638cfa418a88fc4790839447644291070391446e0ac8035014944661f786730a5610b288bc22100f944561978376a2270b643ef51118c1e1622887c25f07354436307858ca2173fdc440510987ca0dda883c8a5107541261e49048a20b09a425280a08a8b15142a085b8a207420c45d51018f7e157637a862f0ef5156e2ad85ad0ab940860339020a1ff13742ac50fd8e9e197431c50fb89e21012847c65d0a22423a7d4c3f51f5143e601a8159216943de1f2817ea1eb19cc298842ca1e7015c03d43658d0a016c21f436386c60e441b250f1805a42ea877c77b05f21bf2873c18b21cd43b62a4843ea1d700240028124a1d3001409350e78cda013c0e5443987ee10e2872c22721c711fc03e50e180c210f286fc1a701fe0cb27fac0671fe943761d1839d073e2eca096c02d00ee003c0504129825a004409450db831a00dc0d94783815e02c455f477f81a2040237ec7830c421dfa37cc6fd0c3e1be286cc7b10b9641d486bc6d104b2435647a884391aa210a869c2370505434633081baa19f020c04e50cd8e9e1df2865c74f0cba1df2864c11701ae0cac1b950c7868e0d0c1cd50c5878e0d72861c0d1024d430626284d3099a343a85fc0fd065142f604180b8a177020c05050b9831e07ae34381eaa0df0f0483750b7810602f2431c38f10e6218a42cc8e110b142d6041809ea16705340a3809ea163137c3ad50af810602ea833d0671e5142b60c88241004142ae0098638a15319d4853c3ef08553dc67b887a51ecd429614982e4a1470bd41cd50a18f423d7a84fc18f0d0618e284ec0d30201426e34b81c92133030445d488ba106222a82bc01120ad425e11f829ca12b130c67b509389ee4246479889191c22242847c3f508f600cc20e508d8cee1aa2477c3b507ad1fb647787ed1152180a845c3a107b1422647988df8f561fbe3f788dea10f0e8c3db47b58b821ed2842c3ed080510a61f78428a10723a443f419d831206723dbc7b10f6d420602b8078a0ff0fb4320845b080541f63a885b8814b034408140a38146001c0525073a0e6180a83dc1410776043c0b2507982820ef40598166a09b0ed482650778ee61db431c5075875a1b443dd507387b641c645688af10dd41be11f82cd0545042629b81059fd6209203fc1050012042203ec07f000a01f23f3c017002217ec05d47e580061f9c3f2506d8d76124a835c017010e04ac834c5510b7111060328440901f2384407444187ee154c3428440a0cf3c9c3d18f30a0cb0f3c3e55063831e0d2410981e8a0c3063c105834903d1145628a85888a2f141c28b85b8a0bf063c33e820f03cd41761ad9038a0b7022414a80b8a0b319443545057802e02ea82ac1850bae05fa285c5010a1616e2829c2fd0735414617a835ea09705ac82580b8a09f00f4083504d87460f6a825c017024d41263078184a08f0344095504587ea063401f8020a08713742dc50419176232647488c8a07f20bc45e487b914a21ea81ec16b024a005c05c482f91d620ba81dc16b017d40e63a7879ca06f19ec819502781a60e6a41bc16b204d1fae3f58836a06b0a34143839a9fdb022c05d48219fda208221dc3f7087540ce1fb843ca0631efc3ef502f8d021a2414f502187ee4082816c1a3004140ae2e785c317f5404e8098820a053196c37b47b58f621ed2813c0bb002e0492812c3e91d1d408e0f586830d0e1f2a810c6890879407e34381e8a03b063c0f5501b81ae049280cc0d10249405e11f82cb054540560a78186a02723ec453501181f603d4010500f8c5e1df2806c23f0545402e2ec851ea0131e3c3ca8638a00f1a14802c3f70881400e1fb8689088140060c7868903d53ffe3e687d519c53ff626e85249ff73fec3eb87d319913fee69187d5198d3fe67fc87cf0fa6349a7fccd230f9a3492444c8fb111120264678808918f235c46348538e9e1dea3fac7f510a53fde47588769feb1a240f44879918e235c43c4ff3914e225e47d88969fe3205c454484191e221027f7cf9f11513fb647d88ec9fd71fbc44d4fe990f6229441a4fe790ee23ac45e4fe58292053405d4fe38ece0ea43dc4fe18d6a1bd2428c85111c223ca7efc23f053d3f7633c86a68d5f08fc37781a504d91ab6356861d0d5d234e40e88f68fe31fc44694fbf87563efa7e8c3a71fa13f6e0c8819307353f6616482bd17a53f5e24885b89fab1bc43e04fab8f623eaa7e9c05d01751fde3fb885506753f463d885cf0ece1ee27e7c3b31f593f367d983d89f9721a440bc8f1102d200e7d983d68fe71fcc4014fc990d2213e478884e9f8f0fe41fd85b89f8b159426c84fa9f870b241ed4fc18d9609627dfc5cf0d961eea7dec2f51f712a561d183a115293eee05785f11f393ee611f839a9f6f04fc2e781549f6b1ec43b383d70f6e3ece7cf88689f6314dc26b85b89f5f1fdc44b85369f5b0bac19d4fab8b9e1ee27d4c65d08393e9e41680c191d220e205fc0bf001e0302459c3d710e31fd443847e38fc622cc30d4fa58af23c9a424c8d51091211647d88449f4703440104fa189ba14827cfc8f111dd3e760a082c9076e0f6c0b38f9b90ce3e6647d8820905322bc4144f97876a0e8409f82ab07b621bc0ab881d8fe620721efc81711e21ffa1eec3df06f60f727cac13f0b860e840aa4f93891e12a27c8c3b307b93e3e36083990b71) (ReplayFast.packedGroup 6 0x4282835c52d0a5e3bd2811d06b00b6408c8d88ee108b63bda778c4b309623bc28e1c51b1f51470602d843aa37f3b743d18ed4a37b016c81151bb8bfa05d28dcced1089a3b4a8dbc0c71d8146d67768eb103ee3b028d9c02d2101426684c918aa363119422c8ee28c0b162c2e88d5f0a0246bc30285b8a35f021c24e906ca35b3bb470c8eb11d82412c3368271018222ec34b918b0c7a3b7c89d8eeea3570cbc82351a99f3205928d3c66b214d09c602582710cda07228c5c6410d2d45ee39b872f1e0144f6854911da20e448287ed19d1c363b0c75990c98cea09c486490a8a1f7106c29250f58e7e1ab2877d1a30cea09c486450d9896212bc710503da07a3bac2278ef6a193221c41e81c8a1430a4483ac68303cd41ae8358eeb088a3b82835c459089a3b7a825cec10e6e3bb281ec465089a3bb221fc689087d408e33d843e9fff195c8774fe381a243227e0c00f20d5184602986109f7f3f1c8bd48fb806a462a215c66d085523c6337911c8e1b19bc38648e9875a436246cc05d2079235e02e904a906f017441b48d5831e408a467c3ad1f8121fe031887e91730fd487e48b780a644f2457c3ef21e922b63cf90a0914b1ec483a47bd8fa63ffa0aac13f02a905860a0816082cf05040b3419b8f621ef20c4c1890335067e0c4819e82af04fc0ab4151827e05420a9c13f02a50ffe1f683fe88030fb4200440787da101a0b4c14102d105960a0816482c705040b141cd831607320e2c18b038910b61f7842c8393062c0e441c78316071a357c2cb0d5d228e3d88fbe91431ec47f147b98f621ee2217c3ef085d1eee3d887ba90e7117c87d47e190e61f8242ec87310b920ae439882a903f21cc40f481390e6204a44fc8af1159224e4578892902322bc40847e9914a1fa2442c8a51109200646a88008ff323c43fc438f91e20e3a067c8f1019d1fee47d87fa810323ec040485591f62152446c8cf11b1218646b888c800723a4001461b9172186a402c8b70c35168e45185a28ff7227c2d147f99142168a1c7c861071d033e40280ce81031fe404047e18ff60202001c7e100051fa63f480028abb1efc32b855ca34b18bc37a51a38cea014c25890a6a3431a0421c519f80ae452a890c05322410d5e22a8356a1c30fdc87050d1831a4342854c053215141b61fc906ca0f317c483c506180c6418282dc05f20b503760a580dc8497064412541e7831e079a0f2c18f03c9124e1fc8492837706340dd41b9831a06e20dac18d036906de0c681b683c7063c0f1441987ea106220fc3f5083d10fe1fb843e8603064c18044e987f613a20d9c18d036505d60a481749f570ebc7d5441b87ea106a20bc3f5082d407e031901ea0c7018c831505f80be417a800c06720013f562ef8fd4a33b01340298e10a3370e541c9835ea333073c05f519789ba15528cac55323271a141a69038a32311c4819518f806611c403d518d80b640ca87dc02921f5462e0ac8101002e0272215c1f708554626340903286cb11d41fb854706c9461e35a86f290ef016443b435986b205b60b68124a277196489d518585ca3ee4173518380ae01da84dc2e505ce3ef61e38fbc90ff034443f48eb806601da432c059042244aa41ec8651079234611083e706f1226e1e6818490ff0d6c0954877841a01da308c18b0cd607dc396827308560724308883d10ca234438544f387d20612276c077091b001c05e442b831609cc396909a880b04ac0048076880700a41f788bd117623ac474887710fe100c202842d085613cc27685ed091a168c44d8536a03f063c1ad901ea207440c34b512b831e44aa8c0c8a9111f23c4447517f8f7e1df287dc3ed0c8243ea8becfcb07a945ee83e85b901b213a28bcc15907d6061a8bbc18b04f607228acc3ed0809072e0c581caa23b062c8ac827b223907ae031818f06b607aa892c657224923860ac81009137226c47088a2a2eb0c841f48378a2e70184802483991d220e487351338e9e1974899512b8d0e44aa8b8c4090b1140c61f49030a007019c801516f907a186c43288b8a1db019487645058a0a16e28b6c5dd0b7145ae0af814f22d30f4c0bf51678e7e1a9a462c8eb1189233646b88cca2cb110c03c5135844a44d288fc653223d458e0b58126a2c300cc03c511f8a26447a42fc8fb10be0e3a8afc3e505cd457619783e906ed0d1e0c5832f068e0da40e6826f05bd456e0f6807ca2b319bc25a90a69feb18bc390443d87ee19ec23b843c8a4f063c7fa45238a46169c2935157844e01f220ec3f5083945560178076a2a71aa430f8720a2a319448a7c6790d5145361ca829ca29700b403b5149805a01e289dc3f5007244ea386c4b50e19451e1a68376a28b0f9412f815902fe0de41bb83c906270c4c1cd51438d661b528a0c159013d0d1e1a18347221d44fe0ac817ea1db19ec1fb847321d9417e147905ea27b0fbc19a90f52242441e8838884a277129420d5139894612742dc511982b200d404f4357808e44621a8c35106ae0e6a45ac8eb116a186a0f4c18f03d144de33d846f0ca61aaa89ac74b0d5944ce28d83210f01097e01a8159010a097c04e513182b2040a880c3eb030943be88087bf04ca43bc897c3cf073544b63df86fca2570d2c0f451298d6a1c82893c73b0cee1c8288fc3f5223d44963a787bf0ef5448e123839aa23f00f488f51218316)) (q (ReplayFast.packedGroup 6 0x3fdc769847b1d9e00b48a58641002209d483f83ff005213ac8988e5284eb125424b827502591c3630284432346221c41e8883119a10842b084810066460c3868d751d0a3b5409891451cb51c3633a804d0f461e9438683e506ee0de419781cd04de09ec47881311aba0c841f38f049abb39743e18e6091e33884745470d896246fc73e852d0f863b6413d872b0e1a34cc35987491dad21ce12f88731de63ac2439c60504be21cc8cf88f11dda11d477b48f191e2357423a8d731d023b441f291151c46451472b4e238cda0fb4025818b019a00a4711907f10ea03040018ee7815207326aecef31dd521ce4398ef31dd921ce3d188731aba3bc43e18ef49abb016c77348738c0a467c3d287a30ac221cc7798e810902357477a4ef380b6452a439c56110e63b440178ee980b601da439d1bf009619b47688e5308e21f0c76791c91db221cc349827b1dd13bbe24b907e91e33bbc23a88f09ddf3bac2388ee09dcf12cc78090050f461a147734ee990ea23243884ee78d023c1a743cd6b1d66467c73c81311d5a45147274e4982b2040c04e84eb04d20ffc3238ef889e3392401484f10802125424b812d04d23a1a772c3cb07353b7e24b864707fe421427580292262396a75bc3eb05c93a262ff81809cab0fac1734e23892a125c09682691ddd0f9e1f3874305c938863e18e889ac3015c86148b78d024012215c341025509d61348ed684e304c472a425f8c0a110c0f6825f08ee08941138ead1c2a3af413a8ed084bf097c1388e1d018e3b12201c5d10a3d09d602590ee84e3097c115860503da110c20182711c22384c027842b1c3222dc7128d611c3611ec70b864104e935862b087a50902388c89981311c0510ae221847508e2386c70b87a30c82389413ac42b0f863882138c60504be08ac2018275222218140f684430cda358402482710e6e20ec06088851176468c8c58eeb11e311ec76f40498092110c4784d61888615843d187a50902464c8e68271107622148d18d5d9de644cc41cc1311cad09d603981ed088611d423888391d56445c7598eaf0e6e1e8c75d87c31d6e199c13a87112082462a41cc1ed0cda426433681ed0f461e948e5883904e2030445d918b0d2e3ba4773863b0c7a1a1481c874f1dca0dac8bf48398cda3afc7668ecb23161a1481c88bb065e20e2478cec1116e23c48d591928c230fa40c3440384be08ac302807303da110c882904b1ac235747038e111c2638643368737233a184470d847b1c2e19048c588bb0182420c890842d065e1e2c82384031c0518463d18e250f861844710504b8c0a097c1159105088646d48259111818e3aaa825c1ed088619b48e791110962412c7608eeb04e211ec0608edf1176462a888c443239e012c03981ed23a20cbc82380c71d823b0c72891a308f6220475f8ff70c8200a48ac84eb222147463368443039644f4060904b1dd622ec23d918b1dbd473e0f687a32326031c8e6c04b1d8223c48d5c7c31d91464e0258ef521de3b32882c07303da110c23a8471235644147038e1b0f461e9471291931c4546ae73c8eb30f461e9475d91931d714416336910521333b0c77082710e6e4262882c66d00961e8c3d291050c82472c34b88bd11763fdc060887304e2072c72891ab1cf5472e395873722af3b243e18ecca20b39fc77491931dcd3b7617988b49adf056403f425f8442385412f86051ade08847564d6f809208840f684431ade3b4445b88f11dba1f0c76c4d6f80e611d47699007237d097e1108e15044239f4110860500e601d4221825f1ade3b5475681ed22ae3b4476784b12346190489e888121060cbc7fb88bb0256462c00b80d10e62394c76b802904d2421424a80a09adf097c11086051daa0884039807503da110c7688ead096219ac8d1913d21060cbc45d812b002e441476b863d0e621a5a12fc2210c0a01cc0f6847508e23ab46b78ed30096472406890c302560f248df835304be0e6a8e4ced50cda3b4c7678e53239221cc34288750f4a030476d81cb0e9e0cbc3ce51b38ba612a288bc4b3200a1a0475b50d9892a125c05082691df13c0625990050d023c02302c60500b2436487e802d00f543f61088e14a1b301f43028211041a43260638ebca04703dc06e46058c0a408c03e82271c2922be4578e24a047181481190d900fa07b411390fd09623ab402690c91d7943f611391bd1da1436689a860580fa43f48d98e071c22408c70e91171c2607dc39b91c11c3219b411591cb21b212f401680790022473470d86050b1947360988e0302b2040419091cc8c0b18142c58e1709d619048c58fe707fd47363d28e22a3971cdc8e08e1903ee19b485490831176462c34b8e170c7a44ec70f51ad822610b288bd0fd222e385287ec07d2382408c8d991cb21fa12c48d650fda36a01240f680c71d8a3b0475588f1227a22dc764832f1d9a19fc81c8ecb0f4a443487e51b59d0212c48da51cba38246cc11091cb239a12c476851cd844207b48118cf302263b4489e8eaca397088473e51b99d8604c47285023a21a408a8abc66d0cea3bb281ec2f5064d408e81191c122ae40f2811d1b9204600cc02d80789dfb14c477e4e839d0614ac74551b5a39639e28d6d1b52359472e0258e811d0a39ec0fb90c8a39346fc76951c785ee03728e2ced51d5a07dc75e51b1a21610b2850c20d00b2) (q (ReplayFast.packedGroup 6 0x1704450520789ca0372902c05f03c5477e8ef88f2a4071a4c3d752019e561efc797516781be459a8ffc5cb0f7547f63aa84e8a0971d5c82551fba1123eaa8fcc85f107e09528fbc2831052212a185c38d061547d63c287aca3e7073c14f51f18f860d7a8f7c2eb061547b632f865b0f8147ae2b984faa3d31b442e5819a914b172c45251e7870a0c328f2c5650eca1eaa8f1c4d90aca14da8f0c5f50f95477e44884faa3bb076c86251db8fd220128ecc7910f2e475e37186d90c71475647c9102a3a71d9c8de51d187521dac3dc51cf9ace0d8a8e6c1a10649472e17a83289007200c3dc51c983aa0d72877c5c70f5643bc3dc51c387ae46fe7d987baa37b0bac428c3a910a21ee20b4c3bb0bde04543c58169067646e642c8824a36f1a0c0f251b58e360f3c14f805f054546b617d91ab89c20372786c1f11e19468e40f8894a33b21c4473519383420c9a8bfc4dd0aad45e63b487aaa2cf1d741945163837e0ce28aec05f004145163b2876718b945063428438a263039c0aa5117822614ea428c851061944567cf88a0a2230cac885c39504d944162e387650f71440e3b28faa8a07140c2dc50fd82260cea877c7ef11e506d632f81b4a1b323cc3f787aea193124c2dc50a9902e203206ac03b01a9429632b877d0c5e1bca84cc10b0f0a0d82841c1cf053941b6032843aa0d72004413505d88ee46f27d1c05d1f45412e06983009e0b3c140dd50499d9e0e6a6b8c05f1ae1410602e916281ab03540804ef5898a133477a503980c246227fac655006e06e26b3c05f1acd3c1e42f883f04b13c1604d807e9e0318a47fa4eff806e06da77ec65521193bd6842910b2151150e3308542841308240dc47538ea60c0270ec661007e3872778c1e71f7a07a2776c063069207a2771c661007e107a770c08720d93b7e43483d89d9f1af41254ebb8c5e187c3c04543807e107229ec5430a7a16e2758c3e504160b9a72ec6670e5612bc72e4e1f807a470a388c2091c3d1c3e0ac90ce863b0c740dc46158e1e18543884eaf80ca40da745c64d21093a1e24786c09d0b0bd41b04e8382d601748574e8183da1ab273fc68903cd39e624680789cc31cdc22786969cbb440c8534e5ba10a3f9c34b4e598cbe06e272bc61d036d393e32a81b69c9301548a44e258cee459a711c03100f13886326819d1fd2456270fc67d0caa38760f481e703723ef40db4e1b8cc206e270cc0592295385633081b69c0f099c0db443d80b610f20d9c0310365380e01880769aef0fac8524d738dd21d326b8c29b0d0640726b3c29b20e9357e741852d1df935761e483608a1f139c3ab80dc8a0b19ac45e88bb1fee420c83f84bd214d083628785048093012402c820d22952b26343905c841b083487e80488e8f14b473e420d809201643a3820d219123c613288cd8d7209a2457c6030ff222a2439c7370e563b22106c04900b208348a5483985ea0c923a3c211229518160ac832c8a370bf485844f1848e18e21f3c34902510d1e28d841e84e31af4134c0850495097e8358e8080931814221825f04d201247088e131de638648ce8675233e381c1388e1b08fe11ec70e8e1703ee1cdc8c588bb0182420c8d690e684e3012412f82691c26467c7038e110c0a3bcc70c8675233a110c296842d110e20f470a8271056645740e6427183960cbc087857d06ee2b240bd8b8e809309a488880c70c0a012423e847f088609c48d188811fee09a412f919f1d863afc73d8131005a452c7288ebd001e00440ac91410202040c24a832109d63b2c32583fe8093031c302844304e2468c443883d11023fdc33a818b009a12c421083ef04d2097c762919f236a3af4016914b001e0d1c761804908f63afc32086931aba12548a0809f1ca200a406691590fca13ac0548589039a05f488a43479d8a10842b084810f461e947668ecb226646e213ac5ff030909c6134825f1de646da134c25f0c0a110c1388d5f1c2209d470c919d0cea0f9c70d847f08f6387470b8e1507ca0de41bb919f1c0e09a48a28e03005241fc43a80c121060d1c45743e79abe38548cf8e0702624514701427588ea11dc02d8e1b1c3a1e8c8038e2484d3125424b812d04d2387a138c25f0c0a09d423f8e870c0a09d423e847708fe097c22182711dd63b848d188811fee00b48a5800f002243641f38e491cb10f9e7fb8029210a191c77c874704d2457c76942718c0a11f422183e704e213c40178077001e00448d188811fee05648a0809d0206125413484eb0bb20ffc25486470b6e451476b44f18e96468c4408ff7233e13c40988e531ace0f94386c37721360de2138cd71233e39fc767914504e10f9e30284771da235cc8cf914510723a0213ac25f0c0a110c43984b1009a09d475a866b214e22047fb83e71d6611ec75786410c1e45e42c48e4f09d600a48ac43e79d6a10842b087a30f4a3ab42408ebb1d720f9489991471c9e04c473c42758962181422191a31102220c7fb88610e1a09d477b847b1dc600b48a5800f00223b7c77f8269025a027424a81591cb600a420084eb0b1217fc0be84d50e460b9a13ac4432346221c41e8675009a108413a83e506ee0de419782f5039a09bc13d82df119a12041f388f09abb220c43088811fee0ffc26a84eb0bfe1622478cd772092443a466c32f039a09bc23d83e71df509d622191a31102) (ReplayFast.packedGroup 6 0x300c15a83b5209a219c434886d108a210440092d7175e08dc639825301620654065827d00d201bc0de8b5f0d4a08ba96bcc5504124b5a942c5710275082638d8209175e0af44598c6925b62d7c1ee886910da205c40092b714e2025c639806f019612cc2588ddf1dd23d62104c71b079e0e8c1678fdf25ce21a440b820918d2026c9428a70841308fc1678fdf252a29c4136809504121d32973c3d907ba0ecc1618c49039e2d7a972c6d104b14b861218e86a5ab320c62a83a325aa1b0c3ef92e118060ad4826886910823e7c3dd85cb18d21ba490d8baea5c31b0c62a83a30e360f3c97083dd10d221047cf87bb0b9631a43748baf06f20dcc16981cf053e4b8e11a8258a5c31b0c1d182a905860af45af8baf0dd23f7c63481cf0b9631243dd92df87663f3296ec87107b14b5664187df18aa0e8c96a8baf057a0f74433886910da2114420880118e60de41b981ed065e4b6c60183b5046e486c05882530d9e09f414180cb0ce201b4035819f1f4e072a96dc71b0d4a0b4c3a652d598aa4b5496bcc03056a4134434881725ae31a404d92a314e14b662f78166a5af12f463952d58e360b3c11f83cf053e0a8c8da80a725aa2d7c89582c320ca0f742f285fd10ce2bcc7cc83b702cd4b5616786a50e994b4e40b9294a5a302b4967c10f02c14b3638e8e86a59702bc0b348b38746229447488f9070e22ca964c3c90735381e01b8e06a58f02c414152c5822a17bc0b252c383420b64944832aa58323e443883dca57f16cc25451ff8d9247fa95ec2c307b94aee1229082a573029c06552b78b9e488a95ac1a124dd4ace37f827ea563102c33152af9146173c4699222916b06a431c47618ec222d2956c2832557211443352a982b20c926aec2f51ab94a9e0d08232a54b0b3c0d7926f847e09b238ac7150e3218e277ac4d11de93c1601a8f048a0b1114282524d8cda49ba8f5c5bd23d539762278e5c9cc319ac7304d81808e3602848c3a9212144c62f7924c9c430e9c898442b805638820a2c0d70855033e0a180ce8103051404047e1828a1f8294fc2cb253d4a8e1d792849d1700ac74551d18b8e47428f4c3ad23d12b262a58ac8841319541044fb587463ed27b8cf710f3e1e8c7b2527d8cb649f23a9c31b0ea50d1e32e83469acb0fdc6b24e15807e385221fc067087d434601f90d0a543051c3e086eb0db616e42718638a53f0f3c38f81d31fbd0c2e1858252a47f170c1d3857d0c063fc491f529d83aa01541165167875e173c40b8f9f02aa459c7d5529b8b8e03a41d78154a533073c8625297873e0af41ea52958b9a055a947d28f0c720be47dc5293847e0f3c38d8fb925230bdc8ae528f83a61c647ef528d8bce170c301410982120592945c5ef02220592841c3c721054a261ca81a104d9457614f82a301064572885d10b064d4a1e1d19104a50b173c0ab52838fa6131465f528180be42e293fc3d1237549f601b826b037549ee24d84a10b7149e6102912a867f195c92b433d867e0e1419e470b8d661c2a3a9c0d30ea50d1e01e8346a4ef015c8234d979b2e07bc6ca52759c26389c0f88d989b2315fc2be85711a0135ee0a5814d1af5363610b83289b1336346c884591b113636222844d1b193fa6326802b1fd149ce015864d033949c602f90aea15700548554fe9a10a3fa40ce4d838de6026437a4d7b831a00dc0104d79806e49c26b5c0650aa935466a88d549ab300e42424d4f9ad6353c6ac4d758f320d9a6b5cd6b1af607c46ba4d6b83f207fc6b54d519b0607e46bc4d4f9aa207cc6a752718cb609ac0db50f7828e052487b50b38cfe1c82822cfa70339360622590a69acb052c0a6818f00ce00826adcd5b073236046b24d85805a027a6c0c147029243dc6c24d6584da16ae2db81470b560534051809d007212a26adc5b7029616ac0a68037208a356c6b290b3018e3602859c037028e05348594d5b806e051c0a68d5b1b0242ce133809c9ab701540648d5aa08b411425490b2a4df18f40fc8696a4db173c1d787baa4d73e6c1ec4e7f80ce39fa934c84310d9499e0a39265829205fa931c81f11f21eea930c1470292497e0c087d702fd49760a3814907d205fa848c0ed2121449e35a9126a4b719f43545259828e05240c0500fa01e1bd292bc6b5213d49563f5861a86ff17ac1bf5253876e0f62928d25108fa494c0f781fb1aa1494e6b581f51a9d494692881fd03ee35aa928cd7503de35ea927c47108de08b2926c11102c5492e03981d50461387634480671c39492636b86e10c71491e1fd83f70aad49167e687baa487216443546bb8d7616e2920c191031e0a7291fc5c3226148f608c811f004148ee2ad855f09ba163a91cc4dd0b06147a91bc245054548d61fa83f9095148ce3b787750c7148c626e8583245f10240ac900a8f0318a430e8780a45b122c241867b200948ae0488020a453170c91152278b86488c7f88602a44b10c424050138b6616bc2ac437f82ce096e809860284af096c1bf8256a43f0b4c90f52238756055a910c44508ba375a90fc1cf054142462e3876b033642447e2521d9dc216e290dc39f0556486a152c65f03750a8615283930541486e11b8258a43308c490bd213045148560e78362a42719540dd52118546082c153520f8ece1da467f41b59e5e06d475e520d908a09f2905c19504a5079634381e4a413)))) (q (q (ReplayFast.packedGroup 6 0x4d2e24f8091012e12942dc934b0042120427084e50b114d86079935f87364d761228020a6b7074405b82a09f6317841d18bb717ce4cd41d9840901fa0f6491c886717ea127c44b85ed022615c47d8532f89ae14da971d2e3073544ae930837722561f147e38edea2574c048324d598e92061c38d9261079e35641b586a5267203f42ee81850bfa41949a78075034e4cba6acd261079e3f6c38d93510e8a1b0c1d183dd10d221047cf87bb0f6e172c2e3875d13fa2f7489580fd1af20964195823505ea0bdc14f82a322ba149c8788d58a6a30b0c15e8b48a257345c4528beea22f0a7c99882a29dbf051c17a93468a170e8c10487df118e142c154934505be0dac352822122da0f544338869112e205c7cf8edf26a244ac204848b090a15842c18421254629ec5538ab30bda1e2c88b532ba46a09c499553519dbe0b7c1b582210d4a4d449a093598bc248d42d58fdb030a17f43e5935525620e6c9ab93530122092a9abc48f0922092a958c3951d0e4ac29aac6850f2a45c6242917109114d4e313862f0f963e3c3ce853f0a9a12229a8cedf0bc248d42d582df0d4a1c4c38b827126564d061e88184a6573f6c958839a9dbf0e8c15482df06d645b41ea8869102e4ce49a0932b153a4adc76f534185be085c11086a506d6051c07e85dd030a17f41e893410f964d3c997c03909164cbc9a6534f814242ec7e08174a69b48e424286850f394d060a387130e2e4d029a2c71b05a64d141bb512ba66a4adc895534ba0ca16e434287550a9a1e729a4c245054d4d160c382f5079e4d129a3c3cf0f2e1e442785345828e0e6c14481850bfa05d48a39064a4bb00e4245512ba50e2ab2278cfdb09e20e6a3e4c2e9072a0ce40de82a68a1708243ef88c72256142c352874d0d4a0dac38987170f921f1c92e81871fb64d0499c85e1246a4ac49a1c27107354ac618a831105f24ac431c53419fb617747e3827107360c4417c86630c714ca615a82bd1745142e285837705ea0f2c92e8185030e17f43e58fdb07361e143cc834d0f2249fc0449329017a1d3435f80110d164d042f085b9095210242745341a6120f7443587ef268222cc68e85710f594d065ee84bd17cd142e2858376a67f32940588c0aa2db0ed48b6450b8e2e1c4c17a83cb0e7e1f0c3e3818524ba4c5c93f839b023a04841259005000e023403b8489090a142c2c4512b8fbe4b6c895533d814e4cee93f82a1021606f419e4edf87462edc5ee83b326563b7a99cd335057a22cc1ee8d17266f21a47cf9286a66b0e8c5db8bef26670ecc7e69286a25708243ef88c722560612965c3b725954cc602f81e8a2571c6c1e781490bfa41948a38175016e44ac14f8191048e4ca41bb532d9f960f72995cf9f102e229494a8a62a6531e5c3c881870e9a1a7c31c895f1f8e25c416185e1116627f2991cb4916f24c8615e88b2918f231c66881870136449625e8cc6918f231c3a49124a2db0ecc60551258e7a061493086e90db217f41e887cb1fb61d14990927f201a0d348a3844103d606840c3822d00e64c8c3ca812b002e3f8c06c849322da4492991c1a1265a152c997879ca6431d1493083d11fb617f43e586e326564c841bb818703424c8c3439328a647068437186d926464cb499790ab0c72006c05e532f85f21d3c3c7832b01fa1622996c6e90dc61b64244848100ea0fd445c841f23ae03f42ee87550a414c8e1fb9322a6431e5c990532ba4c23f6c37186d91fbe02dc895928f030e05747e3500d879e4032994c22d264f01cc85b5323a3ae01843c79004a62b0be41cd48c7918e4c52331c40f0ef2198a93cc6210c3a1e72463c74b24f120c64638830a4f31d0c0c282d924f205242fe83d10f96451c0ba9313216e4c3c0308377090a1e643cb9321081e162298ad279262a1d3434f86a50d324c8a992c39b1fb6090c31c5323830a05242fe83d10f96451c0ba837726430bd43c8839b0482090c85580bca63f018c46a531d96f24a5452d53158f861f243e3931503094c6e1cd824101794c560a48fdb24f21bfc38b871326360dac0d0826d046a09040c38159013605749618493262a3f1c83e82b5076a413431c886710d21de44228f9f05064a1c0588d2aa63705241bb82f50736061c98b927f023a045c0ae809526333f1c85653179ace40ec1b347838f062e0a98ac3a3181630941d985cb07b221a440b8f9f25464a1c3dc8a69186a1d7407e92c2a4f30f3c38d82cf047e3f7c8da826d062249e47dc85b10f954c4e85b930f00c21222988cf9b07a94c3e02a90b6a61b00e420f530b802e04aa984c2c3056a2d52983c1850bfa1f2a7d3cfa7033d4c163aa8638a607015493f53018bfa061297fc48b0902016c80252fd80b2078a97dc09b030d4be6691809b156d4bde20484a8a5eb02bc2f88166a5e70b2415e8bf8a5e309b4977c31107354bae2fe83d10f954b9e0ac832aa5ab1c7c31c42099906315496a82090d861f7c9738baf057a22cc9758c03209a4bb6434884124354bae62a92c10e3609bc63487230d8631541d18443220a1eec3db8c790b22164c3b1840907ba219c44b87490e8a3c8c7968f2907fe1e943cf88751e4e23242c1861518fa12bc29952e78d860e8c3748c690b961eec47c887125ce300c974c2b520994b9e1e7871b059e4b9c7ef52d78f2218e2104cc5519064b541d187df0412) (ReplayFast.packedGroup 6 0x3e7c3dc87b7250e172c359864707fe21e436a53c1830a4f040a483cb05ea4d0a9e2c73f0e86419a9e0c1870f864dfe38b83cb05ea0d7c1b0806303ce0684954524b85ea0aa415a930913121a940d0924b064a2c3607980f90041185658687df0a16082430a8184a5cf2ccc6958cab1f6317c483d48c99f36058230acfb1030e1c6c15e88b3201a4bac2fe83cf277e1854169874b02920f74433886910da21ac42a8f9f1002203c94388c907360a240ba810b088248c45c4806f26fd48c6204919f090923263c282e9278201bc9188cab07662322918c2f705f2178407e840924624d3404b92e722954f065b28b8907660cec9188113171d4dfe09d81370ac2037c2408e150649232695c87c88c2b0f3c38d92eb04de1c8c9bf81ed0d4a4b6c36183a308860f747968f2910d2199c7cf92870f6e1d8c3d286971e4e22f445d8ff711920ffc30a8f23095e11b4792537f8f0a0e8c1ee886910d63e7c3f793c10e9a1b0c37087b70eba4dfc9ba868727870e5414f53c18d161a7c34c87a90eba4dfa9dfc7850292326c7c8933910d6177407e87ef269e0014208802d006e48e4916832d0ac21d743d54fb1a01a4efc0c38bb707661c6c1d183d910da20045f392eb0bfa0f3c7d88b4900de032c05384b1096605d47acc4411eb14036167900ca77f0aa48069351030e3ec65db83b30e360e8c1ec88691f3e4bac3c285fd02924b6c3618fb10f76172c5ee500d8e364bac2fe8149079e08fc7dc900d1fbe3f6c8da82f90d0e3bc435281a1251208cc37491d700ea3f1c0ae90b4961b1f7c2858b0d04114bde2ec92f6a77b0edc935928aa77700849dcc0f903620c929d7c44123ba4012586c185275e0af496093af0e364bac3cc87970f0a17f40a48fe505ea0e8c9da93b905a61d243a58b0d030e42fc19385891c2a4bfa586c7910f321e5c1e7875d0f723eac2dd8fc7161a4e2c76f92cd12324b5a586c40b0ef22c329dcc71b25d61e443cb85fd02920bd41e793b90eba061c2f0839b064e3f1c9c5865b0d3e1d329dcc71b07461edc3dc86c30b7648d43a681870d3e3b7a9dac2bd116634749d5857107ba21a443588170fde4adc3d593b715394ebe38d92eb0f221e643cb87851fca0bd45fa93b5275e2f74370869f08161d3497f82a90ac20f74434886b102e3e7c3f792a3250e1eac9dc8a62a76b0bd41d193b511e623dc3f7881d252a298c8f2c57123ca1eac9dccbef276f1d7485f53b58b960bd41d192870f722fbc3ae90bf030d3f9617a871b079e0b3c11f8fb9201a46d47f253b39f36059a9d8c4a5083d4ebe1e7896d12e22f749b9924927164b329d6c3b5076e2b9a9d5d2871a2d4ea61938329035e056c9d3cfc70c714e960568b3ca7472e8c9c78bb6a7431b2c795539f81fa061a9cec1eb11aa4e6e02f927ea7330684115823300e623529cbc2b5059230fa9cacd7111aa018c0ba5393822604e29c8c23507354e3e0df8f08a71b102c97f538b872a0e642785389872a0c9a9c3c0b500414e1605b817527070a8c150839510fe0ca29c0c0b703a20a9a9bfd11726fb0e549ba537b995e0444581537985f21d6a973c0b725cd4dde74791831b8d4dd61938329007606da9b9c96d12e218e29b8c81110dd28ce5198a370c714dbe3658bdca6db0bdc010534b8e3a1c7c1e781490bfa3f1c95852e782ea460c095806509094ac67dc8fdb05f218e26acc5cb0b8e345a586c58925fd142e10487df118e142c6ac8d5b198e2c3497382df0e921d2c1b58221030a16ac4e689d10bfa0f4497593552562061c2f0839b26ae12a42dc935308164c12973cd59161a2f1c6098d5b198e0ab497386c30dae1b843a2926324c22a1c0c28bc7182608dc1d689cd13a217f41e892eb25ae4dac645879526aa337403481130ae204ec406884104b14b9e6ac8b0d1ab6331c3a6869f0d4a1a640c2868b178e17f41e892eb0f0a4b9c54392b71032207c3f788f90f5a1ea488185610eba335c995c5d908124afc28e52e78b5617849b5862f1d0e3e4c1ca8e1508121dec9734b0d978e304c6ad8cc7055a08dc1d686ff0e261c5c66880b123ee2c340a483d10e7a1cfc3a1932b150e4adc40a881b108a200442182810196094c0de8069032a07c41168b6ca657178499551f7a0f20ef48fb534584fa0cc40b04d59a68a1c6c5e389cd13a23564361912b0dae1b843a29263150e061493085fd25d64b5c9a5935b06ed498e1d685cf24c64ada9a5c5e1269544ae6638d5b897a33426acc71b178e0eb44e689d11ab2331c96d874d0d3e1a646ad8a870b9e4adc40f88f90f7244143ae8cd70bb210242548f9306ee16cc31c82f525ae1d6a6adc9d106ee3b7c97581849ab31c6c1e786d11ab64b6c3a68b6d0d320aec47482352146445a285c2090fbe231c2858d5926521b0c1d1912b0dae1b8439e874507ba219c43488971f3e1eec3db85bb0b22164c2e3875d030e49840c285fd07a24bac7e38fdb0f0a4dac96b879526aa0ddc03a807326da102407e852509c248aa9b6ccab1a7a044c2b88536a60f0f2c983536b8bc23f6c7e3863905f21d549b4c39b26ae16e2895cd5926521b0c1d183dd10d221047cf87bb0b96309490d8bdc9ab335643a4874522554d9e6bc832aa2571c6c370912b030d4d963ae832aa6c7203c09d52d78f2e4b5a895d261079e17847ed912b06d606142fe8fc726b6)) (q (ReplayFast.packedGroup 6 0x10cc2ad53c790da0f52948c391072a4a429e2c19506594ebe0c9936ca74b2e4c8ff8b78a7331eec46992a2a70f042c1b05383902e4a8a121c24307354d160a08f99108a4d1442f537f8bc217749d5536b967a233c56d53538f6221041c782e923b14d3e3458230a6871b2c11b8254a64f4e9461f5313949e02b4534524b90d20f6a918c1bf1c5147e61cd8325035a42b28ecd20b0649185642a8845037e1852877c05504514036174885e9fcb0ef40b34e439f3e1eea6b1c0b119a1143e0a582f71f7112b62e783af24560552104c0b7270d02060ae850b041212b4040850f0309356e3cc83608a1f2f1c28785fd0e3641943c887990f2e1e141e582f5075a27344e88cd1275e12f4663900d1396390c66b8d6302e9143e0a483cb05ea4d0c6ad8cc702920f2c17a89cd13a24bac3cb87912492061c2f0839b26ae492a040c15d0412142c2568185178e0eb404085fd0e3641943c289cb19ae0f4466884bd198e143c0538175030e11042f080fd081248e46b186a505a612041508ac92705358e80f92310e960a824e5c7650af243ba287cbc70bfa020438d8cd1097a331c83289cd13a23f94169935b13964b6c05a81870dc220dc6b182f701e60374194850f09c21dea806d24925b53f9638d89cb1c872db403782bb07a2052405b80b5030e390c8a58dc69c8727344e882890736356c17b8cc71ac7025c0104081978e304c64583b9046e0ab41e88149075a1ec466880b10102272c37f8283108e358c1c782e92685272e1e885fd02ea334497584411c8612bc71e4081978e304c6ad8cc707a217f44e589cf191633440408a87106e0ab40588fe5077208dc1d687b1201a1bfc9ca8283108e1d0c6be8e8f1e120cc41c7500d87a217f441b86a525d64e748068d7d0e9a3a3c784822b0d860cc40ca91f8a01b1a942f083d10bfa05243a4900d073602249ab824b017a01549a9500d87a217f4975939d072a3a1c8069327045d40362f083d10bfa05240d4934f26d53f966098c8b16da0b7c0df87059c56481478444ad895a06147f28c1319a202c417a83cb02920e6c0c38243139a2744806870526fd403617a83cb02920e6c12189cd13a24bac382c79923b24b5c66e869f035e198c2b88589262638fa256c4ad201a0612256c1850e0a12b2787d19f02e91c161e885fd0d4a0b649cc44ad9916304c66880b107a217f45b681bf00de3c3c9ca8e29261e36f2040c0b1077208dc15683ad0f6204fc95b88151036211442f8801108609f414182f105e6032c12c82530ce2070438284ad0d9e008c04091daa5b302b41de92d8a76b017c05e522b91a63eaa787c0b107a217f4975939d1c523c5c2578f0f00c242da4c4c843103518568b1838d04f909762578d0e82bb05740c24249812a00820aec1870412142c3ef861504ba05741e885fd02922624975922b0736092431387950496003c00b8089275109261e881490412142c3ef861504ba05744c4922b073617f4975939d266a3f6c9e2879d276a0b7c3a4874b04d217f40a48fc707a21afc12485b926a6139403a807300414ed60a493c526524ed478453c58c4218bc3a7936b217e4ce29dac149073608d41d187b122da4ca41ea88671afa217c796933510d23e7c3ce93b5250e09ec715883701123a3c12583310d7e410c655522b87a217f4975939d0f0a052499a8fc707464ca48b683d510ce21547ed87b105d20bdc91586990f2a4efc13c82df269e08bc03a8073004204ac041927ea69f0f442fe81490432069c9aa934ea77f30ec87e8c0aa4570bdc17c839505d2052499a8fc707464ca48b683d510ce3f6c3d8879d276a09e416f87490e964efc31c81a90cc608bc99c807500e648aa9dfd33507464ca48b683d510d23e7c74386c126724efc2d980fd0b06172c29093c18eba1ee213ccf2d1afa3c2413c885ea76b4cd41d1932922da0f544348f9f17464a1c9908c35277e03f49a6c4092471262699a932907a217f40a4871313120e6c125800f002e02240468175025616e42a2855127894cd62f085dd2671262638b871307464ca48b683d510ce0f440a48fdb0f620ba417c87430f861cf439f8f291afa3cc442f88b913123cac75e8663049e4cd24c4c65f0f3e3cba45cd3730c7208dc4c4415d830e0f440a4815d0a7f0e6c13092a882bb0e8c8b685fd07a20ba49da92eb0f0a0f64433885505ee0be41ca81491fb6057404d8095011e05647e3802127820cec085927f00c201549a6861d0c3e06bc3ce8493065a16e445c853f09054f0665284bd19354d361e881491fb617f47e3802125d620dc03080552782189c34c8795092616e4274934d0a0212229e0d16d07460f644348f9f0f3a475c85586c10b66155c2c193ab0ef6107c2e592c3065a1eec9848267092e3c8a9dac2f9072a0f440a48fdb0bfa1c4c38b87430e7a09b40d7815d274d4ea60958174a41b057404d921ca3cb0ed48268237241a219a12ed3c1030a4bac3c887990f2e1e142fe83cb05ea09740c3932902923f6c1cd91e527524d5c2f08fc72492492a9d4c8b3276a309447c8871209947965d18bf5209a46748f2524b8952056420584090dab1dec194425da5d61e443cc87970bfa05241e582f51fb60e6c1208243030e492c9d4875d11721b543a5825d25fe145419246d5849a1c8c22186d490f302f493f46d587463cb41ee8f2310d2) (q (ReplayFast.packedGroup 6 0x1c1229fc279236e0bd49cd8279236e018c1ad81e70d064baa13cd10927c614fc0d08229045614640c08149171e247448c8a6904f20bd41af9193048619e43a786510c712e3e0d083af171e464c192875d01be3eac4698fb6971f173c1d792890d864e6228cc1a1255200b40c982f72512193c3a2809b011e1bcc3188627004201cc35343df80ae049213cd1090a7e0684114802d02ee09e4981814922120f7c98d927e87bf05240c982f7251217f493f8055010642d401084a71f8d09e60a49109034208a4016822b0216015c0b5816f00f211dc35186a508fa1a747ed827923260c9412180a50ee2146213cc1a1045201a49f182e9251244a497582790f0a0adc6598ab707724a8ca19833a84f31ec41ef80b1194a2a9c1dc83af254609e440a43df9c4e38bc1ef8e131c5a4a9455b453fa7c62e3c17a835d22262d54a09853f0301504e08582f502ee04845348c3b00de459c4069284a2272e3c884911303024fd617a853ea3f3366413d8dd0a2270bd41ae8149022e04749fa911305660bd46e38f0903e20e6c1308ebca2270bd44af839b23f200d48564b8fa2124f8ca09943b222650e45c79429271e2b2ca20c10f1c562364747543fa11a1aa4a1ec6790f952e3e5c7943ba86e2d5416387d5187d2e3e5c79113a8622d525c7d11302ee05ac5c7943996ca50c60378dc6971f4e3c52d8dc71d1e04bc0998071022647547938b7528622e3aa09d10927da452c02b80552872302c573810f282550e6a1c82b316ca1e0c565810f1c1550e6a148e2aa86f0adc15987d5172550a63c180ad271e2c0a9f6d14b267f015c98151139c564cfc058938f17054426a14910906d20dac17291130e9605741b5836916da01bc9f193ed19ba231c2b88cbd221a1a546fa5113a21250a41b4836b05ca4f8c181808100f94426a149113221150d60d78651064d47561d78fb7103e47529d2c4e90b710f7e95183df019514663bd86390a323f1a98ec3af029e4c7446993a4a867215440a54318b062e22a14c3eb285206129fac05727ea01daa14c15d22262744a1491b705ea50c49cdc3610d0e4e6c0f3543185ea50be08e942d822e50b40c353f5835a4fd2a14c15d222605241729429182550b60a4942b215a0e6aa15c1ad01f20c92276c05509d950a60ae8b6d00de4f8c181808100fa509c64582f5221d509e0df8dbca82b0254a0a5425898a3342a11c07119794fc69f8942180ae04aa889c2d72225507e9308fbca21706bc885440580ae1012a0ec0090255506e0ee829ea8330a8c14e8683282f01640f4541582b2023c9b683248493023c12454139c16031c74754119e7e3cec3928f3ca81f003c04f53e382ba4f8a9fcc5891e4d4f964d886d9251d42e6119822b00b242e29f1cce30faa4b0e9f18d4ca39304748e452a58c9a00ac77a415d87a60572949c3cf27c905760ae87de9ab343ac8c149b5879a3ee24d8c6e3254905760ae8a3d14724b0c1678187028e0254949415da5860b3ca0793f9030e08fc04a81a104da051c181815d227626c41d983a31f9a35624d8c2cf136a26c49494d5984da1b0c6ac87b70bba03f43ae85250a4613742c6540fa586061c0a3940e9ab309b404d86c31ab21eeaa07c2cf047e3ef40c2940d879a1c6c9eb9116a81702c469c540982420d829fdc06900e208b43528d06a5874b0c0c3809b1a4a12f469c53ab872a0c92961c30302ba4fec0c392c306d6068417a832501be0e8c9d588f311f2203c43892e9183201c42bf813ca7570dac0d082f5064a03f48c9875d0f72172c2e3809b1a2d4b0e181815d22da4fec1d1818707b221a44358f9f101e4eac15a8c1900e215fc09e80df01364b0c2e58c24a757061c9fd916d07460f644348f9f10d6203c43688012756177404d80fd030a023c04a92c30b9633ac03881470196029c1e885fd24fe3f6c7e3810b247a364409d53aba80a026c26493aaa5871eec3dc86c30eba4b0aa02d28719f5500e9438d2aa7f74c241ee88691f3e0c0c0ae807d28064fec984818700de5014a0483cb0bf21e6434a93ed0f961cfc6e754098b1a501e34a857f1bea1d2c6e6540585ea0e8c0a383cb250e0e6c67d809b01fa33ac13085cb27820caaa01d30916aa0ed4181815d16ea01c41d183d50afe21b443594019002203c09d810b030a4ffe95c927e83cb079480081e300c6156a9fdc30302ba4c249fd837700fa371c9fec06f00e22dd29fdc377060605740c2807d030e4fec037874b1bb646dc6de81f304ce36ba9fdcb750992026c5bc53f9878e08fc0d0836b039e09b47ef873b04554fde1d983d8a7eb00bc19253f38bfa0f449ca53f185ee034419253d3a7a632d29f7c3a30f714fb63a185f927d71e643e553df9e563af412793dea7d3219c1ee453f828e14fa9f3c71f20c94f9638f871d25614f8e2628d38a497486c1cf884124954be686092f927c312f469b53df9afe35f48068324a5db4bb494b53459f3202b49a2859d02cd4f768be9294a7b7069c19253d9879e0e5417c93d7222e1c7431c92330dd61f029ebc3cf0e3e0a7c9cec68725d54e569ce939525d546de1e885fd236e4e7497552c79f324bd27acd2eb0196029c25984b11eb249fa955cbfb258e4aac94b53d587424a52963cc4117f634e411b92c6a7a72e540df8c40a7a31e1497553cf9f324f361db92f4a79732cc9578a7aa793) (ReplayFast.packedGroup 6 0x3f485f832d05f222d253dc39b046a29ea8edcb3f1a9a08dc05687031a7141ae32b8fe094f71c0c5f34989864e196c9ba495f875a441240dc6d104ad1ffe0378b948ec74d5c1cd46e5a0d6032a0e0c5df03810b8615a82ad178d0386070818683831b943e040e18fa203820c4d391131103860c380e11572057453183ad14d208dc15687ff0faa2adc36583c5031205242fe88e9153a070417a832706520e6c0ca93572686210c47a87bb220a16ec5569369041a1374559857107d63c9a0e0c0e114d205745318ab90faa06242fe83c5156e29ec9ca81c107d60ee436587b1075a08dc1568d7d1c563c240b58e8f06623c1a0e0c3b90f620eb411b82ad07d635f4784827b03823cb442f87c306663cc20e0c83f119d062607087d5156e29a40ae8a63046e0ab4527931323ed03961e9818681c3061c09f87ff02ba4f2c3ea931b01c22fec1d5823713124e3c17482f5278a32d2070c15d27961f5498d87ff01c208dc40d82f5131103863ff815d01c20bd41df8327065200ec9fa818081c305743ea93cb12be50240c092a327e60ba40ae83b912d625bc1d787b1263604fc1818815103e217c47c823b047a3eac3b1875f01c20c5c17081ed07d63c2475e81c324aa0622070d40f01ca03840e083eb1e1107060e181c123b5503e1f58e64a8130ee43ff815d064e0ca48b3803b10464b4456d83c527eb05241cd808501394f161dc885f07d635fa9c7c3ab102a20fc0a893c504a526261d583270652065406f8988a36f01bc09e500d846e094a40dc2370756057498d813f0f624adc40a881b1086094c467819519660c9c1dc900c85c32edc98d82e1236e4e3c5a44989931205429e2c0df27894f9602a8076a79705743ea93caa7c717ec0ba53cb98822e8c9578c3e8fff1ffc0c3539b9f663eaa3ffc7d10ffd47a617a94088fff1f543ff87d523d24b0a9ccc5d9095147a63ea91e926c705745fc84c517cd4d2e0898faea68301c45e851d581d247528f4c75d2631435e1d690d723d14c762fd812102e947de55387038e0647da98dc2b7055a2fe298cd22b256d26264c4825292bf4f2c5db4263903e098a0aec95f0136057297cc5791a8105760ae92f912bd4c262fe8fc6a5f3053c97c53038cee50f20aec7cd02b9257e4af8186a5530fec1fa8524a54b3f2c1ec41098bde0422902c23f059609b2854d0a902793ede2e48fb69e1b452c016940e971f2e3c7628f0d1b9d2e3e5c781f903fe3aaa889c16f023a045c98c5109901e04f23f9c7f311c940762e483a11f6f03a40aa4ef180aa016414e4e19872a0c641364e0da71e322a6b1c1f91e5135469848b6d0566304a5c7cdad03e636ea4afc7d102b91e0e8aa802f0022040a382c5fb023e05d228cc3af25290cfe10081f51e2509269b1882482bb05741e29340837f0ebc7db415d82ba06fc19f87830a3227444e6818502921c147dc81d10492061a463d01f25d51e0e19f81bf0a323f7c38d87de8a330cfc0df82cf0fbd0cfe1f48519031e06fc166823f0f060cfc0d081d104da0604a0a809b0c4618c43ea86f2867f1e0c0df8181028e3ef40df878303020b3428c833f0d06077c857906e867f051c11f81e9222e00549498621035e09b419f86048f0706fc1668519031e08fc9f1814902ee1e0c0d08b8f04da24749f287ff956e13145534783837e0b3428c8705829208fc9eb8fbd1de24cc4382451987d21e0c0df82cd0ffe0684114822b0a3206023ffc1bf059a1e0c3ea81bf1fbe08fc14e90af002a4f8c38e871f0ffe051c94981af04da195c30247ff847e0a7402e87fd00aa00547ef87ff118e42346a892b0918f001400781af04da1bbc04f47ff95962d9452d8b8307764bd49c188228f0706fc1668fdf047e1e0c1b781a1045609b439f864f0d6a1bcc253934a8f070fa40df823f059a0a740b587830ffb0bd41ae4783837e0b3411f829d016e452c0b5817702923f7c9f1940d0ffa1e0c3e1806f1bc6369419a8dbc8ffb08fc4af8a5b25264c740d786ef04d91e0e65284c51965198e038857f027506fe0ae8663037e4f8c3ef88c7030e32f404d84c9198d092617b82488cc70fa40df453f875e173c9cc4279a4564a8a131c8f90335078e131839a837f44240ae81e313a227340df853f0cc6075413c81868cc7078c0c293f3037d14fe29f81850cc6017c382c06324fd198e17a89d103ce1a1ca1683608a7f304c5b682b3240a358c71541bf82ba078c0df8c8b030a0bd41ae89d1285d06fe0ae81e3182644240df81a1045206140ae89cd13a2061c13c805500e6016c02b8175197a17ec6688cdd0162108c0898e0c84f30684a0a41bf82ba078c609910916da06fc1598f0883c744249f1827903c606845c7853f0cc60bd419281590301198e0d0818125520684331823303024a243a2809b25f1198e0d0818f00b240743159415030114fe9f1910903c62e3c0d08279031e05240bb891d14d24fcc17a81d72326090c192853f046650d431c874f0ee2446c1b0453f971e05dc0c781a105ea464c0eb81d5037a01a410a802d00f214fc3828e2b01622a9a29fc14905ea090c0bb891d014e05ac1b0874f0c72195c331826d155a08d429f8705856e1f5455b453f81961ff43ff88451f3e09f41bd910483c714fc8848279030238649fa81bd03c6018c3828b5518162b9c037810f1b491c16a1b94310f06))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c5fc82f9062201c41168bd10d464c0c9b984cd0db62f7239cc27b00d203840a18257038606140a383d102ba0b8427983dd10d61fbc1bb93f30f9a0b8c2fe875d063e0c54116839b0d1609c43e587850f5109ee070814304ae070c0c2814707a2057417084f307ba21ac407886d0fe22004433885505e60ed43e685fd0bc6032c053927f02161d7c3e086c3119a4bb41cd8bb717f20ba409d833b066e1e8c13d87388ebf1dbc18a839b010a09c412587cb0c4e1afc834879c89e7050c0e187cd284a3382198c5791a790bce0a187cd2555070e1f480e0828703840ae825709e605dc170814306d60bcc5fd8c4119c62e541da839f00de0f54436880103850bce0ae825709e605dc070814306d60b7c1e482f505c20c0c285807d27fa0bc498e8799262e4c1a178d10d1b2237320a1c15d04ae13cc0bb82e102862fec671839f22da0f54436886b1002203c1788d0700e20bca178c0e102ba0b845fd8c41046e338c1cf916d07aa21a4420920b06ee4fcc1e882f100d20cc417182230e861d2469c93590c2312f46924331a7f61f7a178c15d05c2338c5fd839f07aa21b44008c410387502c065414381c2095c279817706ee07b40ae82e10606142c99493cb046e0eb4308916d07aa4cd4433886910d621047cf87ef02860b8c39182f100e201b464889e713ca486c12986c70d9e067c416882f117a1d0c9758cf50f0a02c48f2924d03861ea43af87e285e3057417093cb075a0f54435880f10da200417882f38afe4e52178ccf50162032a0a1c7f702ee0b8411b916d075a4b943d8837703da4fcc0a3814f06060cc4038806d192250144f389e5250e03f490d82530d8e1b3c0cf88330fd6202417980f102860bc442f4331a2da1ec49f983d10bfa36ec6a9885f05d20cc464d8c91250e4da42bf8cab09ba44346e6433186660cc46e98da30f8605ac8fc47f7805a13d2308c4f304ae05dc07083030a164fd227ad33f00f10bce7318d690386217c179861a89e713cc07042578c2203820cdd31914b5038698d815d03361f34171934507a20b84070814704ae0bd4302839b046a0c642c484f51e4e1fdc1cf83dd10d222e41da9352917315c461d47f78ae233723f9cce119ae15e4a0844f59f4a2fba18cc3d10242356a12bc0e1268a051c0cd83d11fb64c6c0ae87cd05c617f417085e327e64d3c18c87c10d86095c1cf916d264e219c4348d7d1afe480442a884123ee0ba417c838f046e30fc2668c250dd61b6c45c93031e521e7c7988795277d095e2f187c10d864fcc1708c13191638341dc8b6d09ea03f4302832d27620ba40ca8cdd04ae1e2c08987f7107d13d62f187c105c213d466b431982ba03840cd931b05c21f34171934527e64d3c1e881470eba1fcc1cf916d264e21a49009353046a093c1cd83191d791fce0cd87770eba0574070931b05c21f34171934527e64d3c0a383d11fb6178c2fe8fc719c2322c66b85791e12480479386cd0b12331c0ac8091012e399491e927f1d1e029c19a812f0f561fcc065534f8bc62e8c5e38bb727460ed41ee8f091692219c4358855101e1fbc9a787c126d603f430282e927622fd487ec78b21f94ec626e85250a42160c89d536b97de13d67978159065a399401b81a909ea4ec4791534f8eba1ddc9b58bef066a15e409d87af00d24d3a9e2c4e50b714ede07c93daa6a735fc4208d7d26a60e3a9b5c75d0eee1eac2bc8beea68b4c6c0c25327873e0f6a98dc7d1033518163bb90be833718140cd87dea3b706f49594f07904a29ee40781388337057430293c5263603840bb819b23b62fea0cdc0e102ee0f140ae8605278a4c6c53d8237075a4c9c365934503360ee458182f51e0e23d442191d89e0f44143db93b71665066e783819b16653c1e1d687b126d6210c47a87bb0f6e16643ae8f0705d242fa9a2c6cb075a08dc3d88147028202b41de934511da23d442f884326a70ba48ec534582820eb43d887bb0f6e16443ae8167104621041c782e923ed4c9e1d693c5046e1ec40ae86052636038459e932702820ef49a2883f11da44146a080fd23b24d4c17a882325a232ca9a2c3bd02823e649a2885f25b2058465982e927be351a53dc0e107d605dc1e2815d0c0a4f1498d814717f22b6c05693d305ea29ea9efc10b1ab54f4ea208bb6a78b1814955cc3f098a30ba0cdc5c70eca066a302c7d5278a500c3de83b502ba0b845fd839f07b6219c0c2886b0fde21b440088691082211411b80e11a724aac05886ff04fa4bac0de87850c0a350c07e91d904b2094c7ac82f50d86065403493d327be1d2c117460582ba2fec2bc87ab0eba1812a01d3c502ba1f5417080e1060602043ea93cb046e0eb43d8940301fa4fd482683b510ce21a44208f9f23b2094c174819510be16649e0832ca8074fd4826940190d23e7ca0284bf28054fd665e84bf19a14f2e0ae8bc717a24134436886b00e215fca0053c582ba1f5417083031882304c040818518320f74038857f10da21ac400880f272b04ec08593fea7231d7406f8fc493f327e44fe8020a71f051c7e385e113f94d0e9898eff0649206e45290d510354ca661784bf18314c4e192865f065118164208253032a1812964c065025547660ac91d883370eb412c90d5033547261e491c8a4ab0bd496442e1a6520b846094703846e1c0a8fbc3270736065411a8254916b) (ReplayFast.packedGroup 6 0x51c070871b1fb60e6c12281850bfa1c2c19480f901e6056c7e38209004249fc03182a08e17038438d92eb0bfa051c1cd82451fb60c0c040815d0e9e1c2c311861d26261e7407c80f3247a08240ba470b8e9e17f40a3877b0bba20fc3fb8fc709e24c0c343823082872f1c0a193511b8d1996106889b01c108360c4814701c205740bb83c1041a0bd43af8bfb0cca3534160839b0e1620863e18d528e17051c17a839b048a2cfc39c8d3901761c2a332c6650ebf03840c483c1028e083417a912302ba1d7c85f8329064e03e4079818d0faa0e6c12288210042076c8f887389043188c4b88a3714421bd416086cb0eca3d2a3afc20d05ea03841e08189028e374c3ae820d05ea03841e0818902ee051c0ae87d5073608d43af89711cc628da3afc14705ea0e6c12282350fe21ce405d82a1039e1d7c41088e90f7a025c8608d2290432b6c3858be68fe306440c7829e8f7b051c9b081b68e73076c8ee805d054108360ae820d17f6062465a8177167e19946a682c1021e3a3c69c88370e1702bc715466587a61ef2106c0e1078206240bb814702ba1f547ed866526c60eb4106871d0e3e1f0c39c8a3719662cf43858d37021e22d4057875f1c5620dc747473985821ce2106c66501c20f040c481471fb608342ee80fd217e20cc9549290841b06243ea80e1078219949b18177041a0e54151829f00be406c3f88cb319560b043b28f2e8fe30eb438582c11e5e3a3c3b2810f166508360c4814702ee03841e087d50cca4d8c7ed815d22460ca4193815b041a06a437a88f50bf241947e39008841b051c1d6815d0ebe0834385466581c20f040c481470faa3f6c0bb815d0cca1c743e3871f26c61fc42ee87790ee24e9a3f8c3ad0aba3834385ccb3167a350469b910510423ec2332c0e1078206240bb8665072a20b2332c8cd075a1d7407083c10312051c3ea8fdb0f6205dc137815d22460e6c11a824510861fc437a8caf0ee2398c5188a35167a28cc0a0866503a60a84053883719660eec08781611d423a7c411870b0d8e1b3c1c78edd1195398e1d682c10d96233c86a87b6995f1dec47a874f160717e43e547f18c461fc247ac12911ea2c0c6598caf05821b2c0888e9691eb162447a8e0d85824e8247acb3d25f2043c74e48438ebe23a441f855d1e561b2c6598b3d1726348c087806f012e4dda41fc0fd26851fc69db93130cbe03cc3f88020905b0a8c938829e901307fc6e347f183a243bc15041b7864a4c4c0db451580aa42ba106c6cb075a47dc41f88431f3223d43dd85c725cd066e0e982a08313061c3f880e102ba0f04466820d05ea06040a488091572145441681890eba066c0e791f0905b07b4416451581c20f0410682f5030205244048ab9147a23343f881891c1a353418c92eb1a924d1c2b893130cae194428a94109c1b2024070820d05ea06040ae87f11ad220b2404c1810292083417a80e1078220246e9c7c30736354e14b835e90131f540c08149041a0bd446680e107821fc42fe831925d62024194832703124e1401d891d156e2acc6a993470d9615c42c4865b1e79202617a80e10eba202498c86cb123a2acc9a385712626195c28a8f3c94b70a54862420d8faa0834961482d8ffe070c6e3420d8faa06040a488cd01c20f043f8815d0bfa20b438e871f0f86296c1068ab70e731b2c7958f2f1e623f843cf864f1e5108367ed815d01c24c6493192af03121d943688a3705f2350469187390c72437c79881a9013a1e841968491041a3c9a52dc75d10121b2c8358f2a905b03841e081491fb617f40ae83ad25d61e14706882d123a2adc36589cb1ba6296a416c0e1078205247ed815d26324abc3b28a371a8220b439c4e0d82ba03843ae874f10121b2c79586f91ffe195c2ec86f50c4e123c821879c9ba720b45564dbb89ba160c2ec84090a39296e55b8a5b0d263cac794864f0d5235fe31386f48e7320cc39c4d7d823a045c010482da1be05241e0935b105a354a6b0c4f300c60a723f8c18701c205743f882f50faa1d7c94c8d610582202451b875d06520c9c01d80a524b206048e48d529ac30f0417a81cf06be4a644b887c30f221e5c3cc829f05424e2c0b581a9262635841144d69a53205ac90f4d5b872a0be49eb92cd0c71354e1e08fdb06520e6c07b935c919b1f549b148b99ee23da2416c39505ee082415147f181c20f040ae80a30faa1d7c41687f10eba20cc867809d24820a8c007801700360534043871d0f8e1c7c98a863911720b046a68ab70eca498c6a086c30bb2104c25448b997f61d945f781810bb249fc2dc84dd02551fc63f882c1101120ce01a8037065920b61ca8245013a00d49ed48099a9a4c6455b47f197f609e4531419b83362e523afc75f16920b045c9475f85760b1c5fc44f389e60a8a39cd0cf013a003c122923709e70a74188c68303d10bce2ec904284f71ffc28593fc84af022476741c3a29600b4007809c828701bc5a440e18286070c0c283d104ae051c13d82f5073608d4070836b02ba1f3417185fd05e6178c17088cd010a09c43e0824b0f960c7c3bb876f0eea1afc1a5834d0f32453c2dc927f0b1213a405387f300220ed41ee914b10ce2e3c4228b4917260a0c393924a84f703840a18257038606140a383d102ba13cc17983b506ee4fcc3e682e30bfa178c13d80690e721f0436188cd25da)) (q (ReplayFast.packedGroup 6 0x3f6c1cd8e0d06560ca412280970dd6129424f8b39043a087c2dc87f30e3e1f0c56490b10b124bfc28547f3a5d61d543ce93550a15083e6e88dd31ad202040708d53030a05743f98147079a3f6c3b787750bc617f47e38ac90eee083c6574ac98e3a4b52107c2f7072a083c385c70b11e9083e1e6938125d6051c2fe8fc724fe0a9c7e08441041e2b2401080391ab532be2fe8fc7079a0e6c278824505160a2498192eb24fe1e5434285891f7e32bc24e8d5b8902142a657c8e9283a02823f9cd69028e02042f18d53030a17f47e387bf0eea1dbc3bb80e1079a3f6c3f987751ab623d23f9cd69028e02042f18d53030a17f47e3815d195e374c07083cd09e21c7c0e9930325d60a843ca8685014e16243f983dd10da200406580690912142a706c14702b20e6c1958245034e02826e9cd69010203846a981850bc6383417a8e8b1ba61f02745c1470bc617f47e383cd05ea448c7ed877524663b7c38f92ea9c1b354c0ae8dd11ad20204070818506ee051c2f185fd1f8e0b9c1e68fdb12da4f6447a4dd382b24d9a46fc3dd0f0a237c4354dd18f9a02026ccc39f04b135a60c38d538fa20202519c005020526264c487c0814b02940db496d82b24d0a47ad0c127c2348a474c00f000a0282419c7770bb61f023ffc41501fe402a285c50b1a6e134467a450b898a20ca19cc4431d150bc62bf857919f509ee349850b2209050e31486a8810303840ae814305e20bd41e387ff029209ec19c8080919b4bac1a6927e8103038417882f5078e1ffc0a4827b0102061c8918a3d1472050c466903507361ff41af8245022e4eec96b408181c20bc41e382f5028605743ff814904f6020419cc36b05ce17f438d839b25d60a241a681748103038413d81430672020233fc62b0cfe4d24010408184f6050c17882f5030e0aa40ae830305ce20fc474808128020f723ffc27b0309142e2bc876521b112ce3688d2285e3050c070827b030a0bc425983390ffd12ce1548ce302ba2fec1cf8cb507660f54436880101c24b0c15482d306ee34e438d8f5885e309ec0a182f109661f7a25ac5930a6d12ce070830305a602049fe42f181c209ec0a182f106730b4c3ef42f181c209ec0c283cd030e49640a182a902ba0c0c1738377096a0f74435880f0e3617f40408fdb0e9601f46b48ddb1bbe22cc9c7850b012e0bc40488175247a042c19c84b28a174c8c34a8cea896b0ddc0ae82e706062db4040874b00fa32f434a8dda896734c467a856f02750bc61e6828905e10ce60b591830966366a178c3390735093e12787b684f70fac0a1425d8caa194419641438606050c12e836906d609ec0ae814304ba0da41b5896d030a038418187df0e364bac1a587990542029c178850b19c60f74436880101950bc603e82f084bb050c070815d11ea061c0c29259079a0ddc25a8a3317f632d467182bd07660e7c94b886710d2215442087df0e3634e46a9825d073608d414a920b27f5354e9758785267528ce25a814311ea0ddc0708185079a061c92c815d06061f7c38d8fdb0bfa4d6c285942314660f744348f9f268222cc9bf938f00e2501467580fd012e0244948802109c216e406e849d247a44348054a33a8460af49a044b591ea061407087df0e364bac3c28d53096a32d46718f9110ce21b442a8801267a032a25acd5311ea061407087df0e364bac2fe83cd030e49647ed81430606142c9fa83dd10da20046b488b3271e1fdc6e88a33257249fc6cc8441096a372a519cd0f19ea0bc42bf8a330a9637326b4c15d1ad1354e47a815d1aa6057447a81430606142c9fa82bd1ad32f9c25f8bd09aa72fec15e8ce2995f4bcc5e382c119c12ce691e8a33879a17ec0ba80b7016a025c19c802101e6481a4b6d3511137226c5e348f587d2050a45ac113021e2ce23dec62f0c4e1e72106c80f104906262c184dd02b71024805414381c205740c48147041a050c17a83c7116a056c0c28319073635242b887df10423c9c6b4883f0b11056e0c4820d028622d407083c705ea051c0ae818502b61d742fe839b046a1ef44b890d7271d1ef60c287df078e23d40a382f5119a1c6c6b492eb268e4ee43de415b91ea0bd446683c7028e0ca407c80f302b64d7c3119375253205bc7e348f5878e063c920816b0ff923a60c282f506320384181871b010235a42c68cbd284601f4a038b6c919b04748ee48b585ea03840ae88cd057a4d440c2897112da4a649db88b4919b0bd45e389d1139a0aec5b69299276e061445ad1c902d6045c95d8020906712fc682470b82e60ce20a1c143041a1f7a332c6570de9050e332820d0312038438583950286061469c825d0c231c6c151425d81c205cc19c861082871c2c17b82f9072a1c8c332820d031203840ae8303030a1c6c2fe940d27ae46d404092eb05460a7c81087850f3a02d40b581bd067209743ae814310660af499c88b321be27e2419ccd1097a3fea12ec0e106720ba40ae825d10650ce617b8193092a025c9c7820884bb4ce426e85570ac20ce415e88b31e5a09747924339976e0ecc19c87ab10bb2174473489b85762db2421c1b10659050e17b819312e2082407c832d034e00c40a1483385ee064c4e88cd10412025c892475f8d0e1e72385c665041a06240a3815d0e162fec65a8ce307660e7c15e9297073621a411a884123b11c2e332820d0312) (q (ReplayFast.packedGroup 6 0x1dce37587730f8150761ce83d8a82b179c2b48602a3bf47443b591de9eb30db47ac5381879a4e029f4c3a127d14b3612392cca543178c950515d8fe24572185c3a50615504e58693af06555026208902300414f0e1d09408a403052c9004db59b6a4f0a885c6512215503e6f3845b1be9387e1938e1f0649502e1d687b8a7d30eac9f45409a54a055aa03c3b72515501617c87710eb5422e1db908a9fcb02b47f25403801e001404e53dd8a42147c3bc803908354c36252930c9b3b031c0648d9ca7b34f7479344498896379c2248df49b834f646fa81f71b8150062d985a90a414ff617c90b0a7bf06349ef53fb8bc61f029fac48507ea102c31c53eb872a0bd488b53e9875e2f2a9f0d0010461495600482f701ee06da811c4e12045358e0a49254867f0cfc6b144578742055a225c4571ef2112c7be53df832209b2224c4491bd9115e22b84631ee52dce2678b72a7bb37641008f5ea7b7194432a8326a7b307d41008f1a883b194c20e53d38f163aa2449c89310dd25564aa82bd12ad4f2e91987c0a7873b0c78581f11b990cfe19f93c303ee36f29e1c33f1bb54e9617b82f927494efe9d78329064e06345864db5a77e37040f78db4a77f07ec0fa8eb2a777178425453a1831a4e829dcc2f507960d72811c2f72045096e2f5825b02c54ece1db83daa74f407c150450d8b82170c2df8aa08a07143428153a389c61e3c2ac4ab18b82170c2de8ab098434a1c61053a1831e08a29cac3cb0f954e4e1588b8ea61b1964986523787961e4491b538f8bd6096c0b25385876e4eca9bfd2d70f953b9617a8ee4a6f74dec9bf81f303fe36f29bfcdaf03f23ab29bdced51e2607c46ed5377a6ee4dec0f981ff1b814dee6da81f91d654dde77b8df503e23c6a9bac65d0ef54dbe1ca832a9ac73c246b18dc6a6db3e649f4536b8bfe061a9b4c5c10b7e2c9a9aec39f074625d25a1cb4326b94d8e2e085bf19954d860a3935f9fb64db41cd535da6ba0acc1568b44a6bb2e6c15d8b4e90070e8c4014fcda50e0e8c7e64b7389962dca68dc5c10b7e16f468d53599c7e030c6ec531386521d3c36ad3130da94d567498dcd025e399a5a1c2bd056a0b0c5a153458afa1eb2994cf271b8e04d4732530b8bce14ca96ac00f261509de1de814104ed12d625a88a08fe705249a28174866f1d9c3f942779f32215442f816104ee0cda45ac8b526f53e761d18f9ca5574b549558c82a5ab1d9c99450aba5aa42ac31c53538cb606ea9a2d0690735412600b82fb209144f6221913ca0d30d4c9a24dd38766374a003c00720d14d3e003800501754d2600b801101714c167e393050b7142ae855801b01714d1606b93418eae0c0259cc3bb16714cf60cb8b6c9fff043c7ff4ef19de201da99dc0632035479607391e4a67317ec87f53359726065c5fc53298eca31e2991cf9925154bb636592ec84b30e7418642398472096298ec6cb1f694c6e1e98184a2df474469541c7831645bc0e3531987461eea98bc7850f554c1e0768fc4871f08dc1d2838ea5f3172c45052f387524bb63b387b6a5cf3e7c8ff425590820e3c1828254896712cc6928bfb0d9a3532259c4b30d924dba259c4b317f14b969968e20a5ab006400980b8a58b1b7437692d6a587005c00880bc8d771aec85952bb8ed23f1295cc5d90b72127429252ab8ed2350a954c571272514661d78518a52304bc6e35271806a0402926c75909ca0c02920c6f10e163f5291bc2fd06bd486e16581cf078e3f7a900c2ff073547e600b8009013d47de3b585c701da21428f8c2b507424f728f2c0ed1559234e0aa88d323a147669528e20a37306340c7822aa36b0bec1b051258f163f3a886c4b7141d402e7cc900a9f4b08ac7d28230a1df02bc89850d98eba1f0286bc3cb27d543563b4830ca18b00dc114506b8aca45e2834c0050179410e1e4931ca01f073c84182a110430e54410500b90ce4a5a7f0cfe12105390e9748f9d10d21644721500982c6042c90a92990f864f0a7ffc3bb10aa3e6419b8161037a029c14e4fe1872a4a6253dca7b10313f0615e83dc9f630ecc94b42578532095a795cf2f1e623caa7acc2d11eb13e9601882a49ed33a7c70d4f59839e466c90a816b21053cc632b900e9e5b076c14e4edf869e0a7276ecff504d906e632a81b89d9f07fc79442859026239c3d64281850a0e1c1404ea18ca21aa4314877c9d3f207c47c8fd09d2f23ec7324dd39ba63f3a657ccaf1cc9386e2e78e209c1b19f49984dd3a4860f520aac3a70b9203bc0aa4dd190d24fda6c6c02f0201146628c88d323fd35a61dd92c49ab718743be4d53807e386a657d155005e00440804b39822a17bc19d91b902c923d6004801100ed1fce2e7885084c7173c1d7826325451c2e13680371cb1083e0fe81fb1bb505761fd83f50a39038601b80350649020604080e11aa635a40a385e3030a0f347ed8dd302ba0bd41b591c925320e6c9db816f022e09147e3802082bb05740408d690bc6083c3e08dd11ba6051c0708d53030a0f347ed81590bfa3f1c28582f911ea03846b48d53030a374c1078dd102ba05642858395079a1c2c90882a704060cb2285cd8d065505760408d690bc6083c3e0815d1aa637446e9814701c206141e68fdb0bfa3f1c28582f90fe623d656486eb11e91fce948809711e9142e0a385e30bfa3f1c0ac87c1079a) (ReplayFast.packedGroup 6 0x18067568ebd03ea36ba0aacf0903e63ca2006c1550c0200324e2c0ad055a38224b8c3b7264d25262ff87de9277037c0a9457b859a15ea49ac3b707423f0a48ec3a323fd22ce1ce93f690a33e6c92947ed8b8250ca0aac15509a6277a311c4d319d915ce7db80e921510fd62b58111271d05563e681550b82130c50d415590a205540a385e126120fd42fc84c3116505560aa8851028e188c2658a030fda24d498485dd13e215cc94388f7113e27ba3f6c1550bd624742ee89f10ae61fb4943491d8746051c7e385f9277a27d2459c155143624ec50583b71166505225cc4b911670e8ca164611879e1842428d42502a918d688a88a88c631f549b546238b8216fc50143f5828e17847e3415d8afa50ca0aac7d50986271203dc0e7027100562988e4c801b00343e68014803f05548d184fa802b00544ed401b827a203c43583d8802b006c00a89d1147a0fd403d891d003e172c04d89fc803f1d9c1d188a110a223e41c292dc803700544e88971057a28f40c3818524b222cc4fe85e1261100563ea800d946e00344e889491f362072006c9db001a28dc4b882c10fa225c41818a370c62188c31a87df0efa1bd451e86cb0ece0fac7a5400d82ba247451b801f002a003400d809b099a27e24a4c15d123a0f4c3ef8d890bca17f44a492cb142105760ae9014940f1b9c937415d8fa205724cfcfb324a50fd606f83f5133d0fee8ce87ae87eb276c06f86230c6a0fd41fd830301da28842ee85250efa36243e89300933f247450380e71be2267a6f9c3a3277937c60ae83f507f61ddc2ed85249bd71d944014db385d61e2c59c4d89828e178c7e34d5785ea0da41944a2987464fda50ac2f506d20efc1ae49ef8c0617a44f74a0781d228824f4c21103d1277e2618a1490630e7c9de460190621f5c93286009063051c2eb92d28c9307f40f78f1a8c573a4c79c45a58be6155a2bdc3c1212d05760ae8a3c898f1924a20445584a249ca229c3cb201d112e225845508d611847ba442f8bf216e21fbc44708a637a2131d107085d05760ae807b0c1e0fdc1fa8d890c0101ee03d815d0ac215ec131407b80f607b40ae84430c56188c1fb84c708ba513c222845b13be37bc3538e250e461d2c3a28df31b9637c432385a51b6600ac128819d1062450a2d2c3f708ba116c2228def043e4882263c15d08860fdc1fa84c713d23dd423485a51bc927a61fb83f5098e0574221862b0c46277c3538de50e96032479944c782ba113c228844307ea131c2d28de8898f05744f484510886173c31183f51c4a277c6ab8deb095e4a8c40b88a91422110c26386030bca3f1c4f785d90b1d27a622883f513be379a03dc15d08860054006807b02ba27a4221862b0c460fdc503844508b61aac6f74a07888618ac31183f707ea379422786ab1bd127a60ae84430c56188c1fb83f508ba114423486ab1ee9278617a91cc93bf110c2d2481d85920f722d2c015001a01e2142c1010a45098e2e787b30c4618d41fa89db0102234c450877d144223dc291881d01be06fa0aec26302ba0a148ea89e0850b16940ae91d513bd05762d291d502ba0a14510415d82ba16941d7858713d223dc40e929493d3173c45089da93c7206444884f88b4b05742e79383115247542b086030b4a17a42c18a0693c305742c3943913e1277e51089fd0bb248d22d2c9df0c0505760ae8285801a053c00d9439013d05761fa83f709020a149c188dd101a1a2c241806923aa28844f080df037e04dc09e881f021615c447c8a291f56491c3ae85a502b927861fb83f507f6148c28f875d0b4a1ea43d787850ae2155451449db8102267a300c6090c1a3f1a142c285285e276a142c3f507ee1204345848307f6179430089df248e1554085878500d20a1409d49df8bd2179c50549db8b9e12e62be860284c74e644f489e30b9e4e0c45489df0bd212e430189db04c615d44f0544f892e14fa9ccd39913b650e62e99234895b1d7406f84aca733278c1d79295103e23e47d5875d273244144f0539987ea0feca1c49e3875e15849cc89db13c64a5440b88a9251a183c4f452d38bea3f1a4f1c5612732276ca2783af0b9e278ca2889e90c064b4c454544fa8a6278ca28944ea8a717b44ef54518b0247544f05399a73248d42e9944f93d217a44ef53998b9e48d42e989e9285e180a91ad23507f31b0c29f426387f20fd41fd85d90a3a4e643ae86c304c54976016925c9d273d0c2988e92a89b1ad435c82a2a897187431386f6a893056488c80a3002e093408184eb0855511e1d686cb0b821eea730c6570f7e4332321c64303fa3982a22c02b22b1510e01f8d651c39462e21885549fcf11f403e4ee980623ba2777c05900ed1e0e0ac8782918b013425891a68ec33bbc7f3866b0e62462a18ec03b06391b4e46287610da5410682b9040a88309440ce543b8cba3e8276fc6770d0608b2381c3951dbd02ce0598702a6ff0f1c9bf4ff181d206fc7f8943aa87b099c70a543b8ac64a327e5cfcb037d4cd699a8c8089df13bc6f054398ba21472a1bc1971d793c562f9917e99db133c2658cec9daf377476b81f11e2950d62ec851c83cf01640f34a33802228caa19c10f07764e3a7d0c5d10b023e82a17d38311514c9e15f9326a85b4b744585429a1124fba8dfc3a3057e1b2c8df9326a84b0f4c9b554238cf610e2743c6db1d0d)))) (q (q (ReplayFast.packedGroup 6 0xcac3ae93ef0f6e17044db87d301010d66489938b01720e8c9fb886b0fde21a47cf88671f321bd44898a3f031e002c0098193031a2694195875d27de1eac3d785910b821e2c345907b010208b40bc80791282161c1ac49a58016006404e46f592261bd44d29332a717189431b8193031a1dec19553858906089c24046f592261bd4999524f8b82200a37ac91303260634195862d0c4a063c0058013031a1bd403c822d0fa61a9a37ac9130eee158451f86330c5a002c00c8359249e16cc283809d01424eec37a92fea49f002c00c815b01410d662e8818f0322004c00e8193031a17cc26e8359247102e6489916501710d6692791970aae0d641cd49a58c4a18dc0c9818d06561f3c3bd40b9944a26944b2800b0322004c00e801926fe05fc092892d021e45141e780b912ed4dfe51f89978322064c1e8839a922745943268a2506e5240e4818913132d46c638d829ea2cb28fc784c3cb1fb519368b293a1237228940c7800b0026063403c86a508fe11f423b89731e463c9475e8f091e4e193433a80530af215c48d89444a2cb4e84005801322c9152e2a5858ca6c31cfc97549c587b246743d6497392e6274c1608964817302e44e24a2587c628929afc5012271264e3b38992936f26e436589b6944b06440c98a3f0735268e9af89a30ed228929afc7670eca265a9a3c1f71b6d3ace75981f71ded396e22d8e5aa64b18048eccdc703e23c2251fc00b0032051c04e43178322064c18b49a193421d9c51f51a98de24f7a88ac3c31fb5244e0738912929724c48ff894aa12f1bcc9ef4973857a0b244b94dd1a7063742838c15f02fd3ee62e483b31f71402e17591f69b07360c8e8490381d203b44814d5fa0164bd212fcd5f04be3baa4d4d2f513513ee61d391d89b0723e4438941c940f0b3c5034b73828e3f6a4fcc8670b2246a24f8d07107b920269c283dc8f6b0f1c11f814707360bec047809500411e9e38d87ca8b63073c828444989a6130c5f44103a4c2040a135c5b10b6a1554307925882070f04287823f020609b40d789f0820720242ff83c1047e4c547ed81030a1e09ac1968657205a360c4fc9097013200b401c84490db21d148089077041e1a242428b7288930f04081826b065a1efc11f93150cae3ee440485ff205a360c2879097013200b404a84490eba1b0c379862727d64a9c34590af25d61e1428685ff0afa1e9c46e88e51f3e227c3da86030bd2430469d4d8384d60cb432b87bf1fb6143c35a873d1b061bcc104906f81360602816c2a3205a0a724f8c037222920263eb80808c1b134c225c4c3165d1126837805f13f10c5e930839a820708fc081826d07820c5c1cd87d724b1040e01a83c10a1e08fc84b86b524c24c5408184a50cb243e49924103a4c23ef41e08159047e4d1c30e86ef21f20a74081880887ef112c224845907ee3792081c23f07824d1c37790f9053a193c9308fb9063609ac01a81590a1e07b495381d100f2040c22189f10c1a2c0c02494491e46031c71d49f187824d1c2878035047e1bbc84b873d07a643044f88d1109863fea4f8c4cb0101202600781e8841f083c4f888091d79083e1078ed5040236ba9a3c3c124c208fc01a850f222b445484b47f185461fc410453338afa0202992cead0539003e0078005013d29ee53d81bea62349ac0b251dd85ea477296bc5cd27854a863d885c70ff13a1e1db82b526223f92659c2471d0d32366538c8d098632ca646cc8d0f9e32da646d2d7191a0e8c0bc8b05076e4a82984cf9b20f14c0615588eea5bb194442952d782fa4a4e9498cb2a5a7179c91e52cb8ed213ea963c0170022477a962c7950f1e18e2946c56b251941c68388602a56317ac7f251c38746470a950d25310ce4b1c65352938986329a947c39d0b9e4762783cf0702c9469e1d092a51f6d03be3b39428803f1724077801ea08b008c0f88045208a072a445c44f09aa222c8d35265810600d40065257857a4cb4911524981ce4cb40a8524780c210ea91ec5bd0c0548d61d19332a32f17cc8cb4fa38d6e021c249400d801a3e8a919c00d26fd483e0069408a3bf00349df51d7801a504a8e6c00d2649471600693caa32300349d7515d801a4d7a8a2c00d26c12c360068b0ca28700349624d7d801a35f2564c00d159108260068208a22b003494950e9801a4ac2278c00d09e142b6006938aa153003496b509f801a4d1a84bc00d22b941de006928ea05b003492b5011801a475a807c00d25411c5600687149f8f003491e4fc3801a49227a5c00d24653ca600690109e2700348564ead801a427a749c00d20ed18e60068638804300340104e85876a21249e34e1d80b64642101c2031c391c3e01a870e9be3171c8ef48e181a223826e1c6c327752ece5d98dc317561b245d84dc38da21b2c6354bb398da2ecc3668c848deb193c37a4d898cfa0854a0b46f58e8a1bd26bdc5e9247d33b6907914518c52c0e26e85810a39197628f85210072197424e841a82a703a40a94a3d801a09b4041902c946f0f145814a219bae113c6ed42b985720b145ef4a1b801a35ea508c00921d1282e00692371591280e1d093f693eb0efc4fa49fd86d241424fcc3c1059a3f7a4fac3691d0927c61f583e91e5127be1f583e9046505568e2815503fa07bc78949df889e11a46f249db8b8e136407691de93a307ec0f781fd1b85) (ReplayFast.packedGroup 6 0x3e6497a8958921f4c2482648cda0f63e6c7c848099db2377c0f88f168b1714042c54193919a0dda0c1c5cb238500660c181930fa60b540c38191031e060c0c983cf0032004c3a582cf05a60b54005818d228a01dc1bc937b266d064e1f58183128218cc3168625079e20241658b730d52248c48589d313ae064c87490f7121d064e1f5894116e6248c4eb81830596255c34986250c6e064c3be89630ece364c887480983060f3c1f589410c5a189431b819305b6051c27843e5815e17c440442db9246242c4b289d3255e275a0c1c2a9128224b40c182db07ca245c1f589d3098a270248bd4131256245c4c68951137202b4464cf91021e232248bc923282624ac1d183db10d23e7c48b85910b96026c1d1894b13fe247c7ce491787460f6c4348f9f1246200c3ae81590136245c4d091ff13250f964b3910085b70fac4a281870306250416d83e505ca0dac1d8817f128b051c78449378cda41121d8d41302f2275c4c78f6912150b6e4a082db02f6504c0bc890b13ae243c50342db831e004c00e8193079626120c1c967125a0ec416d87d3139a060c265809b13790ec61548941125a248c4b3897b0fa6051c7ed83b107460f6c4338f9912ce026c4a284c3126e132c4bc4937a56224da4bdc98d12a202b440485eb0fa628e2496c3eb26e649244a0935d12ce4dcc49685eb09863a1c4bd537385c6505c319862d0c4a18dc3e99372a82f0b8c4b389410fa628e44e683ad1289504e0bc8922925b24b41e982e312824d7449b84c30fa62512506c5eb1d0d26161af835d0f32049a4a2c985128a28342f88e86a8131d9c40153eb8be202bc7ce533787d60b9c3e9895b92b6130c4ac51d987464cdc1ed49b589ba16042ac4601831e063430089b523b14f2e0d29204a78f177c3e053c1846200c4115435586aa0d3c1cd51298d060a6c894520785f6481a9dfc0670e210c76330831ca75f17043b3908911410c7e18f8e58a6ff0024002812aa64f0eb415f92c10f7527e61db932713f246fa736ce6d025e3762410c3cb1041492e155924a8c2b0ee430a49b585524dfa381c39d2779054e2e48152872305244da42af87221c0a059c2af01654e960179182a32f16048cb47a7879e1e9a963c009258d27f61df89fc9607174458148e1806a2382462c44f11891dce2ef8772a15b19448664393872642b253ecc8d14f93e8e24f8fa2a5c31b7c9704255874a095283bc9b120ed19fe343867ea2270e6488947c987221f22906c147241941260a59048a4970ed49254615856218529d0c39727494e6e1c893eaa5db0e949764dd3873a374a98ec2bf2639442e327910aa73317e48328cb325891d6e17e875aa4db130c2698b84a48b0edc94b51b189c2147a4c5c5c112ef130c5c34973a85a180a47ec8fd12ab49840c88193127b0f141cd48fd92aa0aa49ef88fd12aa24f418b83b112ee1b0c37386e9056a26344b9897892ef0ad44bb898a92e70e8c2e59244927b1b0c4aa86330c4a25044eb853f0de6259c3e981848a7f026c29f890a91fb23f44aa8191031a0aa44b9814f127a46c44eb92a3103e23e493686c304d9281e7b4898e927b46c449e4973928246c447e89550c6618940c7819100260064154890b27be026c379873d05420a7c1e680ba91fb23f44aa493d831a281c4b948fd91fa053c49148fd855218cc312894111fa4f7c04d893d0de528962e5931892ab28944aa538f8be24c429c5c62d0c4a1aa29bfc18f031a4b7e30081ef03f636f249ec18f032224f2494d2df016202bc49452df92f602b449b51b187820c5a4a0c9670f9e25041e291b09283259c4a0497785920adc4bb52d192ce06124aac2a901722552924c4c3138146c65b9818092ab255416182bb12c946a6190837292e7002c00c82a912e646a404f51a7878e0d9a8cec3a1249144560a49114a2d302b44044d758b82470a4b1c923131d24f61e791b09263064c0c683249247259c8b443598eba0d6248fc979015a24c248cd2eb052649fa48bc193031a0caa2d8c36b0b61243e0c9818d120f0c9c25683249203173c92b48fd91fa1f4c48f84c5121d23f649183a30c5a189431b8193123217044838917277a505447e88b102920f4443883dd239a0af44804907924624641d1818f032624f4483896307961e6447e8367076e042c6ba493d924624642be85c1145221bc44f893ca2cb0e8c96f87b89f63171c3b285652851360e7cf93c09aeb17ac9884a3f8b82267e1d1899f114128b67f79414936f360c1c291f6935317049f749978766469a4bfd39b07b125d62b8878b0f55259e0a4899692c70f240c78193024235d249ec6030bd2243a495c3b7076624aa489c5eb0afa19362e0860286b3037c7d040b98c9a28948b2891301720d644db937f02fe03f449e896312ce48d43e78974927b28949bf817f01fa26dc06f8a3f032226a41d98fb110ce21ac7cc880f06260f3c3e78a2d127a4b444bf4a2d87663f342bc8139021e25424d4c92b076e4a5c4338f99135126de51f8a25132e06124d2c57524790d6651f8359144a265c4a0c7cf03091bd63d5919d07b90d6605c916506b226e44ba8fb110d61fbc489938b0dea28fc512818f0016004c0c9818d00320cac050875d0f561ebc3c5868b145a08b426e899700f2056c2c3818486b302e41d1891322ca064c0c6835912c60af41ee88691f3e)) (q (ReplayFast.packedGroup 6 0xebc5c089c70fa6275426689bf2546207c13c88f9178b1d743dd86c326552e062bc8b5889f31f5c5b9890d07da0fcc2b08587138e172407484f9112a207c94d87cf13b12dce4ca87d702f224ba4dcc995075e15842c3893f1372468c7db49b98b9e0fb41f989b896b3173c1f683f322061d9484949958f9e2652586c15f1593053c0bf49d78bde05041f983f10ace4a844eb4995932a1f5c4ec83b70fa6290416483dd10ce3e6497a8a18951f03f47d04a39876e4c424f9c3a324a5275e44c8648932b28e42c885f10bde2a3c3eb815f02fe0edc3e98fcd140a284c50482c9132a275c401499587460b241ed91c3100621a4364875d1f3e27cc7d088a101fa2652547c7d7138529b6164818294731f4c3eb8a3913aa13144e14a398bea183c1d183b7147202bc9de8fcd2622042c0878a05141226ac51ec79921fd28e61db83a3141749ac0b34a07940e12f42628a00940f27b42668a1293ff0fb41f987650b8e424c94349d78eba36ea4e9c78b0776045408449cd898a28624e0c4c5122126e607484f8930b1d942e384f68c930fcc1f781110a6913fe2fd917e89fb13f42c984fe8a0f141c05880ad165d141e61880af15d1140e3248eb283c30984977419387920bd40a385dd01fa05dc4c281931372141c5a190230486025404780131382078428149c187920bd45a1824306ce1e5c281cd630a061de43b880189373261417a80fd0bba0f240a391231ac63ef428187790ee200643cb8270934318cc48f497b8cfa00624bcc20902e9064e0a38ee50bba03f44c28503032605e499948e981fa20fc13083248a0702141e482f5065600dc1308e150c7225ec29290230c3e16b4009824b016e05d20c9c19302f202042e0850302ee1d7447488dd11ca3e7c44f940b0986180c2f384cb12f2026c66149798a0605dc4bc8bc491d31dc43bc875d11d24c5c138d2eb0c6609c2474c7710ef21d7404285dd07920bd40a3809522264734811801303c24c5c1b34623a4160caa281c19302f22614281808105ea03f4474898b0792051c1ee84c310d221bc7cf889f135250543ae91cb06564bbc4bc8b808a07064c0bc83c907ba21b4435886f1002203c44f808100de17042be80cb0276180c053810b0bca05d20c9c98505ea03f447489a102f202040c990230c46025404780130a060f2415482b505862d6411f82091e59188e4d082f501fa2614474850305860af45a6450382f20bd407e898511d202040c989a107ba130c436880124fe029c065806f170d064e1e4898502d626e41a489cd0c72025417a80fd006e0cac3bc87710a0e27040a39123134605bc0bb85030516064a281c0190542124c1f086770a064974311450785ea03f44e68639006e0cac04a816f0bba051c77288f1049609c435f85071f1d27360a380851dc9270614e82a707c2457a4dec633054126e64c282f5107e038404786389347025c4c649a19342261617a836b276e358c04289850c72408a4d0c17702f203f417a88e91327338c4c7c4c319a92636048863891d320cc3bb93668a0f05dc07e85dd05ea138428389852686064c05e84a911d1261617a836b276e4724009497b85ea472c195836b1dfd25e604285dd028e17ec82184dd0b721afc4bc825721ad25e604d8492858b0b141ee4967847e0bec1368037002525962ee80210a49258e1f883f30ff125861ce80e7254a05422bac57523a237c447b859b113e26924adc2cb2105256614d80832769255e3e8818692ab4dfc87949518a5e14ac74d494b8102317a4a2c23f054d060e364818292833a6c752852b1d3924c649880e701da2a3a498ca6d01d23172496c6570d6e0062005c00b273124ae00592649253002c96247b580161ed2493c00b1479248e0058a0a801b002c006491f801648ca48bc00b241d242e00591d69207002c8e248fd80164fd238ac00b26091bce0058b0c8cff002c8a14639801635f231bc00b0cfd18ce0058ac88413002c104462d801642a2312c00b20ed180600590108a7f002c80743e180161c52142c00b1f8d063e0058fc2831b002c7a5402180163ca200ec00b1d250066005863880270084005c00b002600740f68077050a063447e818f00322e3c3e9938a850b0a140058013003a07b400c80770c010ec697b85b302b50c5e6cb81f503f6384216dc1311d1d02e609881351b4500764aa80b9003a061a05cc019122e02e49ef801d12820c5c3a291b9050b0fa4968401d928200720c8c5f3200900763e98019122e02e40c7818d062e007411482db050a064216dc18f031a245c00c801d045202e418b892305b5007600c891701720c5c00e42db86de0b6a18bc0190c66189404d9096803b007449182db050b0f8418b401d8032245c3168625031e063411586a708fe11f400e4191876205fa00ec62d0c4a245c00c818f031a08ac3538443017218cc0c8853f003a1bcc136401d8c4a18dc3be8019122e02e4126800b003a125404d8285120514fe3168625122e00640c7818d04561a9c22188fd0172093431981910c6e09b449886f302b2125449182db02f6040c85589291c263fa471642db93a625044eb890b003206440c682db0a3209b44de86c30a7d240e31286370efa002c00e8101031a240c4d18e5f1fd239d248bc91f12ae245ca09895a923f445448bc94112c2249c4aa8957076e0e8c47e83db10ce) (q (ReplayFast.packedGroup 6 0x23fe09f853309ba04142b0815b115f22bc50748c1876e357a457c13f113b12f44fd488d8bf60a140ba47fb8122025c009478d8ca2193c9fd46498bba047c14280211229186693f84ff00c2022c10480bc8c2f1b2c99345338afa04121f8c76722c90fbe21984fe8703177426e83ee82cb13742ee83f10eee20cc07e913b0a4904162998105027e05941c085bb947604fc3e687fb14690e2e9c78a0e8707178c9d893fa870304142998165070216f445783830f9a134c51143838a660e042df810502ca22bc1c5838309ba14cc1c085bb020a059445787d1028e025c3b985f90b7212442478929113a184e2fc84dd07a20a149758175267214862af858320710e06082853302ca22bc3e883810c910fc62f184dd0eee03f41f7c5830a410e061c085e90f9a134c5094383820a14cc0b28a2f0f9a134c5154165827e0e0c51383ef139205944df43ef827e289c0b2894313fe28741d185c107e2266c0c98a09135e17a41d9897287070fbc0b283ef0706184c49784d30faa2532309c1770986270a1f9c3d10f3247a21c1c3ef13fe0e0c2f483f310d23e7c4d4875d0996133c4f68a051b7627721f9c3a307a617e43d993f725d20fcc3cc89aa87e704fc3ef87a712f90fc62e086190c2e184c3b380ef114245943c684d311e623e444687ef10e223043d792bd099e1a5a1f7c7b3027e17e448289cf07460fcc2c88a0f11fe251c040899d0ece0fbc9fb92e907ba26cc4c382c90f321e9c51a43ef827e0fbc1f8886710d622243f787ab0f0a4bac3ef86ff0e3612dc058898691ff04fc48283f3141e16444e783a311fd24263d387de91ff0edc0578a0a87e704fc1f989050bf20f4409f89cf0f6602044ce80ef11421e1447c87cb10e21f7c38d88fe920b04fc3fd87d514691fee09f84c5141d0fce4a381410f620fcc1f88081133a228447687fb0be2283a415c4e5023203cc8e341658bd60592299c5330ff304fc0c3453393821f5449043eda6b24ca21c4c13f0b82172c4fd416582820fc41f987b10b821fe4454864c820b14cc082810b022605944848389121a1f4449285c10bce0fcc1f786030b46229c4828897140e27d21c4c165027e03921c1c5c1074620aa0b2c3ed0a6604140b28113022224441c189c7134e064c4c8838913b2168e2e08a2d11410e263d985a287070e0c2e08389115f130c50c438b89a61f3450043898f9a224a1c1c5e70703180c458887107e60fc41c188af07120e041ec438387160e0c1ec49118a6604140b2889d827e061244cc75d1fa920ae1f983f112e60e241c588ae82cb04440bb84c3127104162998165020a20ac1f783f30bce14d47f588ab0c0617042d1489389a6130c50945a38b461f44324482b8a66179c1f783f30a6a22744098871027603241ee41658bce0fbc1f985351fd622ac32689250f9a24842608910820b0fbc1f985e70a6a22744158141020a05941c588990b82058c44980af0fa22862449c9d90c931f344ea84c1138514ce09f891b027e19244a38177139e224c4338889112e14cc2f68a0e8a6704fc1f983ef07e214d4299810b0f0a49fc97580a70dfe4432449c13f257a0f744ae82c9057a28d44b788930f9a28ea449c13f145226cc44988ffa5d2261a449c71b2435192609f85ef0c9222744159131015e283a00dc39d0035168e4a9817713b10fb62d1813f07e60fbc1f883ed123623fc2f389eb25a61e1445392eb1112225c37f8535021649fc05384b712210fb61f68893027e27344c28946940f1e1498549eb87e60fbc9858ff325a527360bb89cc93af267409f8080939b27344c2c5e7130a48f24e6c13f13fe273a4c2c8a9111e2612449c13f07e60fbc1f88a3b12a6179c91e88a71112225c29a853302161e1493f92eb014e1bfc25b8a1887db224c2f385290b7a13ac09f83ed07e60fc491e8589114e22a444784f70eba4fec9868d8f1b161fea449c13f07da1f443e689cf146a0204164899d07ba224c27ec0ed09f9168e09f83f307e2050408285ef022219244eb889d1fd620ac0b2838b0b4616f44e787d1147526fe0bb8942930b0fb41f9898491330fcc1f7889889fb1da427e4999a6061a9a1accf9f102e06fc1ac8faa827f04fc4cc813f137e1f4c4f549bf897e13443e98a12936b17cc4da49b98eee3f5201cc0391f51266626884c513b926563b385cb10052606438881c92d31d749fd41058bde1924082940692c70f749b88662803703b400d493f8226374a499d2c11fa1245620892388feb088c110848a827f04fc3e787d3139a290200fc769003d13e643887f507f3479c1ea413f87f215842c3813f09f227fc4ca8914827f161c2c285610f6213e41f983f1027e173c4dc814916b228747b49257133225a44b1898087f326fc1fc893302f2281a499c4f9074626543e9894d05920f744348f9f250e47fc499893e87f30fe427c899516e605242e791d51ed2495c4cc8969130226b69c1886893034ba450189811f7a26b25b9d1d5127d26fe4df89950fa625342628938937f05e44df8a078fa6270449049bf937e0fe48ea8a1c937f13e41fc85cf027e1ec41f983f10ae227fc3e98a2305920f744b1c8670ff617b450243f984f21f4c503427984f21d741fc932a91df0ad44774915922a05e449f493389ba265447f922f126522664b188990a6913e63eb8b73121a13e43e789d90b9e) (ReplayFast.packedGroup 6 0x3b946e88cb08f53052411f89a70b9e4b943d483b307ba21a440b93d518ce3b9464c49a787462a6c55a897da58247fa3d4c5cf07460f6c434881708ad1b4e07787d313861b4c12a80ef12fa27244d38c3d17422b944b891bf10ce16447cc87a902cd269e15a89c913b226c24bec9c301de25f461e8ba1255e269a4bec9c304aa1b4c07792e910d2205c0bc895d097e26ac2e78f97138225f45e749c381de1f4c3698255074603bc4ea89c3187a30b47dd8ae4938727541e98ac9138526c615a89d7121e26c24ebc9d71a65270e15a809b138527664ec890f098a2cea4ecd2e910d23e7c1d18b2b1f9a3a1c69485910b0e24ba4eac9d5187a131461649d789a2131467949d582f2271c4e7d2e910d2273640b85cf08ad271e55289ab898a2ad2369c0ef0fa626aa082c1050da5071e08281c6800704140014805820a201230dc1050c351f8e08287e28fd304143f447e5820a1f92428c85125e9270e526890f154926ae12a80ef1356270c4e68c2317b61b2c4e792af138e2c824e7c3a3015a390a4e3c9c7139b0b242e586c92642470c1da8ba09387347c9908bf6935726ac4e183a31392273455a8d1f167630f42e580ad056a200ca0483db1f9a1d7463f886710da34fc07e8f991002058426480cb021e340c037812f026632342c38b911cce0bd428549cd93920e8c16483db10ce21a47cc8f9f23fe2a6c6118b21028e44140568e871a2a05842c8810f1006502464c875d18ce3b9417a80fd04c20caa4e4c3b7076a2b924d5c5cf13560ed49e149c3938605e455a49c393860e8c16483db10d23e7c8ff89c782f22a6a4e1c3b5134f05e45334255934e09524e0d2b725362fb24d8cb3b09a22c5a4d7c3b905d6458a4d5cc3d0a32308a4d3c7d701dd266e1e68149047e0b3c4d89315013226aa4bec58704f11ea605680af1859095612a87d301dd0ec6240868525fd095666f84c5199d05761fe84f681df05744be80ef04aa33746a487df010231f44df8bf5057a4c8468e83dd10d61fbc4db8d3d0bfa1e9c3c288930ece1bd43d485611b221a2c204848084ab03bc4be8cdd010231f46a483a318760ed415a83d510d2205c12a8e1b156509560778d4912fa33740ae8c3b1a6202c41d183b5010231f415a83d510d226dc69e899b17ea4c8411b899d1a3a095437f86c325d61e143b386f50ac2364447d83b0933712f404d8d1c84ab3e7c3d89319210e166412a40ef934e266c0ae89af1242130c26584cf13823434679809b17ca0af41d185c1029217f43d387850afa272c07783dd0dea34a463888690eba102407e8f9f25724c642d98dc29383133c26584c3074617043d889c1049a0af46168d0d19e60ed49748237100635d4433886910de1d743618f9f113e270c2cf885f05d217840a483d1250e34a42048f9304d20e6a4e1c64d134a15849958d289383132c2618be5013634324dfc23f059e0f340a485fd0f4e1c6c9eb839b1fbe1d5c1a8879c935f25f44d749b387723eb24d7c4c3199d26ae1f0850f0fe1269e2618d34933b0ad41da8237255a4a5a4cdc18712fb25f46a4815d02ee2acc0408f6918f9264674f8e2092bb25745524987857650da4c2cf6918fd25f63ea892092df10242c6940092bb34cc9578be492a715f49d74921898624824a6c8a118e105760ae818492730ecc580492f978a1ee20aec15d0faa24966a384c51a61057692c81810faa24e4492892f07d625342f585c102ba134c2e08b910afa32c40378603115222ac7cf880f114204ec8db8c7f0216037c1b48ee505ea27d44749312929b17040ae83e909a625324a1c1cf128525362f585c10afa32c430181cf08a622a40538f9f04b6228408593b918fd251e0e7836d1287114c053900892731f54492892f1226229c7cc92b109a630f2497c4d3167524962698d4a86ff15f41bf492189a634ca31ac5c10c6a244a48dc60112cd245607692ca920f068417a890691ff035c47f49118afa25ca486d1051fde2692482c0d7059a15ec15788ff80c604aa457c0f502b522760af818091271a1444e47f9891e124409fc9290c250416082813f029e1fe209fc13f0faa224a44ed005088216ee030927e8a670f2c3c887ca82cb138c9bc413f827e05942dd4521a5d613742fe927f0a4215621c5c7990f4d0e261da91f082cb04fc0b2876713ad0596082922b027e04142e78e2113ad041609f81050a662414299813f020a2434299813f0bf2246c0a385dd09ba16e40828561113a251c1c487992026283c08585f10716273c1db931107460e7451d816513390e2e09f8533020a158426e83890f32283c2fc891b028e17742dc901302460e2c3ea8021146a124425d89fa871304fc299889d128e0504082857f13ce17e448d81470bba13742dc856113660eec08783890fa20f1451d87b10716037c07e899d05d61d9c1d4830d109a215442f8fad046a1e141cd90130aaa10cc80d438b8a6604fc082857f11fe279a1c4c533027e26cc44e81050afe279c48d85dd139e22bc1c0934d0eba0e2451d8165027e14cc4a389cf1366043c1dd899d073a0e2a457c13f0a66056448d489d8a6604fc082857f13ce17e448d81470bba13742dc889d0c92124445743898712459244ec1050ac214cc09f891b0bf215fc4f381470bba13742dc84ff24fe10cc0458a0f00424d3444e490d8ae2289a482c579143d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28dc88b86af15e11fc62fc87c30536157c2ac89eb08ea11cc19f87f124d92b1e8218121156b0a6c1b1491b85fa077448d474f8ed22cda256c0b1158d07660ec8d1d07de13b41f583e9095a1f5426984c3156a30c2256cd1d017e0fbc0bb874f03b2130c265926d14b22ddc3ed8b8723aa12b45bf4c5d886219e42ad4c098bf2435a5f2c4890906194c8464ab5856650c23a7c3ef0faa28ba18cc80f236d076668e930f1a3a0fbc62e85ff03b21f5455a80bf09ba0b5c2fd817702d60c642c18dbb1812155c3a786852586001c03086df199d0c6618c87991a6a48ea55ac0bf02ee001c85a49ef8f32148218cccdd13de48ea0eccd1d07de31742ff8d330faa02fc0ec82d7258604842fd90d70f320c641b1839500be44a449341d9817e0b5c55a88d924b20f8c5f28d290bf60f8c16b93f303b208a434e86a303422bc46514be58bf64fcc11882290d3a1a8c0d08be515e2156255ac58f19ba23642ad89efa50208c433c8ab491ab137446a875b00f12356019802f0a3d1d6e02b805b22fd138e271875a84d707ac2ab41d98bf20f8c16b89ef04624a9c0d288d515e207641358ca299bb400466e4d2988e634a269ad02119b934ce1f78d318faa2822694c47527c134761f787d507de17fc5048c238132308a68ac92502b233ce08d92069847024c04d8c2299c717e42ab4cdd956a19ec118475b8f261d6a55ac231156a08a2667cf13124d328e5f2855e8a07140c7618f0b03e63cea64cc01700124b0c4464c7f87362fb49a0855898fb134c6934c7180be015411847f18d5e08fc11882330536074c0d187f125c2480400c45b58b6a2fb262ec3e907dd30b60a59026984706041f1888c981306040b5933897ef015473c4bf580de2e3c4e893471b552fb6926839a97cb138c92691cc97b70ea41d38a8a979f0bac073830c978b130c2678cba9743130c56fc4d319a52b2656f8ac916152b7e05780b115bd2e06240803309111c4615087110e99169e2d392be96e71a1433c848895e31f0c57849ff8ef227fa5acc2c9056a0b0c5ab4b2b87660ed46044b018bbe240a578d2e112512b96319800a95b31e641b144ad9b7612b40c4438b8bf20e2a564c0ad181d2ad632a86a6945b151c5164ab3a682299a552c14b27890fbe1f7936a94cf08fc8974a4d8d4a0b643e1874c94831d0c9754a3b8f021c8251ac0ad015e30aa517c4d3099e4252516d2eb207249fa36ec6dd14333aec9fd43ef87de026c503c4d30f9a281a30fc7cd14390fbe2ff81850bf228641e883ef028e13742ee85b9012a026c516808b0c26124c3cc861f04864334825838121f528b64f6927e87df17fc04d818507de160c4fd4a2b85920ad45744a278246046c0094a2383420b641364a198bfe061451185f91292286486b87992086048438987170e7e1d0c38d92c3144e25641b14a2786f22494906929d09c6069400c4a2394320f442fc90d70f32410c4678121143f359c3774a199432026c26184cb1a26342c91a8c96943b134c2658cc89433026c4ee473d8e7a4baa509c8690b36223c4d543ef8bba20ac9cf89ed07de2492507d23921960e02377c2f506cd1b7e37786df0031282e3b284fa9413134c503c4c3099634424f6c08f13d90fbe26e83ef27b928161da8fcc92f30f344bc457581da15d2500cd531cb214724ffc413286927ee26784c30996339a4f6c095050927ae81090391fbd279e2fd80b513ce08224a6c94d27f512364ec848d020d0d7617d835c93cf13948644925811e24924eec4c30996330a4ecc011000a041a198c57d0661275e0ee91a693ab4cb480e49c98812161c24149c78ed21eba4e1c7e31175248649087cf08ad270647f829c9077072c3f4883a93630ad48b4492188ae1f344904925812a004a490c921124924562bc8914915f1384457498d931a49fa4d5c76901da47aa4d3c75501b213a24c2c3cf047e051c1cd80952512143c98a86ed0c661fc24bec06f0275253637686dd0031233e0a4836b03420bd477293ab239250ac12080f300251d7e3b480ed04b11d5e1e391f286a30d443ab875e919b18848d248c9a14a1c2a3d4c5eb0f5121463f488048f5317a4595445788ae03bc3e98d4b098a34d2369c3b71191115e22b86d304aa03bc3d4894d057a0f7443388691f32205c42892b7149a0edc4664851929a0af41ee88671f321f4c4288b3b076e26c2428c94d057a0f744338f9910d23e7c42083cf10a2233c4be92ed279a2bc24bed2ed18e1233e0a382f5073608d44674851929a0af4365885092bb161c995494d8fa60e8c56c8bf7076e0b241ed88671f324bd45f247a981de115c12a87d30f5205e44ae8fc110d2205c95b89aa8f531f4c5f284c517ed115e07782550da61ea41e984571273026c0bf48cd949a4bd455248519272470c2c884c51656233465144578fa608fc0a48179129a115c1d9897d047e052477287d302f225341ee88691f3e271c2e7885092fb32c42628ca2929b0e8c4d34851929a13144c2445782f21f4c22b85cf138d115e1d183db10d2205c0bc87d308ae271a3d4c2550f5203bc3e983a312fa0b246998b3b076e21424bec3a313820edc59d897d164127061d183db10ce21a47cc8f9f136247fc4e04939876e24e24e0cd0d25ea2c824d8cd3325ea2cea3d4c0ef0fa603bc369825502f2052411f83a30f52269e1648ab5130a) (ReplayFast.packedGroup 6 0x251c0c98d1b035639e44904a07984230a24eec93b13b916fea0a84d30b7d251e5038946947f0af470849e7828e299c17d8df0928f24ec1f781af099606ac2ff89210fbe250c4a3894312ce24642f385c10b4627c415e8baa928f15ac2f3894710de227c3268918928f251c6368e5f1851251e2f385a309720ed45ff4943989e168c665493b87de05dc0d743ef84ea1f443ea84cb13ce1f5426581af07de0da473a893b114e3e6494583bd06f6179c0a38ee5128e250c47484d31a4e243468c494789a6309a49dd4150b8231f22e1c3cb0f96476c1b343ef84ea1f440d784cb0356170c1f7893b147e06ac26581af0b8624ec1f79415114e3e642698a9892772e9468f43ef88ae0fbc2e0891887df5054455880f11523e7c4538f990ad6179c15c811107ea2824898837b014e0fbc614897d128d0fbe3dd85a317660fbc5ff45c3899606ac3ea85c3127628fe2e0936926c61c0c636493ba82a229c7cc8a5f0572168ca038c4e8b8734846628b21147e319a15ccf1315d906be26581ab12763a2468687cd1c421f346b182f502920f2c2e189210bce4a3445488b1102e21c47c783a11f2a407406f89f112220ed415c82c5057e06bc5a38bd906d63d2a0d7c2f5072206ba15ccd6305ea05246138d1907223d2c15c836b16f53e3e3e8861e9a1b24ec26581ab1a1a1f34710c4d3153d34362e18851282a22a440b8e210f9a31aa428cc67247e17a46864425884a109c428493b92764daa54ccb25280e332252fcb27280e332a4f8c57d13e124ee28683cb099606ac22b94151152223c7cf8e8902923e3c17a8d631f2e24ec550944714be396472d824304821d7406f8fc5153203fc3bc86390c5a27d249dc2f506d2205c8b38be11276396a7cbc2f506d23e5c3ea8a9e9f2f459c3ea8d269f1f14340d584cb08ae505445488171dfe38843ea8c6b89a631aa5d2c4c11a1928361b78a0d17493d2e41987770d720c9c0f190289e5b0fac8124f2987761e2c0844f178b46327a789c5a3164d2f869118be09e1309140094eff9542168c5374eb3873a0f524b3c2cf0792052411f89669d4b203c6324e9f8c7225e25abd2bd09a62d5c4678c049d27134c53e47fd86d61ff239cc7390de52d4e1618b529cf315ac2f38603116221c415a83dc9ceb06ac22b4e6786d6472a0d7c3d102920bd40d68243065606bc3bb8b529cbf0ed4a0e4683a1661c8434189fc9367044c3c589b29cb706b41b488389cb306b41b4903c9c870fa40814e33a1de30ca4a1c3c505a2250a50fc0df01f603d409c810b12f1075e9f88228835f0bd41e5836b03ad06b60d08d6304820f2c17a8149048606bc0d6862d0c724bac50f927e83af464c0c6879703ae4142716c2451b1d389e2b589729c47215487e4e1b85ea0dac0d083252722464a6f8c095041219123f0c23b01521f826e8c2f506d64edc31c929892cf259c82986e30c020f84a0d4967859e08fc1e4814704da023c3f8839b053a02dc4b34dc38f0a0b32632c11312f92ed60d58920974b068449d832c941b1d744ba4a09877a0fd20d5ca07035527ee2618c96835728242be84cb03b237440d58dc30bf636ac50687a70f0a2ed415e86f513f6130c3ae8d13192e48d49d78d0b174a31920d5cdc31b5634c45069043035637c2708c4d317bd37c65068d310bfe374e1c587de9ba334c44ee4dc38bfe34c40c24dab9a624daa5dacbd717c22ed42f48da3876612e24f3c4d31649251e1e0894716f924662618d12835705ac2f183cd02921e646048ab512321c7414c829b13ce3b94829802d06f218cc3c681ab045928564ed82951429365e1d282eb01da43524a3c2d1128d364e0e7822e9b1f0f1c8514d8b92521e9a6becaa5002528365068a089aeb1de42914a0d8faa283251ec5f91479155626e91890aa91afe35f849290871de407f884297771b243668bba84d709ac2aa4d5f87d608c26a5c18d26f11afe35f839a974b03f41c0420f87d2083a2d4c5b30b510c5e18b927497372e945cd4a2d8a9228b25e7c3a7179d158e2b192d289fb15e427e42558f660952474c39511d1276e1df90a28acf159c4ed434f869e4cea5edc39d17b534fe0ec892092b701548a54645847e256a2d8cd65277d0b361e385b082070b3408141058c8a04124bfc6411cb519761d0897e841f0fac10745a98b521972312c2d30c491d8622287609a7b0ed41db8ae88973170425c4a0d84ea132c50389dd0986307c68983b51f9a28346854d358b860e844b945bf8b7e16f468c4a0d93de2832699c39f2601283650681d9000e42ea5cdcd33182a0b045cd4d33856e0ab45e44a0d9412076426189dd13f6132c5958c1f17ae0ad41ee839f0afa21a44358a0d102e203c58f9229152e1f3493f8d13021617044018deb02721d7468580df070134a677092ea974b0b2415a82bd17493476016822c99bb00dc0dd4beda6062fb20abd3e902ad333e1158e2304611fc611f87f0956b17e486b87991569328e2c190fe93df04844f74c238cf615525f6c78d0d4d2dfe71880c51b992cde2068484958f432c91c4a1b8d42006248dce131c6607cc71347f183b6246c50d839a8f6b17e42bdc7c30abd0fbe2bd81db0f6907661f781d90bfe17e469987f121ae1e641f48ac720dd1fc669985ff20de0fbc2ff925903b208fc1e082cd07d2040c5f68d330faa4f5c611816b0fe2)) (q (ReplayFast.packedGroup 6 0xaac80640f181e222c407887f9119607045cc48cb81e21fe460387f901e20af42e089f10bd230023fcc0f10ff222c63e6886f89a6130c61847f981e207042fe87090ff2130c5ce47f982920af499084c30b820f4c2ff8c1f13e20f742f3886912423e7c4d492870eba10dc6154709898630ca311c4d3186d03c607886230f9a1b6e26986b1898631d2326c5fb0292025c17987730ff1188e07882b50c4622c4438904d0c4d188e07882b5076a189c2e094150c462482313c4c318ed188e0d584c318ee493c6f5859d899e1d746378dbb18b514fe26984c3155103c607881c1a84a057604d806c820b00b486740f180da03c40ae81c1020a16f426984f7898634b2082c1c101e250940ae85fd07a2178c15a83b5029215f44f883dd09a6166c2ce859f0bce17a4224886710d234b4490839f046e217c44782e907364d5c042824b0c4e1b6c7c981050a7d07063e680f082bb1ddc41981c10d86492c22441058eba0572078d425020a34fc2f382b5076a03c2082c2b5076a17fc08280ef0bce03c607885c1074615a483940f1829e0ad42f389f101e2130c2de8a1c81e303c4254c4c31951041615a83b507a605242ff81ab0bf604143d885c107464ba4927886710d221bc3ae8841113e130c21b857d0c9a167c6f58be3046e217c17481590c4510de26e939f257104160d58097086e0f442f08495056a0ed40a4857d09a6130c1ee8beb142e34bc4338869073e08dc2de8845111e25cc2cd859d0b3e217c174839b26ae0214446824b014e1ac435c90d304fa12a4338870907fa232c925810509ed10de0d58097105617ec1e981490bfe13749cf818901221fec14282f32572123c3b88779003210dc3ca923a943b34bc0c98aaa91bb179c1d983a30b82389a46dc5610f5d12d63b387ab11b6237444b8f9f0969093e17583a510d2093c42791ee941b0e4c14f424f8f62219c434885f1f3e093a0fcc3b70b9e46fa0f9c1f31b723c0c0fc8eb8918f282ca0741ff8522231a0f9ca0d03e607fc6e24a0d9e4207c46ff4a0b88b211942338de8940f019409349fb9bc239c40978ea281734d5405c8e4b0266367a3bfd37f0efd176e0028100866315c4198450d8bb6143212dc25b05890ae615c9032938f15e44e3487f89ba10ba1ccc7c327fa18ca005c777001649fc975935b0542464443f8399065121462ef82cd06d6201c42887c093770ecc1cf83d5137621a24eec5df0f822c043ba871f123d26ee073893a90a30f3c3ba8850929317f436d86eb100e247c31987bf0a35251e780853292871244009400b80161b6c3758ae512521dbc0b2400b8bbe1f049668b010eea1c7c005493b902e0542481c6eb120521463b788510c66414465981dd031924663b985df0e3a1c7c3e18633003a137c85887c7278e14941cb927a87331dcc1e785df1966484415083950732074c278801d09be42c49e385250f8a49ea428c7c3196618b2403c6db0dd618b23f6c39b052e0d9a3f0d14d06cd1c2e2f191ed19b91bb617493648d0324a40b24565a6060fec354401f89b2159400f461589b2282a1ebc58122fd0ac630a8867076a0ac41eb42dd85ba10e22d0c62d0f9514363e088330e15132e70c870a87f71bb432887c087df0de46c7837685bb491c15cc68120420a8212dc69307f506be245867b090503e60a38a6681e746b4009406d81f201b46d5814f1a6203cc26581ab0bfe24843e68e93030a28740788a3f0552134c16182b516f6261461340f18f16044c2b585e71f2227c443385931f5d01b626589190bfe06ac07784cb01e603e40d7825b13f615ac2e094151156203c63288b110e228a44dd87ef114e225c42a8113029e179c181878b255225d43b285370a764d1419e813b0b42136c023866d00da03c440380c100061f840e4425ba6d606be0d781770bfe06ac077856b01f203cc265850d282a22a44558817101e1fbc4fd825b154231945f08a0d16f9096e2ff81ab01de132c07980f913f6044c286941511561fbc40788a710aa15ac12d8c650f164d1452b833d02761a2c1b781bd00d208c416e8e2084b717fc0d580ef0a1a50bca0a41af81f217fc0d580ef01e6132c12d81af0ad60fbc0d7856b282a0ae445388ab06de215440787ef0f160cf49a2813b037a1a2c0348d5e84b706bc2b5825a87df164c794936881f303e40d583ef1242053c07984cb0fa21f347498c6b05d61fb450e40f9899603e40d5892101e6179c4a18851188a368c63648519e2e1bde17587ec81f30fbc0bb81ab124203cc26580f8857315aca199415158a3a94455425b993e2bec2e0825b015e325a07cc56b01f20ae46d98f1687df03cc26581ab07de1f4426581ab0bfe03bc28694151152205c2f38eff247e4a8c636461f822622cc9218fce87df187c2f3856b07de31145378c4f076634d21f7c5e707de0bac37b87ed876622cc71188668def48fc540461f90a22a6a2dfcf290b2650ca1f7d23f14ed06be089811115f503e66228aed0fda31b2079c3ef0bfa06bc0a383cb035624ec4a3819305ea358c49089490f9a16fc45888710c3e27747458391224609149fd86f70cb60cac07c80f31d3d277618183dd17360ad45ab494993ba24ec4a449dd93ba06bc1f789470326346c0d58921282a22c443888a91f3e179c6b184cb14be281c4b382451ba227c495e82bd168d297e1f789dd035e) (q (ReplayFast.packedGroup 6 0x1ccc7c2419b82d603dc2948303016617fc05287df01c221441e682410292448c0aa832902b2061a0aac7750ede0634319819a81c317fc05285fd0fbe052418180b301c204541bb83ef048e0a644ee86eb123d045605b80b5030e025c04d919112d9038618180b30bfe029407b8529029249fc070837707de045c08e82450026040e04b818681c317fc93f83cd030e025c04d898d048225b2052c3eb014a0efc07b8529060602cc1e6814901c20dbc18d9023041203fc0d390df10864eac192877107e618cc1a892ea81c30fa418180b3014a0efc0a48a150636408c104817701ee0f3408181730fa209a4421943f02aa04541f9928d01c222a21f9c39505f218cc14f431b8fa20c6a1dfc16b014b49fc052830301660fcc1df43f58f86501431943f385a23d640e787c305410efe07b8529060602cc052836f02ee040c04ed37f25aa02720e9c3cd0292448c0c683288257074c34e8230814b0fa493f8303016605240528ee510420fac9d392ea814b03dc29483030166040c0529255025605dca01437fa7b650fa070c0e1022b29742608a5881c3205c08a40a587d249fc07b830301660fac0818529079a05dc05282f501c102969bf80a504830e544e04115a452459c5a640f781ee1f5408a416787d20cfc10785271c2a121207bcbb51242045418180b30482059c05a80b7063603dc517436989ba05242ec842f091e22c20b3c303016617fc1b481670bb213741e693e3029210bc248888d01fe057420a8ffd0a961de43b8863325d50da608a8241063705dc1f940f78b0606240ae80f684d30a6c9ce933082cf13741e693e30232047c2fd81490b06059c6dd815d13fe448c3b880190c6e462a070c0e1014903de07b801284831f4408a41d986ee06da0d5c0650665045618180b30bfe24840d58115030d057626e87fe822b0f344158097041202444464109822a4f4a059c0b302ba03bc078806d0ad614a412083bd022228242c981090f0a0c6c1df81d913ea27f45088063024e005c0a5915d04d21f541df86830f9616bc47892f7145d09a61b482f50fa22ac404d8268863709043ea8a090b821f442df84d3196d09063ea824106361704a0a837f05ea22a41b491670fa23e7c2f583f505ea170485f875d2816130c56a437f8a5204a41bf85eb80da026c744437f8b8250544548f9f06fe2b745688113056e3cb21bfd447160a044c1568f2c84831f54036856b0bce0c6c2e09415115222ac4478f9f0fde0dfc12082f506d2459c2f5809b14a2292c70d87652406290a2f5c2f50f662b5c5228615028e037c1348ee484831704a0a88a7112e14a42ff858900da15ac09482410bd62bfc08983e91d3917ae2b585e709b23fc40eb8a468483179c2b585c1282a229c44b88a91f3e0dfc04d8ad704822b421bfd447075a1af218dc7d10c4509a636a862f04d1076606f83bd0bce044478340b392421c240ae80ef01e21f54059416783120c6c6dd40b3835617fc0c088630fa202cc2e083bd09a6141c1bf40b383b20ef42f580ad02ce3e6445389a51a8a34bc0598bf287eb0fd4528470982ba03c43ea8e8903b21c242698adc8e131f440d588630c461c242698b2e8e130eb42f484c10d7b243459a462396821304598426ba00209aa1faca45288e294a1bdc5c10b7a34ba077c0ef09863002077c0f102ba1f540368e890fa2026c35e81470bfe15f431180fd10f203bc2df875906d2276c6ab8839046a1d740ca837b0b821c221bdc5eb0c060fd4454837b10823e7c3dc8c43174e0b0412945bf822215f42df48798c46218e07e8189145d188e2be86bd0bd617fc43194330c061d644538f9910f203bc945837b1196243431148cb8bfe38cc0774879828e1a0c60448638b8216f461c475989a6303235ec4d315d1057613a80f181e2057443740f18faa057407884c3181d14963148d5a86031d64180415d82ba149436d459f907a186a292c63102ba03c40bb83b989863142115c22b27824d4a199c893116e4baa121c5b30a49090626c81d782261e2c29b415d82ba1f443ea83e907d60ee40bb83d10292075c17a8ee51cb63964341824304824bac31687791466446c43c41d783b24fcc19981a103ae08a493f933f216d0cce9f98d3f03b217f41e8833325d649e4a1f859e86674fcc69f85fd07a20ccc2cfc15513165054454859f270625da2cfc4c314b114962ec896f0a490ee603683b90faa1f440bb83f30b3e17f40a482f3091e24a43bc8dbb145d0ee63e8817702924bac3ea83e907d60ee4341c6830d7a276a1dcc3b90b3f24842f3856b0892489c29f43b9a7e60f4464c83b90b3e0fce26983f28b3f4bac2fe83d102920bcc2908491091e047c0098721034e4c0c1154437898634ea1f9c4c30a7e34b48ea8d3a87734bac2fe83d1066649b40aac33f02aa4cfc7014333a606454a0aec0f109862b7c2fe87cd0bfe061c19984c30ad6179c0a48cd502ba01b42e08bc1282a0eb445388a9121a225c7cf8ccd2816064c07e875d19124ae43c58113265d0cce2ff81870f9a03bc1f981ab1a7e0ee42618cd5178232246668237055a0eb419943b9812e17f40a4843705e602443bc813f891e04fa199c3b90f6224344e591050b3e1e1447688f910c64bac4228333256522c620a8413027d1fe669691bf17c50fce1e8904318120fcc3cc81210dde0dac6b341c1873e) (ReplayFast.packedGroup 6 0x132a191c39d23dd0c6e3108680860318a46a542f18afa0bc20d8c779036103be0778c0281b7036c18043158bba283a185c39506a10a660b58904838b017c0e24271832e0aec1854269874a065c8f7425f8bce389a12ec00b0771091e1758168843f0f2c1b34219857a2ea20efc3930d81070669992690381074e2db876283a30bd494c40dd8bf21e9c38d92db0e9a1a7c06e41c58a4e07a433e8488836f0534716419b85a61842059c5fd121100363a082a68017002c2ff8185001a0c0c72180b282df077437741678bd2059c1c58afc801b05bc3ea800c82df17fc0058184801b003403641678bce1ea2095c04503e23e9c0e240f791fa151c24540dd879e1f0c3c7819a801b0c0c059800d0bfe002c0c29259030203f41e083e907d60374048809701ee059c0958a2e82cf004c857902308a604a2095c1d100e608c409586a307e613c43b890be81ef0c0c059800d0bfe002c0c29259030203f41e083e907d60374474882d014a1de42098243065a196c9dd40dd8bb213742fc842f2572123c3bc8771125218cc51b400d801617fc8808303016617fc92c800b030a0fa43e88181012e0374006857d01ed00361e782f508a63b940e782cd0ffa09140069312820716240ec40f78bfe002c0c081850fa2002c30684c309a60deca198c8c81bb17fc0058181012e06141f49259060602cc07b857d01b903de17a8ee5036e0914410873881bb059c2ff800b0302025c0c283e924da03749f293d91c9e040a06ec00b0bfe06141f4816703a6248493681290302025c18180b3079e03dc06e85271dde077c9ec8e4f0d523c9c93c816f0431074e2ff800b0302025c0c283e9060602cc1e785f924da074c9f293d92606393c9988db483a7091c04b8091043e074a123c07d0d5a4f6210fc5f9079e149c10f8eef01ee156c9ec81df0f864e6c1bf41d38bf20f3c150829d0f860e540db837f0de64f642198d590ab5059e18180b3079e17fc0058181030a0fa42c485f9048e025c936816727ca0cfc0e9820e848f091ca1f41678bfe002c0c2818107d249b42c7809701ba3bbc0b3925b048f056412e40dd8bfe002c0c08303016606141f483cf01ba0a7210fc063069e40640db41b181fe06c49b7421d847e288c36c8624843711447be42199bfa369c2988dec83b336745bf41d39cae4cc20cdc393222d063615e8b4a82df07ec12f41558ef20c5427841159e1213ca005c00b00d9040e7068db481ef13cc06ec39512d9002e0058303016617fc06e810305aa03dc0c9818681ef17fc06e800b060602cc08182d50bfa1d0c169899b01ee14a41bb8187079a025c41f88e924aa08244bc88ff054d040e06e800b060602cc07b85290bfe1f540c3809702aa0824741902281bb002c18180b3079a17fc0b780b5016e037416a82890206061a06ec303016605bc05b80b500160f340a4816b022a025c3798209232203742d991450e360a540c686ef213e1b843a686532775063618180b302de0f3405b80b5022a025c2ff8177001605248c891230e3608240b586f301ba139c0b980f70a5216244cd81d9031a1f343d3833324f21e744299303065608743a68489094a0fdc5e284c319f22374647418d812e464437991df0daa1efc0c6869b0e9905be08a80f7060602cc005819b0122025c294927f0e860b4c16a899b079a05bc31c83770f9a1e9c0ff9279054e214c9be419b860602cc07b85290016055693f8091012e17841e6814902de18e4120871b0542018c379801301b216e47d1874d0e22418c19241158c62002a081c0972289038634e86a30031002e005806c814b18cc26f83f4801717fc07b8529060602cc1e68149014a002c07080b5016e0a24081915c81c317fc08a82cb0fbe0f340c3819b1d62085c111822101c21ddc3b98399273e48441ca850a81c317fc93f81ab0bfa177c1e681490b1203841cd828b25d605543e08fe303a505562ef8fbf093a05520cdc85124fe4b549bf819b0eee1dcc1cc860523be0e549c0419ba4fe21442fe83cd0bfe16240cd88ff01c1066e93f81ab10a217f42ef83cd0292448c81a839b05164bac0cd87c106520c9c96392770436074e8fe927b02a9066e2ef8fbf031a4c0c0cd9277064608ba0cdc325093a08640aac487145d04563ef814902aa0a241f7811482ab177c1e6927f03fe05543bb88330ee626e41cc8949054e0ddc1ca898882ab49fc0ff85fd079a05248c280e18bbe0e5417c93a1054e123c38f89030c65002e2ff80a5060602cc00580e102d6408c0c380970411038618180b30bfe029407b8529001602dc19980b503361f7c07088510bfa0f340a4858902d6061c04b89850de625e48c8915d01ba0a6426b84e725d61e743c2930302aa09a419541558a5215f42ff85890aba091a005c303016617fc05287df01c221442ef80f70a520f340a4927f04824dfc96a912302aa1f0437581d30732002a0e9c5ff014a1f7c18180b301c205241e680f70a52214493f8241224605540d5819b0b12074c0ac832b043e09a610e8489145d074e2ff80a5030d066e18180b30bfe02943ef80e110a217f407b8529079a05240cd927f016a02dc0c386f3012e26148ef8979232245743bb855d0eea1dbc0e980dd053216242be82712606135c3c28247834e3234123856309ed091e2f3934b114d069ea0881a70e521cb47c141a79f12)))) (q (q (ReplayFast.packedGroup 6 0x2c66b47a9801630d23bcc00b1a851dde0058d008eeb002c6a3476f801635223b1c00b16311d660058a4e8e9f002c591474780162bca3a1c00b16791d060058cc68e73002c65e473380163382396c00b175d1ca60058c688e23002c63c470980163152379c00b19011bae0058c828dcf002c5db46db80162fea36cc00b15b51b560058be68d8b002c5ee46c180162f1a35ec00b17f11ac60058bee8d3b002c5af468380162d52340c00b1691196e0058aca8c8b002c5b2463780162db231ac00b172918c60058a628c4f002c543462580162a42311c00b1539187e0058a708c2b002c556461180162e22306c00b16f118160058b928c07002c5ba44d580161352300c00b1a7117fe0058d368bd7002c55345e9801634aa2f3c00b194917960058cd08bbf002c5c145c3801630922e0c00b14d116fe0058c3a8b7b002c61f45b3801630ba2d7c00b1825168e0058d228b3b002c55b4597801635022c7c00b165915f60058c728aeb002c59f456b8016341a2b4c00b1a09158e0058cf48a7f002c4f24537801633aa286c00b18bd142e0058c1889ef002c5e843ab87560542279c00b18ae32043e78c8513e6219c7cc93cd18e913c62c3852289a74bfc219848089773b4c3a38ed0801f003c1e3823f028e414c165921b0c8a18cc4f390af034a4f2c327929c834732ec25d8cb8801f191404182cb047e003c078826d006e027a078c6e324c203c2007c2cb243619140e7823f0106003c8fc90b51b0a249c0d191870c9e08b212fc79904bd133e3ca93e689970e4c15144c3874245f480e44b9801634e48b78c72895312a4577876515ed12a63b3874e889322e43ae88ad1ee23daa1fac00b22550fce1f9846708ca37fa1f9cdfb08d23e1a1f8c00b26a10e664638a0b08d211747bc438f818a38aa1c2c00b178e4cf462a42e180160b821bdc00b11350cee06380c91b350cb60058cbd056a3062182c5f906590b461688b8d0ece2d72168c7650ed22d8a155c73b1db909d6005939684bb002c0778c25181631042e583f084732c2425e8b0a8433002c59184bd16590206005808083bb002c1d48e8707b230bc9e7886683a71b2c3648bbe803b007428d41678d8a08e207ac2d106da3f82078c23f078e414c1f082cf047e0f1c82983b903ba1fc4300826c80db40dc3a6400b8016074c07a827501e217f40b38921071634fc036825d060a0e8c2e087a70f0a08642f48c47139616748b242198b8212e44f883b30431059e18285c1282a097407a827501e201b44548f9f13521d74455880f114e225c2f383a3121a15a429482ab03a617f43d3878507e617fc4f882bd175a059c0c342ab80da0fcc155430583a603d43e6862684bb0fcc07a825c855717fc97d425f944e15620e9c00b03a509060d0929f0dbe48120e9c0f50db503ee15e82c915b903d61fa825f04ea0f442fe814901f60fcc3e6806d0afa19343b989210bce026c15584d301ea0f744f8886910d6165c2cc880f03a60c1450f891883a71124517840903a621ba07ac64d12421dcc04b87cd07a217f41548b9b060a1c7438f89190f8618cc00e80f52162146c4bc820904810c163e685fd19664bac48f87850c3e32320e9c3b5071e0ba41cd81d311e24eea12fc3f30bfe061c03680fb0f9a0c1404d84d309ee0e742be80ed0ed2097c2cd85e913562fa444a82bd09f10c9e16482bd17e10c1607d82ab8f9a0fcc5d0425f8b7a0e744d2897311520e14427825883830f3c3cc87ed1811059e2f08147143e0aaa07dc0fb0aea17041fa806d07e617fc2be85a312a648243c288f7113e180c2f285e902ce02cc49081c1064e0ed459589ef185507060a383f3199a0bcc29084cb1789059e07d85c10afa482447b889f0c0617a43b388f30fde1ebc47c88710c6a0fcc585832722ca0f741da873715c6059c59740fb80da0fd42be81c104ea13c41f985ff01f602cc6e9878509520bac1d988b310ce21a44358855109e1fbc19d87ab02161d743af927f016e02d412f84dd06d2259207dc39d01f6130c6198d2f06f60ed44778a13122103ee1e88c990bf2051c03682f30922130c2678cf90312160c32480fb0c310706490839904be09d403683f5038213c426184d31a76026c5f584cf057a33e41ee857d07e601b449085e70bfa17fc0598785060a180c2c9886710d6225c40787ef03ae287c3d584a90eba1e443cb8243031e4bda182c5e70afa01b42f081470bfe229c4558897101e1fbc50f87ab0eba0aae12185b909ae138429b810b012e25e20e0c27509e20fd40e0892084bf130c69741c18bfa0e742be806d098630cc1da825f11de0ad42cb859910ce21a442288551366026c2548beb046e0e3c17481c11346170a0e0c2ab0f0a1bd418281c089e30fcc4c7427587e609d2265c4910c91130692193f687eb4dac1f9c4d307e61f5400586b087e71f441f9817707e910de17d8e9e87eb1f541fa853f09a610da1f9c7d107e5112e5089182887f486c0e78922886f35ec69d43f59ed214fa1f9c7d507e6134c90488f7113e244c22543f38faa134c21b431986322062093c057024d0efe058923087730b3c7ef43a59e7210fc78543998bce26942de876923024c1a1bfc78505d2170a1a8c6b91431097e1da825e865b1f0c2ac4329a0421ed2193d41d1f664822095c6e70a19008e011812a83af15c40eb4325872a) (ReplayFast.packedGroup 6 0x4872194c3d3113e1bcc3b38e7101da039c1f585970b3a06b40bb88cb0e8607fc2e58605114223cc3f787af0d160ca4229c0a7015a114c2de43299c8a0a9663890ae835b1bcc2ff87df02ee1d0c1e283d3113e229c06f81ff0136277435e81ad04aa062425f8568835b17c43b383a9022243bc25a8823104a1e1c3c48f9f0fde1edc25f81ad0f5d09c63ef80810de6227c7b4859d0ece0fa41f58e711cca09c435e8f311cde12cc1288097054a394a138c0810de6227c7b4859d0fbe0fa41f58e6504e2208c0bb874307a61d9c73886fd09e6181404d88cb0b9646f4949800f0f3509c637987670752213c7cf830f11421edc128856483ff020437980e70b3a07fc44f83290ece2034420884f1f3e09c445085658d7a172c04d85a283ff020437980e70b3a03b42cb85dd00de07b43e8873306f2061416192bd07a217f443688010196029c0ba919f28620b940ff82e704ce15949bd432981021bcc073859d01da165c44f87df07a60f140bb874307d227744be810b0222043c12a92930f3217e426e8ad91812328c19449dd913e1bcc073859d028e03b42cb85dd01be15fc2b8856904aa0c542fc84dd24721f2c8d7842e89e701bc0f684f3236e04dc2b085710216043c12a8a3d252513ce04086f30ece0ea4405880d1f32213c7cf830d09e62284174859101f23f942de4973872a296a4b7c5e50e6503ce0398075004218e4079421b92de086c4b98dec93b740bc81949cd90e63b124e5c7670ed23512452c72d114a1ca24c2c6fd130923c67a287271e8d13ce27988f1061d270e3eb87d5113d1f861e387e084a7020437587df078e270c36d89cb05a627342ba871b23e608d412949cd8fbe264c4e186db118218024e5c1850fbe02044e186db0dd618d40cb83790e3602cc1c590db0c02224c76c84af1da1270e0c289c192ce061a129c993057a0f744348841073a094c0cb86351b321b0c3ef899307ba21ac3f782d30e361d3434586a50ad64bac2bf91f4937312f430049ab85b243424d4c67122ed0b6e79382db1cc9249e37980e7124d26966498a93197e33f41d984c2846708b4119834b25011a6e34d8a1a93473b4c73e81331b5d26867aa8e9b0266375a41cc70913261ed48058838933714343b3856a931f0214009498b8e820ad42e1498981d21c424c2c8fd1e5d189e38486270f6a234c4c946038c063d3c2328f508c07116422d8f5e85631ce4285883f0562180a3b6c7730eda26822f2c4c50bc9260e1b589e092ef1aa40d786ac92e725bc2278df492df086c232844d1bdd086e2348467043525b619582f506ed25ae4a88f5c8b430f2c2d043fb8baa0fea4a9c95308b6277a4b2d13700ca48b24a9c95308ba11146f749539bd211447ba494b8a4606bc82c848a918f1d8c39c856b0a16243c2b145a3813e332437985a30fba349c0be8f69153d197604f88ca835b18f434b86c71385027e04f8a9f0b4605e459287cf1a4e252c4f9409f918e027c2d191d51a320d6443489f314522c944f78c9c813f347c8b58b2507a2168c2fa8571118e3da42e786f324ae2f7c04f87cb0f0a47ec3ae81ad121232720d6c14907423ef40d68c2701be3f2c477409f9a3e231c2e7925717be3da4379916b164a0f440a485a30bea1f0c04f810b022605d464e8fbd1aba1bbc1b5805f20e9027e68f88c70b9e495c5ef8f690de645ac59281490ae2168c53d80df013e1e2c64e81ad1f7a1d7461383b50cb9027e53d80df029e47ec307875d1d5206b496a937f013d252e4338f99279a3442493c6f301da2aba0d6c1ad26de358a491c4dd09ca041a48fcc1b056a32fa48cc7090ace1ed2489c639236a004a488c38d06fa3a141414535979a33e49768c5a895712ac29a431981ce0c640df46318c6229942628a608c631f4c31841d186d6074221bc61d1afd0ab66d28e9d026a3932145c11102262c120a2c2b7055a1af2081d0c10bfe12f42d1401d8fbe4bac0a483cb01021c2c12b927f0216047400e82a905ce0a2c829839b0c6605143c68d9300d200b409d898d101e21ac1ee90c10e65007693f80810fbe4bac38e871f02920f2c157839b048a208414b863906f200b4116878d0c66007408142578e164bac2fe81490796095c0b580b505260a6c829839b06c618cc21b83790f1a3472486d2eb0a521fec030805f0c560d8c2c6837908124a7407091271f2512361e49043193212323acc7590e8e3da42ba49058222196a481c7350e5e1cdc7c641f59d6a07d46db479b8b7a41e42ff416f878e1e6c0b741b583da0934181819706f206d2379c6f309e61f3c64244f38de613cc57a890309e62bd4379890502f6315a482c5cf120a312c484c3b3278524168ea8c7b0b9e0ebc3d986f324ae2ec430789cd10d223bc95e8c0516c2003c63a8279097e3182481c17914e513ce27987d70de5002e00593ac91ff002c8f248fd80164aaa47bc00b1295222e005888a91e3002c99a48b5801622d2259c00b096523a60058d5091bb002c8b648cb80163fea463c00b1ff122e6005896a9163002c5d148ad80162b9a455c00b188122a60058982914f002c518489f8016353244dc00b1a4921e60058ab890df002c6874863801627da429c00b181521460058c489087002c64d483f8016324241cc00b191520ce0058cb49057002c67d47ff8016345a3f8c00b16651efe0058caa8f6b)) (q (ReplayFast.packedGroup 6 0x18c2fc8125099e27a40cd41258bf2018c9f9826b01b204920cdc10d036a17e4831834900c6133c1e781e920c208141058149033606c4244848b0aa61f2c14b871d04da4c54756840b010205e405141dd881e02920d8d063021a0c0414a8349036a018c2fc84cf041604640b5906103ba0c0c47b87d30f9e0c443c782a3048a0e4c00981b104b90a8e1e787c305450c4618188f70f9e1f4c2fc83cf0f9646248cb825c8603110c810821a852b04342fc84cf041605ac83081d883370434105811902d605240da834900c617e426781e9040a41841e781dd20c6066c1898245006a004a0cdc3cf289a0a5432c848b0732195c291936f03b2066c17887cf04bb0974262857919e10a560a483cf0bf2133c494801921d21cf418d875106022332105c1b50692018c08685f9099e41841e781dd20c643ac092801701b2082c14a914502fd082e1e7850f0296005c0c285f9099e0f3c3e9820a84bb324c67e8cbf246a3422105c1e9040a05fc82a890b0b7202840aa849d0732122c0ec857919fa131467841dd8bf20d241e2836f263e133c77641b587d20d241b9410da006077483181b5091204340318349208e042c12e831102521f3c1058205037a05e422b817b067a321c64a8a7507cf0b241d2c9ad07b90cf63c5833d10ae3e7c1d28a7f19820ebc2e787b911463f443dd875d177a31343619110874b21644358a9527ed0c463bb8349107e042c0de878b067a216443583e9103a1ce212ec34900c60c4480f92eb07cd077683181b5091204341a481bd021607746818c930f160cf442d8859105221ac03d87cf1a12324c6818d69163605e40bd8a93197e0ebc9fb41dda0c606d4244810d069206f408587d30eee20fc0d687d50f161ce419e83a30981071e1e791e0836b0d241088404821b418c1a48443043608444aa40e380ee01f402d8480819f043417680e309b6033a005c4530b5e06d4456800b133e16440ee41b5836a114c2d788dd10a63da42e0876707521ecc18193f722ca09742cc824f013622c20dac1b508a616bc4f789b70f5106d622985af1ed217043b387b30b7e15c43ef84b511f2239c9f790870f561ebc2e587850f121e1c2e18a410b66026c31e84530f661f7c39187670b5e16fc259832f0ae222a417088b1036a1b1c3f181c711761a5c22184230b1a0e9225ac4530b5e3da42e0887107ba0b842d9809b097a170a259c85311ba0bac4ba885d21f9114e3ea85b3098a01ea217c24d0d960b0479541558ee205521f8c9750dda43f21c6c5df0afa065c36a437b80c222da1a0c9cb0de50cde3a0839d0e510c8e1918fc9116509de715816b1d1d06b613b81ac811b02341cd42778f9a01ea138c3f106f506b604f81ad00f620cc4c9857501021bac37b876f010220cc1b986011326020437582eb073a05249fb8869109e1d7c3bc84dd04e2042c93f8521030e1774217808b04ee02dc0108315097e15aa13bd27f07a2180464c80070c3212fc2c1856a84e30bac4c98869109e1d7c3bc886b101e219c42a83b31f5a198c3c2856b14824d84059858311560ad483342558e8e05dc30f41ad82be061404fc7d500f701ec94983410e86043c1dd814104aa09c417583c50fa2227c3d883a9013e217c13b82350b7a0fac7ff409f84e201ec94982550fa2227c805859707521d9c19b859d05d60c0c42688ed061a22840d6809e866f095419b8270868309c412a81770b3a0cde073807b25260bac3e88337113d0956138873300f64a4c1d9941d10ce3e641a082550e850d06399827100f64a4c1d9941d10d2213c433885505d60d0435e82bd137616743ef90fd1b2e1dd42cb837f8c9a040a1aec11322490d063ef873304e201ec94983b3283a21a4427835d068216721aec3b325ae2f3c44c865c84e3020437940f3879e18cc506407b80f603cc0c2409f8b96197203dc0f3065216f404086f30e66397c43587ef101e21a442783c900f6027c2cb85790ebe45e407682e90f0a4e1c09c409f84e20d0419485bd0bfe02c43ef89ef0eea15c43998275010201ec17184bd1c56027c0b581ba865301ec1948121156a410a194c27106520d0604d810286531dd42b883290fbe09c439986bd003a0af43c286f50eba4fec4038102865305dc138428981863812138c0f3030d07fe31c835d002501ee03d873301e71f440ff407b87a606141e9807b030e49fc0a480810de61f7c1bc827113ce073c05a80b704ae1af438587850686431c3cc909f057a0a24490878d0ae208b437a802d00f21da4079859684e317f404086f300f609d42de83dd076a219c434886b108a213c3f782710b2e15e43af9179071a0dfa138c07b01020f4c3ef827513de24842b881bb013e12f42ff41bb87a627bc49081870bc649fc2fe809701361dcc0dd82e3128e4b0c4868785100e25a437a4255876e4bd42ff407b86820d3408583d301021bcc1ce837900f6048412a874280f70204379839d0216248438185710e86045c138859d01ce01ec49d880c84e34bac0a483d307960e6c1388df1003909c611a86ff04ea16f41ee83b510ce211414180b10bfd095651c85f10bfd07fe04086f307d20c0c138825503fe15e42cb4271913e3da40ac859c84ab0ca437e81ff87a61bcc44f83eb1ed216740a381770bba1d0c13881ad03fe232c30285cb114223b47cc8453226209542fc8c0909ba) (q (ReplayFast.packedGroup 6 0x1fa425b87071009039623484511ead02ae4d0844d08a23762054c0a901ca1f5c0554157a3f249c2055c0ab052a23dc3e88f690ad502ae0ab817d036202ac0ab81a300f602043e8856b13360fac217809b09ed06c61f4815683471f540ab4183a5da1d9c84441578152039639c9283197502ae0ab80e5015202ac3e98cbe82af05f4072c0ab00f602a43ea8738815702ac2668536815705f40d180a981ca02a415881568153055c16480ab076a03940548a9507b621a49c18294815302a40bc81570416055c16483dd10ce3e640c180e50156501c49083dd10d23e7c43388451f32051c1da80a9136202b42c886d302c206c408587991812156c4da86ff20720a0c11a8ee50dfa33b49f78e470af233fa0c1c60f015102ae05580a903062b8418d80ab02ae0b2407283a51839060e05480ab03061f3c60e418382ae02ac14b4157815602a40eb80a90fa6060c1e980a9036a02ac48f817902ad060e05481830f9e34220dac1b5015202ac0ebc7d3183506d605487d301ca0a544e78d0883071f4c05441579636243c67b40ab81521f4c0ab815f015609340c187b3036a0a5495b88151f324f340fc41b582ae0edc055818301524a5c4348f9f108223043d987d3049a3f641e7839f19ee27e43658535021e09740d8418382ae02ac05487cf118233e20abc0ab01521f4c0ab8b1b057e0f3c1cf80e5163a1b2c957829507ba219c434889710823e7c97692870f76421c5758b150b22164c3ae825d151e06c40eb8b1682af02a418d80e501521f4c0558157120234220abc0e501564abc1584125829217d42c082f30232047c0ae894281cb1f3c05440ab815602a409287d304b22b4c3d980e4824b02ac05487d30f9e055c14a8183024a34244f988671f324f3467b412581521f3c16481b507ba219c7cc8124836b0b241db83a314da0f6c4338f99279a026c673418396362c7416483dd10d23e7c48e809b1621055e05483cf0f9e1f4c11f80ab02ae2c6c58e82c90a322c440c181b5158609040dfd261262906d60ab80ab01521f3c58e87d316360b1443488171f3e06fc7d5928701be1d7458a8fa10369060e58e85cf25ca2baa0abc0a90f9e1f4c0ab8921280e208c7cc8867126a4e0c68441578152422c433886902ae3e641ac93cd0545055e054886710d23e647cf93cd05464a1c6784125a79a33e2072cbd304d62f52055c0a9029209bc055829502ae1f4c3e782f1024a3ef407283e718c5049614a82f103620ecc96b83110592280c434886710aa02a41e687cf0fa60c1c49081250a1e0cb4104888d0126060a196c0990305049640b80a918c60d64092418383620ecc14a80a919de0d640c14307860e0e42188ca0310d23e7c4338855076602a43e787d31a12440c1c88311060f0ba487e42f181521f3c3e982f11ed23422178c2c901521f3c97285cf0563131467c41578152055c12cc7cf17a9055e05487d301560a547ec83dd0b9e1ecc1e98869102e055a0ccc36b120d03965e986f31f7a306a055c1790153039447b80a903620bac1d983d301020e749fb886710d221ac42a884f0fde43f43af8777105617e498d80ab03321e1405987a706fd066617590fd0eee17e42678fad021649fc05b80b521c2008427f85610f561d741c1899a815723dc05481b105d60ecc1e9808101ca0e749fb886710aa43f43bb80ab2636158c1e88869109e1d7c41585dd028e17e426e85b910d61fbc422850b065a4fcc64c80b103321e143c787951f5a0ac4085927f000e2fdc30c85610f5a1bd4345875d133608bc4a6870a83334bac29086ff21a627b427b40a987a603940cc80a90f9a096429b809b09ee0af41788dd313de231a178c0e504b214dc04d84f7057a23dc1ce83d3010202a43e6899b124236449de86f50ec61e141b74259897a158a054c3d30fbe01ec16480e50332177427583cb07a602040a388f70156096406f81850bfa27bc5f689210b1a36447938f5f0b521a4c2dc84e105e21bd47b287850a2e4bac0548f4f049a249413391a10856047425d42f18eba0c1c9fd927d1da5096607280ab00f60b241ee886b101e21a44278199079623dc12c87c50f321f0c5f6858d1b223d8c3958f5e84b30f2c1e982f105d2061412c85fd13de1d745f6858d08910bc61e5835f06c2042c03181390ac236442fc8555181106661e5808111ee20ac19e819900f60b241ee886910d6213c40787ef05e202ac3af876902721eac1749098833320ac47b87cd136e15aa055c3d3030a020420287cd00f613142b140a9a5d61bfc1e987cd00f60b241ee88690a1a24840678d910b1a219c42285fd07962fb4197853f09ee1c2c00e850b05c60ed411b899d1e763d0c761827f015602a43348199107510161e98373079614342b587df133626dc41589ef1b220dbc3c2834b0dea0cb415e871b077213da1b7cd910b1a24843ef92eb016629042b191a10a160cb4058862b11ae38c219ec50d01da20aa18dc17905290c466818cfd06b23422180c8ff1312187a151c7cf19f10a5e9f58c1683070a5426183d3134a33fc0c18ce883f32c4c67c8cf703f22f3214ac6250fa62a4c2628a8c84d70edc1d187231fb20f6c4338f99279a2f320dac1b5041509760a382f525c5082e2628b12836b37cc49041b1907e1f4c64784c51925066e20d943b083104960a78931037e318a086c10d0692) (ReplayFast.packedGroup 6 0x219c4348599032a215442f8f9f046a4bcc361826d0fbe061416c8a41059e18343c289af0b85129e250849f09470cbc1d1886307a6129c2e1898b076a23bc251886710d221b4435884511123e7c40087ef220a1ffc43783e5016212b43a7860d119e27bc394892128123ed43b385710bda16543d587af0f0a1e243c3863d25d61bfc1408283096e448411e859e895b02c403780ca894f0f4c3d987df001e183416184a312ce21bc1f2874e8947188c49980810e51128608187cd1135127e36287d30cba13145eb449b9282126c7aa85311ecd126e296896a81c7038c14a448ba3aa18c2244c57112f9121608f825488d715c40da44699dca0dac9c4446788ce1f4c3f84467966a13145944465a23a116a231c463057e0adc5a74463857e2dba230cc1105662daa221c4430d2d0ffe22183fe88bf110c8ac44018886100222ec443210910b6221842c88b7110c8534429888610a222cc44309a902a623080a888a3118c054444f88be02a2226c4c90151112625f80a8888f15fc054444588ba02a221dc45b015110c623380a8885715b4054442588a202a2211c44f0151106622680a8882f111c054440f888a02a2202c46b01510fde23480a887e7119405443db8d2202a21ccc39d09f109fe817827e872f45ec4e641ff879207fa1c7c3c91225097e2fc825e84c719d4131430b872e0c2a1c1c04b13510dfe2a889a686df1f3c0404285850a1f021afc3c70fd9098e029826303990d6600885da81ab00ec06a8a00867b1164054433b8aee02a2196c25d03ae16142c08416863708fc1e0839a8297052c2e985b90bee415a188c6bf0b710c1e18384ad157d0c1e05680af16a101c603880a88237046c81142f189c61e4c83e90130922289a16ec09d02fd0b5648188f10e561cc47a441918d12019c0c8420586760e3c6e34203807e3594810846d288608143448e1d040616c416a8e8306760b7499442d5807e3594810846d288608143448e1d04060bc416a8dc685e3032479381331d1d0b760ac911b11c2102495380a285ab40842369443040a19843448e1d06760b742048e83055a0b5438742dda1f23a0c15642d583423c1215fc2c3057d0b461688b47057a2d9a168c2bb05862efa151c0a906f201f415142c59c0a04c470542bf858e0acc60a42b998ba4892156c2ad1cda04c40998da0856325dc14a42978d1219f40eb42958732122c05442858baa020213fd00322e60a72135c4230151087616082c70d01086e3ed8723023e3da44e14173847e1b8c07880b52059047e80a87d50233020403d84c50af9045626880a881ef2bc430940dd8b5a13849d440ab879a40bc4ed82dd21c21c12036d18900d902762fe809d0152037425280f701561e9c3a283b0815703dc06e84a5093e129c37086d7013a02a40a480ab0e2a1e9a055c60f0d321c640a487490f4e02ac2dc868703ae0a84016820909c2162207bc0dd0dc21b5c2fd8d8a81bb0034055800d013a02a421884330bf605243d392db259a1e3c06e854d22961d2c89c80f6815717f444987a6801b0034055809d015204543e9874b27da45c208ac7d30156003408a809d01521c8c0a481ad01021ecc1ba88fb0bfa1f5438d87a7259a061c138874d24f243342f08f2f0d321c5412188fc822b0b3c11f940c81cb0f3441b8d60801b02ac0b9809d01520394391800d081a025c01a8483031216140d680810f660dd437e88fd060239c2006c0a90d321c8c1e6821b106e047c08c828503d20454122800c843702a407285fb12f213942ab85850b0606b404087b306ea35bc37e88fd13f505ce04e80a901ca17ec0a4825d03ae2cdc24e84a30a8a2a944bc40e58bf60f34016918312b605d2055c09d25b602a204ec7d3013a1f540408372813b02ac04e80b7052902ae10d809d016e05ac0728173043a183c055421d82d602dc22183cd206e40844f582dd21c2276c667833f0c52187434283950fb2183c13f877d136a0b441f9417388860a8c81b860f0c05039604e81730436110c39183cd029206b404087b3043a09ac07286530f4e4c0c3a286ab259a1a6c3aa913884d702dc0a49039206e0b74870874d0d0a149424d84a10a7a112210ec44305460b7426790e08437086c221809d21c208742fd84ce84370b4c16a8377088601f410d421d85aa0b4c221807d013a02dc21d8377043507c678c81f11bc1086e3a580e581ca288204ec7d50436110c15882dd079a0524135829706e6087404e8080852f086c158844305ba09ac38d935b052d09ae221807d06ee09aa158c21b1242110c1e682cf05a601f41bb84430ade01c46ec858d013b17dc0bc809d02e9086e1e6844304360b4c03e82d506ee0aa42fd93e302920ac41bb810b097e031415c84430d2a15fc6ed8dd91d5e150489c82a28573258c5b442b180e2366a151d2211baa11447a6421b879a4f8c10d811f08860ae414bc443229209ae19d826a8437086c3ea837284370f349f1811f08860ae404082970436418c39f82a08437183c10d4297879a4f8c08f82958886452213fce151c3d09ae6e384511e490976244821b0151096640d874081671ca42b8876711be02ca105c5710c5507e60a485b9011605d20ebc48512a602a20e5c3f7015106d629d859b0a7106c611b87670ae226cc3d787ab0cd21e143c3861b25d620f437f827f21a6012c0e541a3884a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc0a485f70156082412e81d7093a44e4552858a831b020c036c09d0175003606082a900fa00341b8809b0dd202640a2806d02fe17dc038818d1bad01b6030806c831b355420c8423081e37646ed8dd526be1072006c2a900fa05140068d732072183c12e400d855201f41bb809b028a020c374873f1c1a442c355867b0cf205fc00680bd00ba01c46de8dd71bbe378c6d2844904e60cd42988262808b011416482c3159905c61e685f71e1d0516154814482db0aa41e680e502ea50642fb808106e208120a2c377040901160228b0e82672da41638cd2819b36cc37340c18fa6011a058c461056a2d4a03bcb5908c5014613a807b056e16ba027c07b028a0b044584047808e0b0c16382bb1791011e02382c105922d12023c18d16dd01161638ac08087314c1618b5c805f00bc16482c3171500be66c82c716d50096218833d1b9100060008ec3004a36b421880251b5a000476181350266394473d8ebd00863b040178ecd0f461e841ab8ec51d96221c83183e9064220f475591a906f20cbc0f69120805f010c0128dad00023b0c75e81351ca200bc76284870f4a013a017c02f00863b0403b80011d8600946d681331cf63af48318eab0cea10b4443883d069a04d472883e906ee07b43e18ec9070624ac7094043804a36b46b680011d8604d472881331cf63af40328050805f00946d680011d86010c02280471cf63aac7608ebd20c63b143d1802e80a3034401a88e100260214189823502d900be2208ecc804b00940588ebd019a00bc23e8ec500023b0c3d287a31d963b341a3834d1ca204c473d402581623af4066802f08fa3b140008ec3004a0d343d18ecc804b0334017849508e23b0423e8ec51cf601440128001019a00bc23880770f86156c49040b1819a00bc2388ec100023b0c0588e51026239ec23e8ec50cd605c4443883d1d7a043475580530f460fa476683770f8607b476481c9070609bc46c8e1281633af4066802f08fa3b140008ec30f4a1e8c76591331d99013e8998eca809305e4040402f819a00047618ebf009211dc76286410f4a1e8c75e8ecb1d9a46544328e7b1d5619b402781311ca200bc1908e611d8e125c398821103da110c45e88bb117e3fdc060886107fe439c0e4845909d60cbc13780b100fe041c1b98e1302ee4d22108c0011d86033402484771d8a1e9476587a31d9a3af48ca8e7b026245d4728417180ee0334214842d096212bc0298e131d923aac14d903a80930004066802d009239ec0b89182809300047618211026239440ac914b0f06256c1ac8049010217cc3ad4211800203340b8d3851d7903360008ec3019a106476041578be60bca066d18d00b60004761867b1d8a113c8b08ebe80ef00042b88ec2807b05640ab40018c1e0002012c8731d9212bc44540019d7a033401e8ebf06ca000476084751b5a00941918ec50c8201dc45e8ff720fe117c24a84eb06ca11d46d683451cf615242c44077819a01dc0008ec106463b1401e8ebf0c820d940b88ecd0a8e0dec4398ec90cce110a0b8c3231d8a00f475f864100ee0d9433484430f3e1c8c3988ecb20623b1a066c36500023b0423a84a080ef0d940008ec108ea36b401e83231d8a07b45c7829708ba149c73f80671ace21cc03d838b2009000603b803d1d7e0c8c21081d70092256c02a83231d8a19ac320836503da01d40668211117a22ec7fb80c10106004c0008e5d1d924b0c4ac826f03923aaa000c1ed1ada000402880530ec241fc73d8eab1d8e125406b90f104ca0d541cd8171025108460f683231d8a19ac32083650886131422d80531d56084475e40cd8cd6190444088851fee230c22184cd0b1213ac1ff4077807a0c8c21081d71d7e0d9476285290b0601dc0f6807300ea03341ba808300261f9c11943758cd610b42148001097a13144bf423389ca0d941918ec50cd610843208881110a3fdc4618443072e133483f80291ca203442bd40cd86463b14335864106ca384c4628081110222146b78ff7118639442218029099a41fa03bc3650b0600f4191842103ae3b143358ebf12b6384c02688c51102221c41e802d1dde3aac0c5807711ea020402b81071cf6394475e8029019a0dd43f2832f1dcd00f675e836508f636b42368ec1008e0c8c762866b07b214a42c1842d110e20f420084a1094e08b414d8d7104660d241b58e7b025e394401e904f12461f9c2af44a78646359c7558b8f22420cbc0408374894336b422ec0c51c2510061b283231d8a160c439807b261a1d321ecc36508f636b42368ec106463b142c485130a223944765812f0c7e39ec20083e907b110066d680471d8a07b411680c51cba0d247098d711d910f661918ec5228e0f621b2c36506463b141fb8dac86cb0c8c762843b08463afc760908f06ca3b2c1ecc79f1d990c8e75e832321ca36b2191c60f06463b0421283d908f23afc012804700f6133426280810942116c4408ff708ba1004323864b09d63b1c8968eca894319cc337915687b30c8c760842508f23afc39186a5018a384c1ec873f1d9212bc6c0888310c2116424b87451d8d0f6633786751d92359c75543d382b228ca1a2d0f906890c8e8768e7b08e610f41914345825e3942191cdad088a04bc75f911f1ca108d61a28312832b127c25084a7108602041d983a30f661ec41e987290ece0bac1ec91650646) (ReplayFast.packedGroup 6 0x88c30780248483090437987691bc109061428d3b0eca3782119c233044608946eb42339b96089c792421b884a10c43078f7284330cf4222860f1bed08463078f3c84131a8c08a41af835e344c3668bea83ff171c30b41f78af233320e4c96d06f107169b69406836746848a087ca835f1b2c3648bd68357197469d86d117d1023604685b8804b009479a84451b99067e966876c81cf039c08f4195885601c409d418d813e061a0bac42f00f505ce1f4842e813f17ac262809e82df02043ac414592ae05120b6c11f0c3d05160a2814b87d204da0a2c627028a1de430a87bf0e220ecc9474145828a21444cb861e828b26dc4198fb910f104de37e830100fe23f47384133835616ec199412b89ba17642e787671fa246f447980df0fde062428f83db11b5046e11f9315048103fe0ca874081b31f3430040d58afa12f439440c1843621e205bceb307aa0e8c3754041879a18dc0378dc7016e259c11f8040816f1c2431b86c10366261a05ac9b9113502c62f384bd108502ae3e683f504a6374c86e83dd124221a49de8f9f0432229497c80b28143183425e85de81070bec1cd4037804e0aa44b38757039e487c12280a121e200dc116400b801603ba03bc51726e9017606c83de8087030413840278086017405582c30576009c023813702f2122a013c0ab058601740bc80770fa6009a03bc0ab00de0b1c161805d008601dc0a4800d055202c405a8fbd010633942ea80b70721020e3ec8c59074e020a05ac0b100ba02ac16180b50fb2063466a40b5816202ac16382c319ca1bc432e84bd026502c68ea8042815701740218077001a0aa405580b102f2295405a8b7101aa08fc1e481490735035617a88d316b502de19287c0816b08fc0a48fbd248202d2058c0ab00ba011c05887d916e102d65b384bd16d102ae02e80c100ee0524006823f1dca01740bc82c900861f4c52e86f311a605b202ec27100ee003402e86370592051202ec2c300b9010e03b800d02560b0c021827100bb27044b7404382560b0c03b800d029202d40b7817900ba2a142e78fbd1322010a02ec07702de08fc05a85f702560034154805d015602dc09083d6816f003403b819f02f20b0c490842b08922a0c18c8c5080bb04ac03785d100ee05e405a87b3001a161c02e9043024226d407f80b702360de48aa80d50296268c58181fd215a376a02ec2a9001a01dc05a816f0b0e04ac11f82c705860f2413f817502e6017413c84bd0cb905ce2c38179047e0f240b981af082202647868482835f3bc44e490b50409067e0a48fbc82e708fc1e4814906f24bc498a817282eb0b0c3e9813282df02d409582bb05862f0c0bc863102de161c13c82d1097a2f020b7c449178102d609582bb058602d402381378fb22f2a05ac12b058e0b0c03b800d02920aa43e78cdb19ca3ef40378179151631645ed80e702a205e45458cd518b2063407385f707922064407813d026e15840858175016e02d40b7809906f20e3c0ff84471ace4cac8568d72831b1ba40b7c4bd199504ae058812b02de1f3c5b8416f82561f4c164812b016205b63e78b96825702c403b800d055209c430886370c6a08fc164812b0651052e20884092169046e2e88ac71f4103fe090816f208602d405b85fb0ba216048bf811b21c2245c10480ff247102c603b8149001a02c431b816d008e052c02e416d8fa618da0a5cf691f7a2d6a058c077001a0b240588271028b270419440b1859201dc0a4800d0fa6011c11f817914ba3da477286f280ef01dc3e988e8810715e42b9405d82f2009e52a82c71511003601388e904e208fc006816d03090036013826512b60032013c377001a009c060823f05520f3c020c95b2831009e3e98076801b0aa400688e904e208fc0e48185281a040a006c1450106009c00685870082052c02e8061017605ac058405d8b0e020c2418411216a05e4857805d0161052e2c3840909060184036c08300da02f2020c145001a009c2c385d10106011c02084090132120c14a8061002646c4270892b286a052c91691512025010600680270b0e0102058d119055900a60ac82ac804f009c0e4819f0192009c0068dd9016200a46ea8295035e07dc0a2818d005e416427740b18af202c2014c49d001a102c06480291bb205140e28083055207dc009814b09ce03642728da5124214bc6f18b7301e507de0a280b702fe026c060419f804e183c0e440298132025c5a182dd008d009e0138561005201060a290f9042100a6063895b2296015c1e982c4804f031c00680270052256c71f402988ea11ec23f80c712b600b48a58e3b1c7a3904777804107a619ac39b86411c5238140fb80290a0a110a013c0c9001a05146ec90f91b42067c23c846d1dc64c346ed8dd71b5e377401381fd0c8640fc263419f8192051415490f91b4200346ea80290466376c0eb87370c82149c6de833f0cda110c4bf88bd092e3fdc4178ddd08be35e4076819f1b5d08ce06482a9028a49840068e0d046623a41388081030a0f3411f8ff51fbe09b439d8102846711cc6eb80830b0a181c3058921106e36942988de30cf249e43de84930e290036119800c84cb02041b8400d801a098e226844910dd08ce03e8145001a020c88c860f06ee084641b82ac801b00340e4d2fb04e1003603e82a90ba600340238077047e1ab40a2809b0132)) (q (ReplayFast.packedGroup 6 0x109c07581a281b30354077801d030e01440c987cd00160ad41da80ff097a1264a0480d881ab00740c381930e5a026c06a40ef803a061c02881930f9a002c15a83b5016e21a47cf924b01de4c6497985cb0e5a026c07f40ef830e01443e686db0c02026c25e80fe8017002c455405180a249fc08b811d030e1fec0814051830e01ec2f280510fbe05ac00e89ef124215c400e81930376040a01ec03d1cc903061268e96810b18d4073806f010a0b1c060807a810b32bc6e3401d825a010404289e70166020407787df026e1f0c12b90430662007209bc0b301de25bc03d82c907ba21ac3f7812d0fbe178c04092eb18121e1419884cd029604dc394414b816603bc03d87df025a178c4b782c907ba21ac3f792eb18120cc43c28921099a41ac3c287ff026f1eac40390d8810b17f4059807b010204b40208085049a04dc36e814b0dfe4bac60485a10cfe0cc42c4863b0f1a06940d3819704423d843928f5e832f0cbc0cb8f5f1dee37d41a58f1b0ce241120cbc32f0e4a199c7b08ef91bee0d2c8228f1c8297021409b80b300f6020409686dd01de093402885fd00820cbc0a5819725d630242d083310b1218ec3c681a51ec63cfc7c28efb0696234478f89371bf1065e0598085026e020409686dd1475052e1268fd5099a03fa09bc0b301de1f7a042c0b301de1f7c040812d079205240a5839b010a04da0a5c12d01de02cc040870b05c6014402082fb032e052c97587210f023b7c9fd933f0ff6512a0cbc79906860cc49fc414b8bc6052475d93fb0d6a1adc9758c0923fa02c209bc351049504b60c380ef810205dc3e8814a81cb0e74406880f109e21ac1fc40b38faa06143ea80810166061c3e688fd0dfa03946e990430f32302424680a714821bfc09680ef0f6a1c2407691d10af239a447980c9221103be09b89b7140a03ba09bc7a9076a0ad44ce88030d62172c04d84a2825b264c3758779115603b415a8e6881cb02043ea81870f9a1bf447e80410b120cc47b2812d01ca1bac3bc80ed02b239da096c2270d4a01c46fd40e5924217f404080e5025a1c447e68fb1076a1e143d380ee825b1f54490856701ca02040c387cd0dfa23f42c483311eca010409985e91f02097411084bd095e3d043ff8f8b056a0af404d871b173d039604087d512322482059c723035a1ecc04087d506e623f437e81371b0e02cc0408723035a1ecc3ea883881671c8c0d687b311fa02cc3df85e90e220ecc51484bd049e1ffc04d86b0816726dc91a8850811b43d40638e2480930234188404182f202040bb804102f202cc07282e70f9a0b7c024809d1ba6010404e809702f21d2c4c6813312b645c2072c04102b202cc86d804902ee05e401385e1000203943e6838d06f204b47328409247204cc79284b11c5609dc4ad9290825b0de44c240e582ee05e405990db004e000403d84c5071902ce04d8040816317f42dc40498082026c038807d02ee436c02483791b5d01260bc8449071901060248177008202c4821812118121e641bc91ce816303940bb837902f202c403789210082009c394874101fe09340cb812d1b8e36bc16f870b016504b60bc817701fe093409640b38166094a072c17902ee02c41bc80e500de010401381e507ba21b4400825127da0902128cd5304a2371c520874b26f60d6c9ff4251a67e23aa120cdc71baa1d2424b8ddc83cb05e40bb83f4816305e4058825881cb133403d40b182f202c43e68634816305e4306869d02ee18dc01385cb07ba3ecc450404182ee05e401382650e4606b402086370d3a18341288644808305e41328723035a05dc1b8802700de0104058826301ca03541fa83b304d2371c16f824d132a170c12081e5284d09a60d684ed25fa094443783bf0b8509461d9899481cb05dc0bc82510e82009c132804101621ca41ee8869109e0bac19b8723035a0394362819704d20c243ae876b01be0e043ff40e584a20f3402085fb00de09940bb8371004e051c12682cf047e09046e380e511ea31fa128c17902ee009c13280b10e4606b42e580d507ea0ecca04404182f2099439181ad0f6605dc1b88027124201041fa88dd016e21ac40780b118ca035449f81330f0a14ac5208f2480831c8c0d68177004e09c402082cf04a109c61ee886b101e02c4089848884cb05e4081425980f6133430642518d820e1412c40e781ce0632120c58501fd08ce883845a8433045410c42259422420210dca3508cd08267918f25082e3c9a063c2090d421a8c0638219889a1972063c6a1041201ec32986510d4618742248219018e463421c8b031a5a0cec0388240818f086432986a1041201ec35180c70466088c112821b1ba908ce7998419046509063078de68467183c79a40c784321a8c10486a10892193c329807b0caa031c064823304822fa41288db11c92385a120c2090d420aa4329807b0d461124328809b1faa2aa469d83af25464e0c40f880d11f244147e88d2d0de62c0c885836b08ae329c089819484673ddc20c860f1ef5086632786a1041201ec35184490caa194430e863b03da0cf4222840f0466031c1208265043246343078f7e848309048c690e11b29099624a802b04a211545f4883501363f5443d8aa91a76475420342418c1e3baa119c6a3081e111432786530d420824328861d04661114224807b231a10e45818d2d0482) (q (ReplayFast.packedGroup 6 0xfa41f585750ece01ec21786d920de13343a7400b809e05dc04f811f0606039c1e1807b0142114c64c82b707d6001c9f987d102ee027c1f48e65001604046c6803b04510286081804f07d61f440038177013e047c181814501ce17ec0a4807b05e60fa42488369014201e453380c1058e0334322812b0c690336357809901ed030673280992139028618182c1018101e637386db2056474a027c07b0fbe02040c28187000e040c326896f05920f74434884f098a179c2be85e905d61d7a01ec15f0302061400bc01707d20f8c03d83eb0fa205dc01e804f021e01e426285f900f602042be860105d647dc3b385e9085e137436a823f241a20b203cc3e900f6114c15b80ad1e5a2364715403d802e1f442fc83e900f6020401e8c090f321bfc03c8453056e02b40508ad9037a0a04423884b1f3e20a483c8115194612e2050c3bd015a01ec15b810b0dca058203ccc0907d20fac0a38821127a01e474182ae80f31e641f58ad9156a48540ed914b0409013e03d801d898a179a00bc3e907c601ec1f5803d0fa205dc22b8111002e04a400e8f2d056e114c11f80f904fe0ba402785e70ae20924877404f82223ffc59c880b12a204ea00ec12908ae044403d80811e5a0b04066872c802f03ac06c83e907d61f4400b80a1003a03d490a89730f861d5a00ec32f03da115c088807b009e114c96c80ad104e0454262884901aa0d8c74680790e021cac00e8e9520ba3a4206ac1bd042a0a043958e9480f31f0c74c401781d605dc508805700f2049c17d80d907d20f8c03d808107d6051c49e80a1002e073c8918821246e038411582d4802f005c1f1807b009e235c2299049049602b471b86b90e4e38d2050c0d90fa2115c03d803d0142114c15b80d481d703643e8845702220fa404083eb007a05dc6d28129142203ac0e780a1243103ae03d8dc7056e114a06cc7d108ae04441f4807b01020fac0bb80d911ea049c79682c7043a0adc34e86350d061d9c11f8ea30136232206cc0810fa2115c08885ef07d201ec1f5803d1b8e0b1c10e869d0c6a0ea406c40d5815a1b9496c40a18136003a01ec17d014201bc3e8845702ee053c01e80eb01aa2414088808106da0fac2ba86d904aa1d9c3ea817481ab00f40be806f01de020406a40ef820e0fac075836d014201a40bb9041040903563ea80d481d705f40bb80a1007a02043e880eb0186115c3ea807b05821cb437382470db103ae0bb817d014204a445a8f2c807b0fa407582d700e201a40bb803d0d4a0a94102403d85ae05f404080ef025e026c064803c81df02840bb80ef0252041e0648f2c81df0b5c0be87d100f6028403482050136003c22988d7056e3a3a075c17d0142020403787d108ae01a40bb89050cb61a7431a85ef07521f5403d83e907d6036610280a70136058c30692e71045028605080d90b0601c206cc17d01021f4437e88fd07d20fac0648f2e814305f403780eb010201c406c8177269e415c050812d020e3a0c077412d89ba48ba07fc0611fd903ae0be808107d60364075806902ee0db407f812d026a466411482310076484a09ac36d07d601a40778123217a42ec0e790c4825b01a407580d902fa0fac04080ff0fa205dc00780be81ff026c0bb836d01fe33cc3fd809700be485c63840ff86da03fc01d9213054903fe1b69199045103be03483e9055903ae0be808100d205dc0a380d9269e20dc82b80bf07820fa42fc8c7f011202ec030855712460ab206cc3eb00d20fa406c815907d903661f483eb02b201a409a82892651035603d87d10c6a1a743b383eb02e61a02065c2b50592310a05bc0c51c8d02d6218833d1b6207bc6df40b18862106419e8de481571ab40638fdc81170c14604408582160c12028c999018e1ab201bc3bb259d00760298464800f001c3ea80070fa201ec00e84c50c0100760038177013e3da408f400b8102047c7b48084800f17f400e81870082064c00389e7039e002c028871b0f4e0b4c299879701e6031c01b80aa80a3040c005c00b0fbe001c2fe801d1292067c9e3400b800e061c048801d00821c6c169921f26b61d5c010839502d646ac3fd4007830e001c93f811d022e1fec003927f021600740c3819300a21f3400589ef12420104099808b069a0d6c2b883f5076a0ad405b886b101e065409d86a500d2075c10289ab045d022e00e89ef124215c4975805126c2290400e818713de04cc003927f0216064c3e6800b0bba05241fa82b507ba21ac407813b00d207640eb8ee10a0202c2003c0b507ea00740c38007258627bc09980510bba01042fe83c90292032c9b092eb0e2e1c4c067851b05fa41f404580bd0c7207541b340cf80321fec209933f03ad032e02880b5030e1f344c9801d03261c243b389ef124215c43c287ab0136238c1708801019502d600e818700a2064c3e6800b056a0ed405b886d1002219c42280a7008207b44f7892101de033c4ce82370d6609f40c580cb049a002c15a83b5016e21ac3f788691f3e219c42a8845016a1b3c0d888a48197029c00e804113de04cc96187fb01964cfc03886a522e1033e077801d030e01440c987cd00160ad405383b5016e21ac3f788691f3e213c4338889108a27bc49080d5073a033c06c809b11721b6c36a88a10ece17b42b885950dea1ebc3c287870c7a4bac37f8283122212dc11e823b061a) (ReplayFast.packedGroup 6 0x16dc047811f07d6467c1738be5221e026421980d7002504966f98fcd08cd040e10d83070af2140a07cc08f200503be0c78124815b10c409a83f30a5e36a2045c03b0115029e25e8102811701b404580a702fd022e0538049097a022c69d8b2f0b96005407c83a3076e02b422b899f13e603bc37988691b060302056c049097a029c0458b2f002a03e46f98d3a814f01ec045806701f2012425e8aa927aa205c4348d3b07124c8495e8a0318622fa4095800f194d022e2668049809201b407c40498cba1314689821905920e8c0b8816f163e0edc9d988671f324a2c22b808f013e344c1d1865d05924ecc43388551f320edc030814723b2342c26e887f0116029c0568c1f079e3b840278c090f0a325c3e480488117058401b810b0116325a0b8c65d098a344c1d182c9152e05bc58f89ad276505be32e84c51a2601ec1f38a96825704ac25e84cd1709054e26c80e902a617244f1416d851632c40878b3a82af334c66a86cb178101761718b9b00b9053604e829482970b9c4a282e4828b358c0bf4137893a035209ac3f308623802096c3790dde0dda054c22d1722337c9c98c3c80bb017479b8f3b0152373a08cc09f01122352075c11901d502c6058812d1bce103c6f6412d884a11147b9412b8cba13145bb412580320f840ef411f8f86404a08cc3f308320cf47ba40b58352031c1174025804a02d46da4107961613145874103898a1972080c05f029a3f5a07cc0f90cba131466140f9899a12f466940f7813e00440558c2281eb2d0c00440f1813e4e8a077c4bd099a334c69d8fcd1a5903ae0758f7308463de2075c40f08763df2003c95d000d039e1fd800681c3084400340dd82e2001a06dcf15000d0366201800681ab055c00340d3824a001a067c191000d03368d9800681832a3c00340bb89e2001a059cb03000d02867d08006813f17cc003409d8b02001a04ac587000d023e2c280068113174400340878fb2001a041c7d3000d02062fb800680f705e400340798fba001a036c7d7000d019e0bd800680c7182400340618bae001a02fc5d3000d017602e8f3508a2373202ec405089e3722027c1c7000d010600385f518124e342d04029800e174c33b91271f261c8200bc0d1046a00d44c74005800e051c0bc823f002a005c0208005009e452c04d8095124a00a41e380828053001c0f483710252187401482970836161c20f404f800e005c02c8063002a01040ed837102f2183c02f4005800e010400b801502f2001404d80951dde013c02e81db00c60dc402f858503360a8a02ec007009e34540f4861d0cfa0cb2027c52700ce3452002c007002e013c002806700c6276449185810b49013e49280d301f101060038017039e05e40a383cf14ce036c1a780410616017480b860f009d017600385f52419010600385f5241a419200bc007002e00541b9803d008205e40a385f514ce017402fd13f0559017606d812920d235ac80d404f800e17cc2eb81470b4a03fc2dc4041807a005c00a814700820174490804f05960dc447a914b00b62acc24d405d800e005c020823f009e0b2c8a5805b0b4a0f3c2da404f800e05e428a823f079e0a72020c00702f23564094805d07be0b2c2f99057241a0a8201dc7cf000d005e00387cf000e0f1c11f81790136023c007801707720b3c07882ab053a09b44ad80bb1aa601840eb4017813600540078379011e025400b8a2715b1005e0038017028e05e400a80950136003c1bc8a67047e0f1c01d8363007a0ab49f287c3054d00f630780068077001c17d85f52306281c1a990650c1e1c7c5f2801104b9008624381ca803b27240034017800e00540bc913e802b05f400340118d5a031c353400ba5be4c92004c2951c2a2e3a003c0090faa0614003808106e6002c0088d910b1a01c43fb8dd88023061c020800901661774003808106e6002c1e885fd02921a9400892d502d6005452087a725d608149f9871300e649dc06e85b90926026c7d28242802b010400390690f7a005c07c8014802f41a402083d10292005c35282d9149a078c85c401782d64b541e885fd04961fca008c0090166061c2ee800701020f442fe814924fe00440fc808901b60e6a008c0090102001c1b98187008200442fe80170f4e02f200bc009030e0104352800701020dcc005801705b229344df927d2171005e0408009000e002c1b98041002202f400ac00724f21ef439181ad0f664b6c04e86fa80231a9499f806100be31c411789ab03ad002e040800700121c8c0d687b3016613742fd800b0b060f440c385dd002249fc29081f909fe0c5403080208023052426e85fb0bba16e404386488017052400480b309ba17ec00381870bba16e40ac85a9145a002c41b923b0f2a1e3c1318041091e01b434d8011019d002e04383d124fe22342a580971a510026004896f02320054003807b103a219c42a800b12420d7400e4015830a002600b80e7001602040b6803b007a0aa403d82c1056e063449087d1078a05bc2298149000e01e411f831b02664f5c0278009013e035c17f879d0029027e0a4831b0bfa0a644bc400980124dfc9a0801587d239ac00a8e72809f30b4938403d8102005c0b680e7031a002c49083eb07d2060400387d11cca1dfc74781131ed220ca01dc89d002f005c0bb807b098a163a005c081001600f402787d1090a)))) (q (q (ReplayFast.packedGroup 6 0x2c31081ed056210340a1825d067e0ddc31480091c2a370492881770ae200348b99005015201943f0400d80be027c178400b83da004400b803d00da020c01a801d01620974329840d17ca1aa492d800d005a2dcc0058377008638546da8047004a02fc18b85790435011e1bb8081079204b431c811702420582021c37700be24e41e48d63222604b201ac017007a004412e80831d01002e0f683790372002a018c063272900b60f6800d06ee0de493381ed21350066002817e801b01bc006832f002e00440f68dd70032377c01684af1b8e1cbc1618cd28033375c0f680190062359c102403183da0cfc77e800a80330b94149829104de00646cd8dbd096219d411981cc801b005c00881ed001a00f45f2400d802e0044006806f1bad00360f6800d002e01bc016c2e5092a377c257866f0032116c441886108b21cac3938ddb1bba193c8a7804e8033014c0268dbd051e366a006c1ed001a50c400bc01703da0064276927f03da467a00bc08303da00b403e8019002200c401e8481081200d447a812709d2497c02f81ed028e248400a82e5057e082c00b87c70d75005e00b82d480730ebc6724035805a07b447a81270032141c018807d002200f4276848108120ff401c8eb7006900e615f82b3187a30dc2b8801502a629aa01ace311c1238bc2968920806307b403e8019005a00c40f6847f0072453c008804307d207b417280351241010e016803103da11fc01c914f0022126c490403983da112a018c47f003207b47f380290c3a1944327865503ce4cac4ad914b00ae1e0c0368135057e072416d402d83da00440188fe7007201f4021802d0c9e169c8cf8ce2805b467c01640438d321a7c0504039806207b4871403183da00c4047807c806307b403e806d002207b42408409170200644ad817f1dde026c70a82df1686040c48d401983da00641f5803102fe026c019c08305cd00c64ad80dc8033006401981ed00fa3bbc9f2840b137900660f6915b0022006401e848080333f9c00c80310c66256c1508d890cfa0f1c265403192b6452c02c82a100fa015c32780cd08fe1a7c08f87c3124201b4023820a80330064018864f24dd00c631992e112f6256c15040198062195401c80190cee19f49f282a0806b0afc105402da29e156a012c2a1078e0a7c1ca82451fa6275a00bc06324f500460f68ef3002200b40338035013200940f6804305be00f414a84090816127425280ef0b561a143448435010e4dec3bd837706f20f1c09680170391010e01e802d00ce00d404c801103da0a5420584a50e9a0f8473f80f4805b00440128099006a019c01681ed05ce010c047900317e9010e0088035004a0264033802d052a127492e81ed05ce000402f8043019e400c3448e7f1dda00fc5528979012205fa021c1ed05ce010c5c7402d83da11c423a802d01c5019e0f68ef3006a00941074035802207b421e867b08de00d4050864f019a019c1f483eb01fe0812050c05f014100d6008846f0cf60264012805f03da00d4050c0191f261b5c354403588e611bc21e81ed0ca2193c34f80cd0b4e0284173800b006a48b4a018159039100d6239864f0d3e11bc06685a7014210f40f682e70016124401a825f06ed00d60f68035012e011c173800b017205fc09083768143124421e81ed2006149c12f8035008e0b9c0864099804a004402f81ed0132024c05081010cf611cc36f85a71f26006406b900304be149a06bc4730b4e033421e809301320514219801301ae0fa41f5800a81af194400380e70d3e16dc049809903da097c1bb800b1dae0b9453383cf05ee035c34f812b06821c9c40441458ca2001c239843d013607b44b2922d028a0fa40b84145826605fa09ac2e5079e052a080c1ed1de605e4050c05f0022026404981ed02f611b4237849d007e009480193770ae2248201fc09f086635f2012c1ed014238541308011007e00946a9806d013607b40a28376815b018c08040a183da004401f80a1086a00f47018294814300440f6803f007a134c0ba403980be00e201fc05f0cf611bc32a8019007335e47c9402583da3ba401e801103da0a54101840b1c0e0cfa008c03d002200e40f6807d052900460f6867b0d56195401c80250e960042012c43d204200f4012403983da44dc01f81ed287a00f40f6817b20424ddc05681ed02f640846a7809f014200e42a6913880734ddc04f813521fe00e43d081f28143027c2a79138807f07b40bd902117ea40840f6817b067e00fc2a1831f063a00f4050816f015b450483680ad124103d60f680f482df37040b78f3a82f7016c8c74179807a0a520bbcb8f13a21cdc0fa4175a2960a52000c1751b5e00041008ed482eb05d46ed81fd1b8d05d60fd8ece82e7089c1bc40b1890602c20b8c3d3055901263918048821b02e4086932882df0fcc1fb8dcc82c313a408040118cf600420a1c621028505360d781aa814b07746ba80a48233027408c413181ee0532097c7690ece34ba095c64f0ca2194c32a8edb1ea63db424b833910fa1fac098812b1bc203247978de1018a391482f8e8303e23a8c939824d0e1e04bc73841318ca619447a9864f1eda125c32a8edb0056031c31d865d0e6a1c9c7978f6f0262378423b90a11eb63bd478c4131818a35dc722412b8ca2193c00380c708fe3d948cf87831d4604c473840d78922) (ReplayFast.packedGroup 6 0xc62578010804700440188023014d00c60188799002a00440af844900c603fc89f8cf30ff500c60188015002217c40ad907b021e208c4128f9f101e00ec0088063013600dc2bc813b01920f94090895f00b900de00881531182053201ac1471dc900c62628010804700540af8023013a051c09b80aa8043057c00a913e802f005c00dc03b00b9005e0a393bd0e060714418801706fa04ac061816902ee00ec0658fbd023d005e0888017280d00460369071028e00dc00d815f0042020400c9245264220c41db8fcd10d2037449080871f3e0274033813700210086031815f004200d40118030806b0084032801b0f6600dc0778bc11242011c62887670069011e838801b0f6615c401b80ef1782051c07e80350eba05d426b84df13a6002c6448e6716d100d61d687b71cc623b41c39322804300dc0328bc10582006c1d687b301de057c0fb8ccd220a1d9413d88ed11e62da444b87ef004200d449085ef022225d484891e31912370c6284035803600dc5e083ad199a44144798891101e171c0fb803518a2060c0768915022a1e1409c84d7011e02140274021817e0384564802102da38e201ac01b006e2f041d68ccd220a23cc40788ed1f3241c413d8b6903ee011c01a8c8880cb41c40a380370036057c1db83a305924ecc8ec88691f3e01e40928be300ca24844fc931d0b2226c4085810f18de30ac65082f5038101e608a8067a27e025420480a90a46169c3ae86c3210d00de01b815f24bd006e0c8801b00762aac5f580378136018a00dc03b00f2057c66a839f277a24840ca801b00c6008e89f8188803701e466a839f03222aac9de8921032a023c033897110d6203c434888f10ce3e6416483b7049a057c6978579016e008c0ae816d02f6002c5c3801b1a5e15e47938f41025e31dc1b58036816f34bc2bc807919aa0e7c9de8921032a023c033897110d61fbc16483b7049a057c07380b71e4e1cc439389c5138e1ebc79d8f3f0f0a31dc3ae867702ca002c5c382270426031c0ec80f3017d02de03c8cd5073e064455593bd124209340338d2f0af225c4435880f10ce3e641db815f01ae006e070801b006f32a401ac10f006e031409d401b832a34bc2bc808f008e03e437e8c77003604bc05b40238af20b247b08f3d004200d40b780d704de37dc78e82230fea085c0628f8307fa3be4369868f09fa008a0cac11500cd01e60c88079002a2aaa038c0710279064e0438be3255e34ba0c8c06d1619048e06e8ccb177e2a040e99262820f0ecc96b408393de001a030c14700c2123c091403f810600fa01ac0830069000604180008063020c018402d810600b2053c083014d022e041810680c7020c04540518106018c028418f81060d020c6c083124d062e04184368197020c06540fb810603ea0c3c083064d06160318ca28303020c69e417d81062e6a0bdc083119905e60418a2a82ef020c646417580c64ae20b9c0831e6105c6041866482df020c758416d810615720b0c0630ab1057604186f882b7020c53e4159810630320abc083196d054e0418cd8829b020c5f8414b810632b20a2c0831a89050e0418c36826b020c557413181062d02096c083161d04ae04186f28247018c2dc412181062f2208fc08317f9046e0418adc8233020c544410d810629aa081c083157504060418a5081c3020c17140dd81061972067c083188501760418ce48043020c5cd82e301c10046041805d00220084a1180b08157020c02ec4dd023204c2010c08300c6008402e83cf03650046031808323820024028808307a2004202fc083015500a627a817e800f00a400340398c3a194497f400780c60f2c20492e10f9614cc2d0879707621b7c32880068053020c93384090076017c04d817f0266007424080291f7a00e40b980dd0ca210fa03bc06300ee4b7406740f587a204cc058801301ea452a07fc08f02464f2207cc08f0f323a0c9e490ae81ef025413c40f580aa015c8dd40a5812a0292029c03d00a5011e1e3804681df020c0ab40eb879e046a073c083029900be041802e808b020c02240e3811e0ae206ec0831d41035e0418e54819f12040754089811221fa066c09d02b902e604a88ae815302540ad40a181062cba04fc083159902660418b968123020c5c54087810634b2040c08317d101be0418aa880cf020c69d406581061fe2029c0831295013604a892e808f073c3fe836b05ea06dc9db8a268087020c10c4041930223e201fcbbb196e1b445dc40398a3a02ec2708d8c806b43dc110870c802701d403980128063137404e8071088e0f6c08c80f71be900b61d08038804b12c489e40198106334a008c06d044a01f400480c7042a089c0088fdd06c50046490842b00fa0024113913502523a7449080110411005e1069284802304440898af9059205b2006c4e101b1002601e80ea800307b400581430c420024000800d12723852006c1d701f20ac2000c011001207b4005814300020de41bb834905f20d2c006926106be00c2006c00b1e020032008c00903da002c17282e7051a0a1c0df8018801307b4005814300120b941738267047e07b46a783ef26f500360318532801300f40f6800b02860cfc1bb800d0f220022006c00b0c4207b4158840d02860cfc1bb862f0c52017c0068f01008100361bc825d06ee08fc1f783c7036e16dc01f827e8013)) (q (ReplayFast.packedGroup 6 0xc06e813100120404000809b01f60f744348f9f00ce00440054003802204c400481012642172c08d8003025600143b381790302200a001c0110012040409893210236172c00080fd0006056c1d9916514521d74433886b0182215440787ef124215c41f88c650342027a001c0110002002408080fd02624c8408d85cb028e0bd44c1800f07ba21a47cf93ef0eba0cac8e583cb03c1000600880090076006c23380010006009c00b81010262037401181471f9a4c8417a818114ce046a00bc011103a21a47cf9287099a2c9a001c0110002006c233803b095208e4008857900061714012813115ee0b2440e80ed002e0452012c9b7250e01040954001802200ec00d8001095212542338027000700440018131136e04aa001c0110af20b2440e825b022a21a44358841109e223c7cf880f0fde4a1c3d7894f15ee1a3434780ed09fa1d7c1ce830f027a0bb41778339005601ac43a887d00061f8c3f5816703390006008801b08ce00ec004800114a629240808041250d000604d80110036119c01d8009000218c45298a4903fe0402000c0110036119c01d80090002008c0128027246a00a62628b30804f004400d808a804b00445838af903fe2b42000c0110036000408a800b88920282000c0110076006c2338579007a002c0008035004e0dac0148025277100a682d81cf01c20762013c0110036119c01d809f157a2b040ff8ace804b00d41b580b5233618b41bf806080170bd404b80350796009c005805723060dac00f919b26261e64861401f842a21dc0e781eb02fa419a005c3cb006a0bd40a3801f0016452c1b587fd03a20d8410393570f221e64803807708d1002e197805900b60154039821f001e1e4479c8f0b1c62002c0124027a102452403e80590ff9008e0088131025a48d40ad401f81c20744019401b80f6002400d8631003e00ec0048119026a040c15e92c112bd006e00d803b001201ec0a48023026a040c7e689b7246a0ed4095815b1f7a0432011c00900f6007e00f84c51545007e00d881d10d23e7c943803b00f600242628aaa803701ec004801b0231005e072839910d604e444a810b2576005c490401b898a2a0a00cc44900dd002601d8008801f004401380448013002400c83a1103a21a440b8151003e006c04a800f029e037c0118409031205fc006809301e9008e00c8009103a21a440b93d50091006e0048019103a21a440b92a30012131400c82c913aa34ba00cc00900360064031402189ba03643a980b2803300248ea801f01ee1314666400f8012053c00780190042146409180f702290086004800f0035007e08a80088033002400c800f255e006e2628cd48033003c5e191d51795003e00482c913aa003c2628192801f002440e8869102e053c43587ef001e04541d580df00c6005620480a9031205fc05d85a712421d740b885710f561ad49e8400fa7d2002400784c517d5003e004881d10d2205c94a8f9f0b9e4abc24f800f009a0452007c009255e0b244ea84c517c50026004803b002a003c00c81451202053200cc5c9203a207c47c928724ae047a00ac03b0012054c8ea805c801f006401d8009029e003c09586fd00fe063c0c68f69002a05142bc801f1cee023c490400f803200ec004800f0036051401783a4803740742bc80e9103e46dc47c92870131003e01d80090036004480e881f11f24a1c0988149102e21a44ea8a030196055c075800e803705142e781991212052a00cc011007600b4004880d101e205c4358fb7252a119c0a9814501ba052447792bd1ed20f740a18091025603ac0c34017811e1fbc44884fb09ae4c5c0b04015888e01c2004c019029e05fc0048095002e00540958f690076006c08f8021004e032c041800e8043005c00a812b1ed200ec00d811f0032053c0bf8009012a4b942e6808301b9006e15e919c802b00ec00c814f02fe002400b89ef124215c400a8869102e4f5406e840901ee001c08f801b0756037c0e18052800f0254003401b86d64f5406e840913de0f2404a811f057a0eac79380df01c202a405d80a503a2073c16684df007205ac15387970725005619783a1029e0f7447782bd004e005407b8199014500660a7817f002e006c00c80dd27aa205c40f886911f200841b78157144a4ba41ee86c3007e056415492b5004d008600b8019020e037200cc01b24ce053c0bf8009012a005c1d0840900324fdc435880f0fde008449084dd01aa033405689ff027d0086954897501be1d7405d4019801203dc00c401b802e04ac7b480190766258200cc03b02ad0026021803d029e05fc00c802100364704004808d00be4baa010c14f02fe006420a802900370f44099805104b9006626e8019015a0da200cc09d0155005e00b84490031005e00b80f70035005e06e84bd003100460368010802b047c067941f02ad0046586806d20e2005401189210042004487788251fd6208c08885710be2050426280171be6054c26c84ab2541008601180310022057c010844900c602e450381270039008649081110ae20f2c01d8015028e0044057815f0892018c0108095000e102405d80a91c1e169c85780bf031605cc0aa91dc8063008c490801102be04a408880310ae200f408484c502b500c60af81290f0a1f0c008803704d6025401885711d4d00de00880af0be2058c4128feb08d5) (q (ReplayFast.packedGroup 3 0x14243c287c300963d940da87ad1ec6192c72e400b8012000c93f811d0216000400289ef000e102449085710076025400a88e5102204ec034922c8013000400280950006018c204800b001249fc00780d10019003ea1092c9016100260008003000a018c0058409012a00241bb8133270900260018001000a018c0b58009001624842b880951d3a044c0ad84c514f1002e204809507a2052426e80891b76062401080ad091e002c0b5818501b603c40718929086624b44ff865f017a23ec887926e801749fc06988e0800b002408a80188007004404580030002045401d881d10d23e7c031801100ce00a2001c03b0022) (ReplayFast.packedGroup 2 0xda000c03d80630002000c00489ef000a001c0058133020a0072005c003000a000404a800913de24842b88409000e49fc08e922d00d2045c08583d1001604ec4058813112e239c0858409012a4e9403a80131b1a07b41b5801f015a41447a78e3f1e22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35437 : (runProg 6 (evenMask 217) (s35437,get4 s35437 0) p35437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h64 h70 h72 h76 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,Z4607,Z1008,Z1008⟩,⟨Z1734,(R Z5513 u103 103),Z1734,Z1734⟩,⟨(R u40 Z2440 40),Z6872,(R u40 Z2440 40),(R u40 Z2440 40)⟩⟩,⟨⟨(R Z218 u6 6),Z3644,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1171,Z5139,Z1171,Z1171⟩,⟨(R Z1865 u104 104),Z5643,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2613 113),Z7311,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4130,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1304,Z5252,Z1304,Z1304⟩,⟨Z2164,Z5774,Z2164,Z2164⟩,⟨Z2794,Z7553,Z2794,Z2794⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4395,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1471 29),(R Z5391 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2269,Z6474,Z2269,Z2269⟩,⟨(R Z2996 u124 124),Z7779,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,Z4656,Z1032,Z1032⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z7091,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3735,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1197,Z5163,Z1197,Z1197⟩,⟨Z1967,(R Z5680 u103 103),Z1967,Z1967⟩,⟨Z2667,(R Z7349 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z557,Z4175,Z557,Z557⟩,⟨Z1349,Z5279,Z1349,Z1349⟩,⟨Z2185,Z5805,Z2185,Z2185⟩,⟨(R Z2836 u103 103),Z7620,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z920,Z4454,Z920,Z920⟩,⟨(R u29 Z1503 29),Z5425,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),(R Z6753 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,⟨(R u93 Z1076 93),Z4715,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z5579,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),(R Z7122 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3797,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u8 Z1217 8),Z5197,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u40 Z2038 40),Z5715,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2731 u125 125),Z7503,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4230,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨Z2219,Z5843,Z2219,Z2219⟩,⟨Z2873,Z7670,Z2873,Z2873⟩⟩,⟨⟨Z953,(R Z4522 u103 103),Z953,Z953⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2332 45),Z6811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1127 70),(R Z5094 u103 103),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1833,Z5613,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z7213,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3861,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1250 u72 72),Z5225,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u109 Z2116 109),Z5743,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2772,Z7524,Z2772,Z2772⟩⟩,⟨⟨(R Z745 u16 16),Z4306,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1409,Z5348,Z1409,Z1409⟩,⟨Z2242,Z6115,Z2242,Z2242⟩,⟨Z2952,(R Z7713 u28 28),Z2952,Z2952⟩⟩,⟨⟨Z982,Z4564,Z982,Z982⟩,⟨(R u80 Z1638 80),Z5479,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2364 109),(R Z6836 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z4627 u103 103),Z1019,Z1019⟩,⟨Z1749,(R Z5524 u103 103),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7056,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,Z5144,Z1177,Z1177⟩,⟨(R Z1869 u104 104),(R Z5655 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2617 113),Z7316,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4143,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1328 u28 28),Z5259,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2172,Z5784,Z2172,Z2172⟩,⟨(R Z2808 u63 63),(R Z7567 u28 28),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4404,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1475 29),Z5398,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6534,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3007 60),Z7823,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1036,Z4676,Z1036,Z1036⟩,⟨Z1786,Z5557,Z1786,Z1786⟩,⟨(R u113 Z2512 113),(R Z7096 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3759,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1201,(R Z5168 u103 103),Z1201,Z1201⟩,⟨(R Z1971 u104 104),(R Z5685 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2676 u124 124),Z7381,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4198,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1356 u94 94),(R Z5285 u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2189,(R Z5817 u103 103),Z2189,Z2189⟩,⟨Z2844,(R Z7637 u28 28),Z2844,Z2844⟩⟩,⟨⟨Z924,(R Z4482 u103 103),Z924,Z924⟩,⟨(R u29 Z1507 29),Z5431,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6773,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),Z5062,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z7174,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3818,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u8 Z1221 8),Z5202,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5721,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2748,Z7508,Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4236,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1394,Z5322,Z1394,Z1394⟩,⟨Z2224,Z5855,Z2224,Z2224⟩,⟨(R u128 Z2881 128),Z7678,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z959,Z4531,Z959,Z959⟩,⟨(R u93 Z1591 93),Z5460,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),Z6819,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R u70 Z1137 70),Z5110,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u40 Z1837 40),Z5620,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2577 49),Z7235,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3866,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1254,Z5231,Z1254,Z1254⟩,⟨Z2133,Z5754,Z2133,Z2133⟩,⟨Z2776,Z7529,Z2776,Z2776⟩⟩,⟨⟨Z750,Z4343,Z750,Z750⟩,⟨Z1440,(R Z5365 u103 103),Z1440,Z1440⟩,⟨(R u60 Z2248 60),Z6185,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2962 60),(R Z7720 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z986,Z4572,Z986,Z986⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5484 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2384 45),Z6842,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z4632 u103 103),Z1023,Z1023⟩,⟨Z1753,Z5535,Z1753,Z1753⟩,⟨(R u49 Z2491 49),Z7082,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 Z282 70),Z3710,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1181,Z5152,Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z5667,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2645 60),Z7334,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4159 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1335,Z5268,Z1335,Z1335⟩,⟨Z2176,(R Z5792 u103 103),Z2176,Z2176⟩,⟨(R Z2812 u63 63),(R Z7581 u28 28),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4427,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1489 93),Z5404,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6574,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1040,Z4693,Z1040,Z1040⟩,⟨Z1799,(R Z5562 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z7111,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3764,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1206,Z5176,Z1206,Z1206⟩,⟨(R u40 Z1984 40),Z5694,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2681,Z7492,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z569 12),Z4218,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1374,(R Z5290 u103 103),Z1374,Z1374⟩,⟨Z2209,(R Z5823 u103 103),Z2209,Z2209⟩,⟨(R u40 Z2852 40),(R Z7641 u28 28),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z929,Z4494,Z929,Z929⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R u109 Z2321 109),Z6796,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,Z5069,Z1108,Z1108⟩,⟨(R u40 Z1825 40),(R Z5600 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2550 113),Z7203,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,Z5210,Z1232,Z1232⟩,⟨(R u40 (R u8 Z2049 8) 40),(R Z5727 u103 103),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2754,(R Z7513 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),Z4246,(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1401,(R Z5332 u103 103),Z1401,Z1401⟩,⟨Z2231,Z5978,Z2231,Z2231⟩,⟨(R u113 Z2927 113),(R Z7691 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z968,Z4536,Z968,Z968⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5468,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2356 109),Z6825,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3619,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1154,Z5122,Z1154,Z1154⟩,⟨Z1848,(R Z5626 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2588 49),(R Z7245 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z484,Z3875,Z484,Z484⟩,⟨(R u29 Z1266 29),Z5241,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2151,(R Z5761 u103 103),Z2151,Z2151⟩,⟨Z2780,Z7535,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z758 80),Z4352,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1460 u76 76),Z5371,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6362,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2982,(R Z7730 u28 28),Z2982,Z2982⟩⟩,⟨⟨Z992,Z4596,Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5490,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),Z6851,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z4643 u103 103),Z1027,Z1027⟩,⟨Z1760,Z5546,Z1760,Z1760⟩,⟨(R u49 Z2502 49),Z7086,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3718,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1190,Z5158,Z1190,Z1190⟩,⟨(R u40 Z1938 40),Z5674,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2660,Z7339,Z2660,Z2660⟩⟩,⟨⟨Z551,Z4170,Z551,Z551⟩,⟨Z1342,Z5272,Z1342,Z1342⟩,⟨Z2181,Z5798,Z2181,Z2181⟩,⟨Z2820,(R Z7585 u28 28),Z2820,Z2820⟩⟩,⟨⟨Z900,Z4443,Z900,Z900⟩,⟨(R u93 Z1496 93),Z5418,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),Z6736,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3498,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u29 Z1050 29),Z4702,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1812 u103 103),Z5570,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z7115,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3774,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1212,Z5185,Z1212,Z1212⟩,⟨(R u40 Z2032 40),Z5708,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2714 113),Z7498,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4223 u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R Z1382 u28 28),Z5298,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2213,(R Z5830 u103 103),Z2213,Z2213⟩,⟨(R Z2862 u64 64),Z7653,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z933,Z4506,Z933,Z933⟩,⟨(R u29 Z1564 29),Z5450,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6803,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u6 6),(R Z5080 u103 103),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u40 Z1829 40),Z5606,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2554 113),Z7208,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1240,Z5216,Z1240,Z1240⟩,⟨(R u45 Z2084 45),Z5734,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2764,(R Z7518 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u70 Z708 70) 80),(R Z4282 u103 103),(R u80 (R u70 Z708 70) 80),(R u80 (R u70 Z708 70) 80)⟩,⟨Z1405,Z5338,Z1405,Z1405⟩,⟨Z2238,Z6006,Z2238,Z2238⟩,⟨(R u113 Z2939 113),(R Z7701 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z972,Z4547,Z972,Z972⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5474,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2360 109),(R Z6832 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3635,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1161,(R Z5130 u103 103),Z1161,Z1161⟩,⟨Z1858,Z5633,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z7307,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3879,Z502,Z502⟩,⟨(R u93 Z1287 93),Z5247,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,(R Z5766 u103 103),Z2158,Z2158⟩,⟨Z2784,Z7547,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z807 80),Z4386,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5385,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6406 u28 28),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2992,Z7748,Z2992,Z2992⟩⟩,⟨⟨Z999,Z4602,Z999,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5499,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6865,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3397,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1016,Z4616,Z1016,Z1016⟩,⟨Z1735,Z5516,Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),Z7039,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3645,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1172,(R Z5140 u103 103),Z1172,Z1172⟩,⟨(R Z1866 u104 104),Z5645,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2614 113),Z7313,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4138,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨Z2165,Z5775,Z2165,Z2165⟩,⟨Z2797,Z7554,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4401,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1472 29),(R Z5392 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2270,(R Z6510 u28 28),Z2270,Z2270⟩,⟨(R Z2998 u124 124),Z7818,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1033,Z4659,Z1033,Z1033⟩,⟨Z1770,Z5553,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u72 72),Z3737,(R (R u70 Z297 70) u72 72),(R (R u70 Z297 70) u72 72)⟩,⟨Z1198,(R Z5165 u103 103),Z1198,Z1198⟩,⟨(R u70 Z1968 70),(R Z5681 u103 103),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2670,(R Z7350 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z558,Z4182,Z558,Z558⟩,⟨Z1353,Z5280,Z1353,Z1353⟩,⟨Z2186,Z5807,Z2186,Z2186⟩,⟨Z2840,(R Z7633 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z921,Z4462,Z921,Z921⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6767,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5057,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u49 Z2526 49),(R Z7124 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3799,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1218 8),Z5198,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u40 (R u8 Z2039 8) 40),(R Z5717 u103 103),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2734,Z7505,Z2734,Z2734⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4231,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1390,Z5313,Z1390,Z1390⟩,⟨Z2220,Z5845,Z2220,Z2220⟩,⟨(R u128 Z2875 128),Z7671,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z954,(R Z4523 u103 103),Z954,Z954⟩,⟨(R u93 Z1582 93),Z5457,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z6812,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5097,Z1128,Z1128⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨Z2574,Z7215,Z2574,Z2574⟩⟩,⟨⟨(R u12 Z462 12),Z3862,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1251 u72 72),(R Z5227 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2121 109),Z5745,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2773,Z7525,Z2773,Z2773⟩⟩,⟨⟨(R Z746 u16 16),Z4322,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1410,Z5350,Z1410,Z1410⟩,⟨Z2243,(R Z6125 u28 28),Z2243,Z2243⟩,⟨(R u60 Z2957 60),(R Z7714 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z983,Z4568,Z983,Z983⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5481 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2365 109),(R Z6837 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1020,(R Z4628 u103 103),Z1020,Z1020⟩,⟨Z1750,Z5527,Z1750,Z1750⟩,⟨(R u80 Z2474 80),(R Z7057 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3689,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1178,Z5146,Z1178,Z1178⟩,⟨(R Z1870 u104 104),Z5658,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2628,Z7318,Z2628,Z2628⟩⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,⟨(R Z1329 u28 28),(R Z5260 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2173,(R Z5789 u103 103),Z2173,Z2173⟩,⟨(R Z2809 u63 63),Z7571,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1476 29),Z5399,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6541,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 Z3009 60),Z7827,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,Z4679,Z1037,Z1037⟩,⟨Z1788,(R Z5559 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2513 113),(R Z7107 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3760,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1203,(R Z5170 u103 103),Z1203,Z1203⟩,⟨(R u40 Z1978 40),Z5688,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2678 u124 124),Z7489,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4206,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1358 u94 94),(R Z5286 u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2197,(R Z5818 u103 103),Z2197,Z2197⟩,⟨(R u40 Z2846 40),(R Z7638 u28 28),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z925,(R Z4483 u103 103),Z925,Z925⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6793,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z5066,Z1091,Z1091⟩,⟨Z1822,Z5594,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z7176,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3820,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1228,Z5203,Z1228,Z1228⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5723,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2749,Z7509,Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4238,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1395,Z5323,Z1395,Z1395⟩,⟨Z2225,Z5858,Z2225,Z2225⟩,⟨(R u128 Z2884 128),Z7679,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z960,Z4533,Z960,Z960⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5462,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2337 45),Z6820,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3616,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u70 Z1140 70),Z5111,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1838,Z5621,Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R Z7239 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z473 12),Z3868,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1255 29),Z5237,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5756,Z2136,Z2136⟩,⟨Z2777,Z7532,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z755 80),Z4349,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1441,Z5366,Z1441,Z1441⟩,⟨(R u12 Z2249 12),Z6350,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2965,(R Z7721 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z988,Z4575,Z988,Z988⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5486 u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2386 45),Z6844,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,(R Z4635 u103 103),Z1024,Z1024⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u49 Z2493 49),Z7083,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u70 Z283 70),Z3713,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1184,Z5153,Z1184,Z1184⟩,⟨(R Z1920 u103 103),Z5668,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2646 60),Z7336,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4162,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1336,(R Z5269 u103 103),Z1336,Z1336⟩,⟨Z2177,(R Z5794 u103 103),Z2177,Z2177⟩,⟨(R u127 Z2815 127),(R Z7582 u28 28),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4434,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1490 93),Z5408,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6662,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,Z4694,Z1041,Z1041⟩,⟨Z1800,(R Z5564 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z7112,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z320,Z3765,Z320,Z320⟩,⟨(R u8 Z1207 8),Z5178,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 Z1987 40),Z5698,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u49 Z2682 49),Z7494,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4219,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1375,Z5293,Z1375,Z1375⟩,⟨Z2210,(R Z5824 u103 103),Z2210,Z2210⟩,⟨Z2853,Z7643,Z2853,Z2853⟩⟩,⟨⟨Z930,Z4495,Z930,Z930⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z6797,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u6 6),Z5071,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z7204 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1234,Z5212,Z1234,Z1234⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z5728 u103 103),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2755,(R Z7515 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),Z4247,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1402,Z5333,Z1402,Z1402⟩,⟨Z2235,Z5981,Z2235,Z2235⟩,⟨(R u113 Z2928 113),(R Z7694 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z969,Z4538,Z969,Z969⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6827,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨Z177,Z3620,Z177,Z177⟩,⟨Z1155,Z5123,Z1155,Z1155⟩,⟨Z1852,(R Z5627 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2589 49),(R Z7246 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3876,Z491,Z491⟩,⟨(R u29 Z1267 29),Z5242,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2154,(R Z5762 u103 103),Z2154,Z2154⟩,⟨Z2781,Z7536,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z759 80),Z4354,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5373,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2254 60),Z6366,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2989,Z7734,Z2989,Z2989⟩⟩,⟨⟨Z993,Z4599,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),Z6852,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,(R Z4644 u103 103),Z1028,Z1028⟩,⟨Z1761,Z5547,Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z7088,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 Z293 70),Z3719,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1193,Z5159,Z1193,Z1193⟩,⟨Z1956,Z5675,Z1956,Z1956⟩,⟨Z2661,(R Z7344 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z554,Z4171,Z554,Z554⟩,⟨Z1343,Z5273,Z1343,Z1343⟩,⟨Z2182,Z5800,Z2182,Z2182⟩,⟨(R u127 Z2822 127),Z7612,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z905,Z4447,Z905,Z905⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5420,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2302 45),(R Z6737 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),Z4703,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1813 u103 103),Z5572,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,(R Z7118 u28 28),Z2522,Z2522⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3793,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u8 Z1213 8),Z5188,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u40 Z2033 40),(R Z5709 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2719 113),Z7499,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4224 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1383 u28 28),Z5299,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2214,(R Z5833 u103 103),Z2214,Z2214⟩,⟨Z2867,Z7667,Z2867,Z2867⟩⟩,⟨⟨Z934,Z4517,Z934,Z934⟩,⟨(R u29 Z1565 29),Z5452,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z6806,Z2329,Z2329⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1121 u6 6),Z5083,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u40 Z1830 40),(R Z5609 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2555 113),Z7209,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1242,Z5217,Z1242,Z1242⟩,⟨(R u45 Z2096 45),Z5736,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2768,(R Z7519 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z710 80),Z4294,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1406,Z5341,Z1406,Z1406⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨(R Z2942 u125 125),(R Z7702 u28 28),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z979,Z4556,Z979,Z979⟩,⟨(R (R Z1630 u16 16) u64 64),Z5475,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),(R Z6833 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3639,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1167,Z5133,Z1167,Z1167⟩,⟨Z1859,Z5634,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z7308,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,⟨(R u93 Z1292 93),Z5249,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨Z2785,Z7548,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z813 80),(R Z4390 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1468 29),Z5386,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z6426,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2993 u124 124),Z7749,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z1001,Z4603,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5501,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),Z6866,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3403,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R Z4623 u103 103),Z1017,Z1017⟩,⟨Z1736,Z5517,Z1736,Z1736⟩,⟨(R u128 Z2467 128),(R Z7042 u28 28),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3649,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1173,Z5141,Z1173,Z1173⟩,⟨(R Z1867 u104 104),Z5648,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2615 113),Z7314,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4139,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1316,Z5254,Z1316,Z1316⟩,⟨Z2166,Z5779,Z2166,Z2166⟩,⟨Z2803,Z7561,Z2803,Z2803⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4402,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1473 29),(R Z5393 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2273,(R Z6514 u28 28),Z2273,Z2273⟩,⟨Z2999,Z7819,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,Z4666,Z1034,Z1034⟩,⟨Z1782,Z5554,Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z7093,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u72 72),Z3756,(R (R u70 Z299 70) u72 72),(R (R u70 Z299 70) u72 72)⟩,⟨Z1199,(R Z5166 u103 103),Z1199,Z1199⟩,⟨(R u70 Z1969 70),(R Z5682 u103 103),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2673,(R Z7351 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R Z559 u76 76),Z4183,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1354 u94 94),Z5281,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2187,Z5809,Z2187,Z2187⟩,⟨Z2841,(R Z7634 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z922,Z4470,Z922,Z922⟩,⟨(R u29 Z1505 29),Z5427,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),(R Z6768 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5058,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1819 40),Z5589,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2527 49),(R Z7125 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3811,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1219,Z5199,Z1219,Z1219⟩,⟨(R u40 (R u8 Z2040 8) 40),Z5719,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2738,Z7506,Z2738,Z2738⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4234,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1392,Z5316,Z1392,Z1392⟩,⟨Z2222,Z5848,Z2222,Z2222⟩,⟨(R u128 Z2877 128),Z7673,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z957,(R Z4524 u103 103),Z957,Z957⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5458,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2334 45),Z6815,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1131 70),Z5098,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u40 Z1835 40),(R Z5617 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2575,(R Z7227 u28 28),Z2575,Z2575⟩⟩,⟨⟨(R u12 Z470 12),Z3863,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1252 u72 72),Z5229,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u109 Z2122 109),Z5748,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2774,Z7526,Z2774,Z2774⟩⟩,⟨⟨(R Z747 u16 16),Z4326,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1411,Z5358,Z1411,Z1411⟩,⟨(R u60 Z2245 60),Z6150,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2958 60),(R Z7715 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z984,Z4569,Z984,Z984⟩,⟨(R u80 Z1649 80),(R Z5482 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2382,Z6839,Z2382,Z2382⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1021,(R Z4630 u103 103),Z1021,Z1021⟩,⟨Z1751,Z5528,Z1751,Z1751⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7059,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1179,(R Z5149 u103 103),Z1179,Z1179⟩,⟨(R u45 Z1873 45),Z5659,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2633 60),Z7320,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u12 Z516 12),Z4147,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1330 u28 28),Z5263,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2174,(R Z5790 u103 103),Z2174,Z2174⟩,⟨Z2810,Z7572,Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1477 29),Z5401,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6542,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3025 u63 63),Z7833,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3488,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1038,Z4686,Z1038,Z1038⟩,⟨Z1789,(R Z5560 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z7108,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3762,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1204 8),Z5173,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 Z1980 40),Z5689,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2679 u124 124),(R Z7490 u28 28),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4210,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1359 u94 94),(R Z5287 u103 103),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2198,(R Z5819 u103 103),Z2198,Z2198⟩,⟨Z2847,(R Z7639 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z926,Z4487,Z926,Z926⟩,⟨(R u29 Z1509 29),Z5436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z6794,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5067,Z1095,Z1095⟩,⟨(R u40 Z1823 40),Z5598,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2532 49),(R Z7177 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3821,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1229,Z5204,Z1229,Z1229⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z5725 u103 103),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2750,Z7510,Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4239,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1396,Z5325,Z1396,Z1396⟩,⟨Z2229,Z5864,Z2229,Z2229⟩,⟨(R Z2889 u104 104),(R Z7688 u28 28),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z962,Z4534,Z962,Z962⟩,⟨(R u93 Z1593 93),(R Z5465 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2338 45),Z6822,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3617,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1143 u94 94),Z5117,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1846,Z5623,Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R Z7241 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3873,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1260 29),Z5238,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2145,Z5757,Z2145,Z2145⟩,⟨Z2778,Z7533,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z756 80),Z4350,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1444,Z5368,Z1444,Z1444⟩,⟨(R u60 Z2250 60),Z6354,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2978,(R Z7724 u28 28),Z2978,Z2978⟩⟩,⟨⟨Z989,(R Z4591 u103 103),Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2393 45),Z6849,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z4636 u103 103),Z1025,Z1025⟩,⟨Z1756,Z5538,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R Z7084 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 Z290 70),Z3715,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1186,Z5155,Z1186,Z1186⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨(R u60 Z2648 60),Z7337,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z531,Z4163,Z531,Z531⟩,⟨Z1337,Z5270,Z1337,Z1337⟩,⟨Z2178,Z5796,Z2178,Z2178⟩,⟨Z2817,(R Z7583 u28 28),Z2817,Z2817⟩⟩,⟨⟨Z883,Z4435,Z883,Z883⟩,⟨(R u93 Z1493 93),Z5410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z6734,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3495,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1042,Z4695,Z1042,Z1042⟩,⟨Z1801,Z5567,Z1801,Z1801⟩,⟨(R u113 Z2518 113),Z7113,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3767,Z340,Z340⟩,⟨(R u8 Z1209 8),Z5179,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1996,Z5700,Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z7495,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4220,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1380,Z5294,Z1380,Z1380⟩,⟨Z2211,(R Z5826 u103 103),Z2211,Z2211⟩,⟨(R u40 Z2856 40),Z7645,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z931,Z4496,Z931,Z931⟩,⟨(R u29 Z1555 29),Z5445,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z6799,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,Z5077,Z1117,Z1117⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z7205,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1236,(R Z5214 u103 103),Z1236,Z1236⟩,⟨(R u40 Z2051 40),(R Z5730 u103 103),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2757,(R Z7516 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R Z694 u16 16),Z4254,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1403,Z5335,Z1403,Z1403⟩,⟨Z2236,(R Z5986 u28 28),Z2236,Z2236⟩,⟨(R u113 Z2933 113),(R Z7698 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z970,Z4539,Z970,Z970⟩,⟨(R (R Z1627 u16 16) u28 28),Z5471,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2358 109),(R Z6829 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨Z183,Z3632,Z183,Z183⟩,⟨Z1158,Z5128,Z1158,Z1158⟩,⟨Z1853,(R Z5628 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z7254,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,Z3877,Z492,Z492⟩,⟨(R u93 Z1281 93),Z5243,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z5763 u103 103),Z2156,Z2156⟩,⟨Z2782,Z7537,Z2782,Z2782⟩⟩,⟨⟨Z776,Z4362,Z776,Z776⟩,⟨(R (R Z1463 u76 76) u124 124),Z5377,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u12 Z2255 12),Z6378,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2990,Z7735,Z2990,Z2990⟩⟩,⟨⟨Z995,Z4600,Z995,Z995⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6863,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,Z4651,Z1029,Z1029⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z7089,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3724,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1195,Z5160,Z1195,Z1195⟩,⟨(R u70 Z1957 70),Z5676,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2664,(R Z7346 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z555,Z4172,Z555,Z555⟩,⟨Z1347,Z5275,Z1347,Z1347⟩,⟨Z2183,Z5802,Z2183,Z2183⟩,⟨(R u127 Z2828 127),Z7613,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z906,Z4451,Z906,Z906⟩,⟨(R u29 Z1501 29),(R Z5423 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2304 45),Z6741,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z4704,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1814 u103 103),Z5573,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),(R Z7119 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3794,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u8 Z1215 8),Z5193,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5712,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨(R u113 Z2720 113),(R Z7501 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4226,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1384 u28 28),Z5303,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R u128 Z2868 128),Z7668,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z936,Z4518,Z936,Z936⟩,⟨(R u29 Z1567 29),Z5454,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),(R Z6807 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,Z5084,Z1122,Z1122⟩,⟨(R u40 Z1831 40),Z5610,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2556 113),Z7211,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,⟨Z1245,Z5218,Z1245,Z1245⟩,⟨(R u109 Z2110 109),Z5738,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2769,(R Z7520 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u70 Z712 70) 80),Z4295,(R u80 (R u70 Z712 70) 80),(R u80 (R u70 Z712 70) 80)⟩,⟨Z1407,Z5345,Z1407,Z1407⟩,⟨Z2240,Z6113,Z2240,Z2240⟩,⟨Z2946,(R Z7703 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z980,(R Z4559 u103 103),Z980,Z980⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5476,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2362 109),(R Z6834 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3641,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1169,Z5134,Z1169,Z1169⟩,⟨Z1860,Z5638,Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R Z7309 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z4122,Z504,Z504⟩,⟨(R u93 Z1293 93),(R Z5250 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2160,Z5770,Z2160,Z2160⟩,⟨Z2786,Z7550,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z819 80),(R Z4391 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1469 29),Z5388,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6449 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2994 u124 124),Z7776,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z1002,Z4604,Z1002,Z1002⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6867,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z4624 u103 103),Z1018,Z1018⟩,⟨Z1737,Z5519,Z1737,Z1737⟩,⟨(R u80 Z2468 80),Z7054,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3651,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1175,Z5143,Z1175,Z1175⟩,⟨Z1868,Z5653,Z1868,Z1868⟩,⟨(R u113 Z2616 113),Z7315,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4142,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1327,Z5256,Z1327,Z1327⟩,⟨Z2170,Z5781,Z2170,Z2170⟩,⟨Z2806,Z7562,Z2806,Z2806⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4403,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1474 29),(R Z5395 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,(R Z6521 u28 28),Z2279,Z2279⟩,⟨(R u60 Z3002 60),Z7820,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,Z4675,Z1035,Z1035⟩,⟨Z1783,Z5555,Z1783,Z1783⟩,⟨(R u113 Z2511 113),Z7095,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1200,(R Z5167 u103 103),Z1200,Z1200⟩,⟨(R u70 Z1970 70),(R Z5683 u103 103),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R Z2675 u124 124),Z7379,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4190,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1355 u94 94),Z5283,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2188,Z5812,Z2188,Z2188⟩,⟨(R u40 Z2843 40),(R Z7636 u28 28),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z923,Z4471,Z923,Z923⟩,⟨(R u29 Z1506 29),Z5429,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6772,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5061,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z5590 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z7155,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3813,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u8 Z1220 8),(R Z5200 u103 103),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u40 Z2041 40),Z5720,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2743,Z7507,Z2743,Z2743⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4235,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1393,Z5318,Z1393,Z1393⟩,⟨Z2223,Z5853,Z2223,Z2223⟩,⟨Z2879,Z7674,Z2879,Z2879⟩⟩,⟨⟨Z958,Z4527,Z958,Z958⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2335 45),(R Z6818 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1133 70),Z5109,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u40 Z1836 40),Z5619,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2576 49),Z7231,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3864,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1253 u72 72),Z5230,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u109 Z2128 109),(R Z5753 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2775,Z7528,Z2775,Z2775⟩⟩,⟨⟨(R Z748 u16 16),Z4342,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1412,Z5364,Z1412,Z1412⟩,⟨(R u12 Z2246 12),Z6178,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z2959 60),(R Z7716 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z985,Z4571,Z985,Z985⟩,⟨(R u128 Z1650 128),(R Z5483 u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2383 45),Z6841,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1022,(R Z4631 u103 103),Z1022,Z1022⟩,⟨Z1752,(R Z5534 u103 103),Z1752,Z1752⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7061,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u70 Z281 70),Z3708,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1180,Z5150,Z1180,Z1180⟩,⟨(R u109 Z1905 109),(R Z5664 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2639 60),(R Z7332 u28 28),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4158 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1333 u28 28),Z5264,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2175,(R Z5791 u103 103),Z2175,Z2175⟩,⟨(R Z2811 u63 63),(R Z7579 u28 28),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),Z5403,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6543,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,Z4687,Z1039,Z1039⟩,⟨Z1791,(R Z5561 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z7109,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3763,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1205,Z5174,Z1205,Z1205⟩,⟨(R u40 Z1983 40),Z5693,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2680 u124 124),Z7491,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4211,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1360,(R Z5288 u103 103),Z1360,Z1360⟩,⟨Z2199,(R Z5821 u103 103),Z2199,Z2199⟩,⟨(R u40 Z2850 40),(R Z7640 u28 28),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z927,Z4491,Z927,Z927⟩,⟨(R u29 Z1510 29),Z5438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),(R Z6795 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,Z5068,Z1102,Z1102⟩,⟨(R u40 Z1824 40),Z5599,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2549 113),Z7202,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,⟨Z1231,Z5206,Z1231,Z1231⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z5726 u103 103),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2752,(R Z7512 u28 28),Z2752,Z2752⟩⟩,⟨⟨Z671,Z4245,Z671,Z671⟩,⟨Z1400,Z5329,Z1400,Z1400⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨(R u113 Z2921 113),(R Z7690 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z967,Z4535,Z967,Z967⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5467,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2339 45),Z6823,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3618,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1148,Z5118,Z1148,Z1148⟩,⟨Z1847,(R Z5625 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2587 49),(R Z7243 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨(R u29 Z1261 29),Z5240,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,Z5759,Z2150,Z2150⟩,⟨Z2779,Z7534,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z757 80),Z4351,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1450,Z5369,Z1450,Z1450⟩,⟨(R u12 Z2251 12),(R Z6358 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,(R Z7727 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z990,(R Z4592 u103 103),Z990,Z990⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5489,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6850,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1026,(R Z4641 u103 103),Z1026,Z1026⟩,⟨Z1759,(R Z5543 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2497 49),Z7085,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u70 Z291 70),Z3716,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1187,(R Z5157 u103 103),Z1187,Z1187⟩,⟨(R u40 Z1936 40),(R Z5672 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2651,Z7338,Z2651,Z2651⟩⟩,⟨⟨Z550,Z4166,Z550,Z550⟩,⟨Z1341,Z5271,Z1341,Z1341⟩,⟨Z2179,Z5797,Z2179,Z2179⟩,⟨(R u127 Z2818 127),(R Z7584 u28 28),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z894,Z4442,Z894,Z894⟩,⟨(R u93 Z1494 93),Z5413,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z6735,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3496,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u29 Z1044 29),Z4696,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5568,Z1811,Z1811⟩,⟨(R u113 Z2519 113),Z7114,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨(R u8 Z1211 8),Z5183,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2003,Z5703,Z2003,Z2003⟩,⟨(R u113 Z2713 113),Z7497,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4222 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1381 u28 28),Z5296,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2212,(R Z5828 u103 103),Z2212,Z2212⟩,⟨(R u40 Z2859 40),Z7646,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z932,Z4498,Z932,Z932⟩,⟨(R u29 Z1556 29),Z5449,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),Z6800,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1118 u6 6),Z5079,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1828,Z5604,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z7206,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1238,Z5215,Z1238,Z1238⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨Z2763,(R Z7517 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4270,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1404,Z5336,Z1404,Z1404⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u113 Z2934 113),(R Z7699 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z971,Z4546,Z971,Z971⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5473 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2359 109),(R Z6830 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3633,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1160,Z5129,Z1160,Z1160⟩,⟨Z1854,(R Z5630 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z7275,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,Z3878,Z495,Z495⟩,⟨(R u93 Z1286 93),Z5245,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R Z5764 u103 103),Z2157,Z2157⟩,⟨Z2783,Z7546,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z806 80),Z4378,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5382 u103 103),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u12 Z2257 12),Z6386,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2991,Z7736,Z2991,Z2991⟩⟩,⟨⟨Z996,Z4601,Z996,Z996⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5495,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2412 109),Z6864,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z4655,Z1030,Z1030⟩,⟨Z1763,(R Z5551 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z7090,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3733,(R (R u70 Z295 70) u72 72),(R (R u70 Z295 70) u72 72)⟩,⟨Z1196,Z5161,Z1196,Z1196⟩,⟨(R u70 Z1960 70),Z5678,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2666,(R Z7348 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z556,Z4174,Z556,Z556⟩,⟨Z1348,(R Z5277 u103 103),Z1348,Z1348⟩,⟨Z2184,Z5803,Z2184,Z2184⟩,⟨(R u127 Z2831 127),Z7614,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z907,Z4452,Z907,Z907⟩,⟨(R u29 Z1502 29),Z5424,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z6752,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4714,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨(R u49 Z2524 49),(R Z7121 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3795,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1216,Z5194,Z1216,Z1216⟩,⟨(R u40 (R u8 Z2037 8) 40),Z5713,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨(R u113 Z2726 113),Z7502,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4227,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1385 u28 28),Z5305,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2218,Z5839,Z2218,Z2218⟩,⟨(R u128 Z2871 128),Z7669,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z941,Z4519,Z941,Z941⟩,⟨(R u93 Z1580 93),Z5455,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z6808,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1124 70),Z5093,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1832,Z5612,Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z7212,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨(R Z1248 u72 72),Z5224,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u109 Z2115 109),Z5739,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2770,Z7522,Z2770,Z2770⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨Z1408,Z5347,Z1408,Z1408⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨(R u60 Z2947 60),(R Z7712 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z981,(R Z4560 u103 103),Z981,Z981⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5477,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),(R Z6835 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3642,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1170,Z5138,Z1170,Z1170⟩,⟨Z1864,Z5639,Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z7310,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z4123,Z505,Z505⟩,⟨(R u93 Z1299 93),Z5251,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2162,Z5772,Z2162,Z2162⟩,⟨Z2787,Z7552,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4394,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1470 29),(R Z5390 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6451 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z2995 u124 124),Z7777,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z1005,Z4606,Z1005,Z1005⟩,⟨Z1733,Z5512,Z1733,Z1733⟩,⟨Z2435,Z6871,Z2435,Z2435⟩,Z3393⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35437 ok35437)
