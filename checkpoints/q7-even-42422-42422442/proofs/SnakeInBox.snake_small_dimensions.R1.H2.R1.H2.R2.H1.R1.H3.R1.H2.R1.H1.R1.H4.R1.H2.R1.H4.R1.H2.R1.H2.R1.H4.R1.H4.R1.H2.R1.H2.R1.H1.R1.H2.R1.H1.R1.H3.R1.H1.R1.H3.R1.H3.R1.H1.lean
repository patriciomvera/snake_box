import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s36873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 828743699054985236) (lf 57349)) (node (lf 999903581552459918) (lf 94567664025616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 9298113863140357341214) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 138004547862560) (lf 15638241477) (lf 15638241477))) (node (node (lf 9739988966106397196292) (lf 3539327) (lf 135247849455648) (lf 9739988966106397196292)) (node (lf 1044936279962468488) (lf 10201186328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772246155) (lf 1008900882047959084) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413527748780) (lf 17181925424) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87420906365067) (lf 14228676692) (lf 129756868476976) (lf 87420906365067)) (node (lf 35737416605713) (lf 105563719991326) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426781003847) (lf 698134917183275016) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913337) (lf 140754334580840) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832447000599) (lf 963864889196724268) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 138551351017536) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 891797947900542990) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 1153003977374351372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3473755) (lf 828744798566613014) (lf 1597579)) (node (lf 1351843) (lf 774711504548495376) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1008901985317683246) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 118758262923300) (lf 7986798631) (lf 7986798631))) (node (node (lf 92919001391241) (lf 878307490117713936) (lf 140750776483872) (lf 92919001391241)) (node (lf 26941055082509) (lf 92369177722904) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 95665028448302) (lf 13758931085) (lf 13758931085)) (node (lf 62129856946225) (lf 1130512371275055172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854093) (lf 878296495940796446) (lf 1062968271664152632) (lf 26939175854093)) (node (lf 1482805) (lf 14362673238) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 138003205914632) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719085) (lf 140754334679156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963853893275631750) (lf 98966985883700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417835) (lf 123159664394326) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 1130494775867523092) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 1107962482066325516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 1153030366324899862) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 9297933711458680799248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 1008918477992099916) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 1130512369261789222) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 42334217674763) (lf 774708756306296856) (lf 1108019656671526944) (lf 42334217674763)) (node (lf 1062952877763674252) (lf 7527082313574408159256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843405) (lf 8265105214304626065460) (lf 1843405) (lf 1843405)) (node (lf 7852679253) (lf 138003206422598) (lf 7852679253) (lf 7852679253))) (node (node (lf 1204243) (lf 107212987826206) (lf 1098997069622706246) (lf 1204243)) (node (lf 134702591025301) (lf 11677384750) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 85221546655756) (lf 15101272277) (lf 15101272277)) (node (lf 17248813248) (lf 6789077433839769534472) (lf 17248813248) (lf 17248813248))) (node (node (lf 84122774184073) (lf 105564055650368) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 7084324430306089467934) (lf 2056347) (lf 2056347)) (node (lf 17248821469) (lf 85222217744406) (lf 17248821469) (lf 17248821469)) (node (lf 3309873) (lf 828740400520101902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 1098968476816801824) (lf 2617434119)) (node (lf 1035920284480454790) (lf 918813496337596432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15637995657) (lf 7527082324569524437036) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930605) (lf 138001863180336) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046280383705464964) (lf 12080930868) (lf 828753594659766310) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 8265060162915189489688) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879364) (lf 963875879145553984) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135041812513980596) (lf 130856380489838) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108257235091) (lf 117660831776854) (lf 9076861061328427384936) (lf 117108257235091)) (node (lf 34638307581975) (lf 12080513076) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810587) (lf 1098963530625744908) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 1107960283043069960) (lf 3293449) (lf 3293449))) (node (node (lf 253979) (lf 13087146062) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 954849988058726430) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 1098956382188994574) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 140747420729364) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 105562780467216) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208974138999439392) (lf 783720904437121068) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906676901) (lf 138005084799008) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188963496839159812) (lf 13087408144) (lf 1044936275599491104) (lf 1188963496839159812)) (node (lf 3020251147) (lf 10201464856) (lf 3020251147) (lf 3020251147)) (node (lf 51132458639373) (lf 95662746550318) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 1130512370469748792) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 15033720928) (lf 140753058463792) (lf 96217938927759)) (node (lf 11215908654132681342992) (lf 117658348077086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 698139315229851656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1693418338862825528) (lf 1130537662727225452) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 30238650327047) (lf 1135001675037114412) (lf 30238650327047) (lf 30238650327047)) (node (lf 101716973658265) (lf 123158993305676) (lf 101716973658265) (lf 101716973658265)) (node (lf 14832804045) (lf 1130531059349127182) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 118756651302924) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1153011674626949142) (lf 1089541)) (node (lf 1351717) (lf 864783497096069136) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 954862088324022324) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1130533259848810532) (lf 15638257863) (lf 15638257863))) (node (node (lf 6198790635083801870468) (lf 963877532305375248) (lf 134154915053600) (lf 6198790635083801870468)) (node (lf 90673421238059478307651620) (lf 6420241640352802766872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 9298167915131978907694) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171696) (lf 1130531062973005892) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143082815497) (lf 107212987351070) (lf 140751985377336) (lf 18143082815497)) (node (lf 64325255864341) (lf 95669054717996) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 1130533257969762312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 5239505895649074839560) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143619768341) (lf 1008905283517022260) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548459) (lf 138553498501216) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 1130511268542185492) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 1098997065730392076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 1108004265656238102) (lf 13221601413)) (node (lf 1368103) (lf 7822203192758487072784) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1008922876038611028) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797105876965343236) (lf 963853888912908312) (lf 1098968476816900132) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 918817891968008216) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 105558351282230) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 1130533262130511942) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 94569275613228) (lf 1062977069904658536) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 116559910174766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905638552) (lf 85221546786828) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195139) (lf 74770012176392) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507017) (lf 105564055928896) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 9297933719155262193694) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1130494776001740822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 1044913185855111182) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 828753594659684384) (lf 10134560903)) (node (lf 128104447402149) (lf 1134986279256702992) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143173) (lf 9297969755648862617644) (lf 15638143173) (lf 15638143173)) (node (lf 139104127639757) (lf 16846094384) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 1597494) (lf 972886382303821862) (lf 1171471)) (node (lf 855780147877691534) (lf 1008889885857792024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771141) (lf 963875880890449984) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 135254427000950) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 138549740724348) (lf 1153052362329145452) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 639030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 140747891376140) (lf 1826971) (lf 1826971)) (node (lf 3490059) (lf 1098997065461956616) (lf 3490059) (lf 3490059))) (node (node (lf 1269907) (lf 138551552344176) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 8265006123018195828766) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 91269867290656) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 1044953870336065550) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 140747420860436) (lf 1335429)) (node (lf 35736342700049) (lf 117657408552976) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231151800) (lf 94569274916908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 17181925408) (lf 1892455) (lf 1892455))) (node (node (lf 10268778631) (lf 878296495001272336) (lf 1107986671322202144) (lf 10268778631)) (node (lf 15772000427) (lf 6420178589958019465240) (lf 15772000427) (lf 15772000427)) (node (lf 12249124496039062568972) (lf 864786791201767470) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110620845065368920025317422) (lf 1130533261190987832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 711647915559436422) (lf 917571) (lf 1099009158747635760) (lf 711647915559436422)) (node (lf 1466419) (lf 11544100908) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 747682759421771784) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056435) (lf 1130537662861443182) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301511) (lf 95668451000366) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532881048) (lf 14362001486) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338135) (lf 1098963530759962638) (lf 6510338135) (lf 6510338135)) (node (lf 3178785) (lf 1107962482066194444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 118757322522646) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 92368641327120) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 112161460944950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 1134996725959720976) (lf 1108013059601661984) (lf 11476770955)) (node (lf 95119232770189) (lf 7895981166252251250712) (lf 95119232770189) (lf 95119232770189)) (node (lf 61029271330887) (lf 864790089736650804) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577896691) (lf 1130534361507938372) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244966473436872716) (lf 918841536971112478) (lf 1153052358839484472) (lf 10035244966473436872716)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 1130537656016338952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 8781280757807751200776) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 31338296188951) (lf 117658683621430) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564843) (lf 92369580376094) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348640) (lf 138003206012948) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3359023) (lf 1153052355886694412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 9076861016248450646038) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 7822230214356251344912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564253893) (lf 117659019378774) (lf 14564253893) (lf 14564253893)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 10603749406) (lf 9076626836764408348708) (lf 112709673787531)) (node (lf 25841409253391) (lf 7527136356769936703512) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916691) (lf 1008918473160097846) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 1130537660177088582) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 98967322124340) (lf 140753059381352) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 138550143057966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761883) (lf 1130511268005314572) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 1098953083653980168) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007049) (lf 1135014321366990912) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 8264925058224903012382) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 882790749182656534) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 1107963581577822222) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 1107976775717404704) (lf 11208351879)) (node (lf 101716168319113) (lf 86871619387416) (lf 101716168319113) (lf 101716168319113)) (node (lf 1908873) (lf 1008900880973873196) (lf 1908873) (lf 1908873)) (node (lf 139104127590573) (lf 138004547862576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794827) (lf 13691543628) (lf 9076897053841562697766) (lf 43432789794827)) (node (lf 1071961176664227982) (lf 9298122867041077215256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 9298167931624653324364) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1062977065811017832) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087250813074) (lf 810742495423397932) (lf 9076897093423981297774) (lf 954862087250813074)) (node (lf 35737953558581) (lf 917558) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 738675560569667598) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 1153051256106614792) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798358) (lf 6641512492847125954576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516143) (lf 8265060166213724373022) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 107762541953056) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 9076861011850404134926) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1098997066267262996) (lf 1335431)) (node (lf 10625612834976808763408) (lf 756691608480759824) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 565315) (lf 1135001675372658732) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 828752501791981604) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907717) (lf 878300893047848976) (lf 140750642249760) (lf 9731907717)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 7822338317239982850094) (lf 15906480331) (lf 15906480331)) (node (lf 16040935598) (lf 1107986671322202139) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206178758790) (lf 16913031292) (lf 140753863868464) (lf 783713206178758790)) (node (lf 12148170899) (lf 12886278208) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1130511267736879112) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037500) (lf 140753461534830) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118208171532423) (lf 107214061568046) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 117661971955796) (lf 499763) (lf 499763)) (node (lf 6376054863) (lf 698140415546802196) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 118756651433996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 9076626829067826954262) (lf 4630683653)) (node (lf 125905692598437) (lf 7527046280379342618640) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295801989) (lf 918839888374759488) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 137999849750566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 13087473688) (lf 1108015258624950304) (lf 13624500363)) (node (lf 130303739076749) (lf 7895990173451506008088) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322848423038629232654) (lf 8265060178308352278580) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880243) (lf 1130538759554515012) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 954870333990141982) (lf 9076861041537218084932) (lf 9731956877)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441764505) (lf 140754333794312) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249042656) (lf 9002650693891923230728) (lf 17249042656) (lf 17249042656))) (node (node (lf 31337759285257) (lf 13087146038) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 1008898686111711262) (lf 1466523) (lf 1466523)) (node (lf 193520556802080) (lf 1071941933398343700) (lf 193520556802080) (lf 193520556802080)) (node (lf 3522863) (lf 675618012652552206) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 90163174998048) (lf 2617319431)) (node (lf 127004935774343) (lf 8265006115321614434320) (lf 127004935774343) (lf 127004935774343)) (node (lf 1908935) (lf 7527055302971760164908) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 140754334040102) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 11544059948) (lf 9076861023945032040484) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 864774698855563288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 1008923970718318646) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 127557845606504) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801155093) (lf 13087604790) (lf 140753462034542) (lf 46732801155093)) (node (lf 65424767508503) (lf 12080234548) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765570287955020955674) (lf 1044920335097200652) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3383707) (lf 118756382998536) (lf 3383707) (lf 3383707))) (node (node (lf 7969822186296669536392) (lf 1135019267223158860) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 7822230222052832739358) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 138003206029334) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 828740400520232974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 14495907872) (lf 13356032135)) (node (lf 828755251310133384) (lf 98966247473176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7181279307) (lf 1008900880974069804) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930598572) (lf 138005084799024) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81604190059559036492267526) (lf 639043) (lf 1107986671322202160) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 94568603549726) (lf 62125695688749) (lf 62125695688749)) (node (lf 9002984002601856041108) (lf 1135030259721961550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259798) (lf 1099005862830047336) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237015) (lf 918841537910636588) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 116561118134336) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 137998239137806) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 639588115048153100) (lf 3457297) (lf 3457297))) (node (node (lf 122606218043535) (lf 684626313432203280) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 1008893184392675358) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 16846094368) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 6789077440436839301140) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 118757188173844) (lf 90117)) (node (lf 8191210140077751713934) (lf 95667175669776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568160) (lf 1008893185466564638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241445) (lf 130852286480416) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188959098322862084) (lf 734170311808974864) (lf 17180262432) (lf 1188959098322862084)) (node (lf 1044936279962452104) (lf 116558433779736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053954476615417994) (lf 9298167914032467279916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 882806692436803640) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 14362632278) (lf 130856380121136) (lf 96216999387275)) (node (lf 62126769446957) (lf 112160789856286) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 1130480481410842632) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815033) (lf 1071986464089030764) (lf 7986815033) (lf 7986815033))) (node (node (lf 30238650327059) (lf 1008900885470511148) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543129) (lf 13690847308) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 1130512367651176462) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 738667307118886924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3318163) (lf 118757322391574) (lf 1335443)) (node (lf 1368227) (lf 783718703803252752) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 95668786823214) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 138003206144036) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268844169) (lf 918841536031588368) (lf 127557845188640) (lf 10268844169)) (node (lf 59926672416805) (lf 864783497632940056) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 8265105211006091182126) (lf 15906611405) (lf 15906611405)) (node (lf 62129856913457) (lf 118760410406980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143082831881) (lf 783715955963707422) (lf 1071975470918910008) (lf 18143082831881)) (node (lf 64324987412517) (lf 15033761888) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068487) (lf 1044920334828765192) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719037) (lf 140753998102555) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 963857191877664902) (lf 954870335466537012) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11584834534455200006170) (lf 14362214486) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778271) (lf 85222083657748) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 972878683977482252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 1044953870872936470) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 7084333429808762830864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854511682) (lf 1135019267558703180) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257833) (lf 118758397141030) (lf 15638257833) (lf 15638257833))) (node (node (lf 42334217707533) (lf 810737553325326360) (lf 140753863868448) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 810731501045317656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679505) (lf 1008905280094470196) (lf 1679505) (lf 1679505)) (node (lf 7852679221) (lf 1044943975603830854) (lf 7852679221) (lf 7852679221))) (node (node (lf 1543675923) (lf 1134996726899245086) (lf 1108004268877463622) (lf 1543675923)) (node (lf 103915996881045) (lf 105564793733166) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622493337) (lf 738675560435449868) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304157438144) (lf 972859992011096072) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101715094462613) (lf 105558351306816) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 7527046288075924013086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821465) (lf 137998775877654) (lf 17248821465) (lf 17248821465)) (node (lf 3391797) (lf 882783596853854222) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 1107975676205760544) (lf 4764917767)) (node (lf 1035923583015338118) (lf 9298077826646756917264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777861) (lf 7896017206044386557996) (lf 1777861) (lf 1777861)) (node (lf 62129722466349) (lf 108862053597232) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401546) (lf 13087703092) (lf 118758396264486) (lf 918828891648401546)) (node (lf 131403384971431) (lf 918817894384107544) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 1008911876090347584) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041812513849524) (lf 138004682965102) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283283) (lf 123156577386531) (lf 1153051262549065832) (lf 117110136283283)) (node (lf 65425170161703) (lf 138550545711156) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827027) (lf 1130537656284774412) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 140746615554056) (lf 3326217) (lf 3326217))) (node (node (lf 221203) (lf 138551552344142) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 1008893184392478750) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 1107963581577953294) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 8707601874500905631764) (lf 1106053)) (node (lf 35736342749201) (lf 112159850332176) (lf 35736342749201) (lf 35736342749201)) (node (lf 141300197744825) (lf 810742502201393196) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 135247849324571) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454791) (lf 878288798419763216) (lf 1062950674377408544) (lf 92918464454791)) (node (lf 3154468875) (lf 138548666662936) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 963865983540707374) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 138003206307896) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 15033172035) (lf 1099008059235991600) (lf 96217938911371)) (node (lf 11216124835161333678124) (lf 123155906297886) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12617996332616565440534) (lf 698140414741495816) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105818168) (lf 1108015258624950299) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288604825) (lf 13691125836) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980353237) (lf 1062934733740933134) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 1062926485121400844) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3473761) (lf 747680004737122326) (lf 872488965)) (node (lf 29140078338053) (lf 92368641048592) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 1008905283852566580) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 1071946881670430756) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 89619862257680) (lf 135254426697760) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 7084324427007554584600) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 864790088797044788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662138928) (lf 1062957274601717828) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 26939175837705) (lf 864780749256523806) (lf 9003074058645175894072) (lf 26939175837705)) (node (lf 64324987297813) (lf 98967589650476) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 1071941932593037320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 630578716770140168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13745439023113) (lf 98966986162228) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 16912449648) (lf 1548443) (lf 1548443)) (node (lf 123160269340830) (lf 891797948303196180) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375405) (lf 140751985016844) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 140751985098774) (lf 11074183301)) (node (lf 30239724199943) (lf 783705507516235792) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430036103) (lf 116559507750996) (lf 14430036103) (lf 14430036103)) (node (lf 13355938164705535279146) (lf 1062940781927301158) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81000834017446539126980612) (lf 963877532842246168) (lf 1107975676205858852) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 83568118644760) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 963875879145439286) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 1071965573368102982) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 107213927809068) (lf 1071984269159415912) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 137998104920076) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 828737101985218568) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007063) (lf 105560633008192) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389140541) (lf 783713200205316126) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 85222217875478) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 1062927584633028622) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 118758396182560) (lf 11208302727)) (node (lf 101716168335497) (lf 9298113855443775946768) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564237449) (lf 864785690750533676) (lf 14564237449) (lf 14564237449)) (node (lf 139104127639725) (lf 127553751547952) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 12886237248) (lf 8560181054193896308774) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 83570400542744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 1008911877164236864) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 138005219836022) (lf 974935) (lf 974935))) (node (node (lf 117110136283269) (lf 783720904101576748) (lf 9076897092324469669996) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 14227767350) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 698139315632504846) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 1108004264716713992) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 83572547584016) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 864777997390446622) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 137999849668640) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 1071975468100337678) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 972878684514353172) (lf 1597573)) (node (lf 53328528744465) (lf 123154966773776) (lf 53328528744465) (lf 53328528744465)) (node (lf 140750441922748) (lf 963864889532268588) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342520455) (lf 783715955024183312) (lf 140749836845088) (lf 11342520455)) (node (lf 11745452171) (lf 7084261376612771282968) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 7896071250339426730030) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040935654) (lf 1071957876786708536) (lf 16040935654) (lf 16040935654))) (node (node (lf 783705509597364358) (lf 1597552) (lf 1108016358136594480) (lf 783705509597364358)) (node (lf 3691421747) (lf 11678318638) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 85221278351368) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056427) (lf 1108016358136594459) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 107214061289518) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 15033172046) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510338127) (lf 1107970730014720014) (lf 6510338127) (lf 6510338127)) (node (lf 3244321) (lf 140746883858444) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 1107967979624464406) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 1134999474738790416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 117659019165750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 140748495478820) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 1135014318145765392) (lf 140753058463776) (lf 13624254603)) (node (lf 130303739125925) (lf 7084333434206809341976) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232104501263) (lf 8265006135112823734324) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443662547) (lf 1098986071620747332) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244966473436872712) (lf 89620801503262) (lf 9076897063737167347768) (lf 10035244966473436872712)) (node (lf 101716973740197) (lf 11543363628) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014103650366) (lf 639585916024897544) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31337759301641) (lf 117660831105078) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 864783498035593246) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348640) (lf 1044920335634071572) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408175) (lf 1153055654421626892) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3457393) (lf 9076870023447705403414) (lf 1105927)) (node (lf 10847144912192639614982) (lf 9297969740255699828752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15637995717) (lf 123156577517664) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 1107976778201088038) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 13087522846) (lf 972886382169604132) (lf 112711552835723)) (node (lf 61026049810471) (lf 864774696573861912) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 116553870327862) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1107994370387132486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 107214464679988) (lf 1071986468182671468) (lf 1220629)) (node (lf 9002857885867424645268) (lf 12080037940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 891797947766325260) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 1107960283042938888) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 112163272900684) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 783713204097630238) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 140747018076174) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 140748628738080) (lf 13355835527)) (node (lf 128105521160357) (lf 11275534360) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874094915720) (lf 8265006130714777223212) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 130307497500845) (lf 130849266073627) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794823) (lf 13690830915) (lf 1153055656166457382) (lf 43432789794823)) (node (lf 8781505959233624260750) (lf 1008889886931681304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406084) (lf 1008923970718318670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259798) (lf 1130533264412213352) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7822230218758660702340) (lf 94568939175980) (lf 1153056760509939822) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 16912449590) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 9076870015751124008968) (lf 3162383) (lf 3162383))) (node (node (lf 86441664369572614550798350) (lf 684626311821590544) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516127) (lf 918821192918990878) (lf 516127) (lf 516127)) (node (lf 7315693637) (lf 108862053597216) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 9076870019049658892302) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 9003074038853966594068) (lf 1597575)) (node (lf 10625756950164884619280) (lf 6420178585559972954128) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 581699) (lf 864786797241565230) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 882795697320525860) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325701) (lf 89619861782544) (lf 118760543928352) (lf 92919001325701)) (node (lf 26941055131685) (lf 8264852997332330070040) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 8265060175009817395246) (lf 13758980237) (lf 13758980237)) (node (lf 16040902830) (lf 1130538758749208632) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 92369916772382) (lf 140753998102576) (lf 1187857)) (node (lf 16308936883) (lf 13691584588) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 891797947497889800) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585662906428) (lf 140754334629998) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 711652314142883974) (lf 1135002774548742190) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499755) (lf 123159530176596) (lf 499755) (lf 499755)) (node (lf 778327) (lf 1130485979774369812) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 1062926485121531916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 1153022669743390742) (lf 4630814725)) (node (lf 99517145063557) (lf 774698305979777040) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369543813) (lf 105564391194688) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1130504672680280102) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 878288798956634136) (lf 140753326932000) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 783709905562746904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920480632667160590) (lf 918833287546896436) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16309182643) (lf 140750642962500) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 963877533244899358) (lf 1044953874094161990) (lf 9731956873)) (node (lf 103916265447589) (lf 11543642156) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 698136016963354636) (lf 15101272279) (lf 15101272279)) (node (lf 17249042624) (lf 6789068426640514777096) (lf 17249042624) (lf 17249042624))) (node (node (lf 31338296188937) (lf 138549404860470) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056371) (lf 92369580851230) (lf 2056371) (lf 2056371)) (node (lf 15101321433) (lf 1130538756333289492) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 9076473702282449567758) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 1044925280483049504) (lf 4764803079)) (node (lf 783718705347707014) (lf 864770300809052176) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630345) (lf 8264925065921484406828) (lf 1630345) (lf 1630345)) (node (lf 62129722712141) (lf 101165472088112) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112711552835717) (lf 13087637548) (lf 1153052357497307172) (lf 112711552835717)) (node (lf 91277957943850287122169894) (lf 9298023787849274884120) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 117655261069366) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 138004280311912) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182836929063844724740) (lf 107215269986368) (lf 1108019663248212084) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 116560312827956) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 1130531059214909452) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 1062924286098276360) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667656) (lf 1135019269370642508) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091061) (lf 8264952079822667284510) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 118756785651726) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 129749620228128) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 10200989720) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302214667) (lf 8265096202707324796972) (lf 5302214667) (lf 5302214667)) (node (lf 1067481769849749676) (lf 135250333057072) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81605370723237347941498886) (lf 1597518) (lf 140749836845104) (lf 81605370723237347941498886)) (node (lf 35737416622097) (lf 95668115193886) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002017000365523092) (lf 1135023662652325972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577773782) (lf 1130537662458789992) (lf 16577773782) (lf 16577773782))) (node (node (lf 30238247673875) (lf 94568939372588) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825655833) (lf 117660629778496) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 828747553117241358) (lf 6510321741) (lf 6510321741)) (node (lf 3490065) (lf 972855594232954892) (lf 3490065) (lf 3490065))) (node (node (lf 855771350710796430) (lf 684626315713904656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105565935485086) (lf 86868935426078) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778560549) (lf 127553751547936) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 972859992816402452) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 1098959680723746836) (lf 90119)) (node (lf 18144022437905) (lf 98965710602256) (lf 18144022437905) (lf 18144022437905)) (node (lf 11806208975238779502624) (lf 9298167906335885885470) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443613413) (lf 138004682096672) (lf 16443613413) (lf 16443613413))) (node (node (lf 1188963496369373188) (lf 9663963152) (lf 891813885987192864) (lf 1188963496369373188)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1130511270958104632) (lf 7584211047) (lf 7584211047))) (node (node (lf 87420906365063) (lf 14362001475) (lf 134154915053616) (lf 87420906365063)) (node (lf 62125695672337) (lf 10603839518) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 698136016694919176) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852597305) (lf 1130534364192292972) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836371475) (lf 94568939651116) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703145) (lf 116561923440716) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 118757658837006) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 76969035431948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1107967979624333334) (lf 1597587)) (node (lf 1400995) (lf 810740301567524880) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 98967321231412) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342585993) (lf 79170072240144) (lf 129756868476960) (lf 11342585993)) (node (lf 59926672416781) (lf 92369177919512) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 963865985285799982) (lf 14832738445) (lf 14832738445)) (node (lf 62129722695729) (lf 138003206406212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854089) (lf 878297595452440606) (lf 1098997068683182136) (lf 26939175854089)) (node (lf 31339638464533) (lf 1376368) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1130531058946473992) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304224653533) (lf 140753998405750) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963857191810515078) (lf 963869287243235380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 138552827412566) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 137998641790996) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 1044953870201847820) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 1071975468637208598) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 7527055287578597376016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 123156577386574) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241449) (lf 138003206160422) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217674757) (lf 89620398653464) (lf 140753998102560) (lf 42334217674757)) (node (lf 1062952877763625100) (lf 8264952076524132401176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843345) (lf 1135006070466281524) (lf 1843345) (lf 1843345)) (node (lf 8389566549) (lf 1130531063107223622) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 140751985492038) (lf 10134659219)) (node (lf 134702859460773) (lf 112161863598126) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368537) (lf 747682759690207244) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 9076473698983914684424) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507029) (lf 107215269249088) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 738675561106538518) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424565) (lf 891790796242812942) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 140748494503968) (lf 4765048839)) (node (lf 101716168335525) (lf 1008885487811280912) (lf 101716168335525) (lf 101716168335525)) (node (lf 1908933) (lf 8264952087519248678956) (lf 1908933) (lf 1908933)) (node (lf 68726792233005) (lf 138001997414448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 1335350) (lf 1107976775717486630) (lf 918828891447050372)) (node (lf 131403384971407) (lf 9298077831044803428376) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 105560633098304) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 134154915373172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 11275624560) (lf 1153052362060709992) (lf 99516071190661)) (node (lf 65424633159703) (lf 12885426230) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 1107970729880502284) (lf 1827019) (lf 1827019)) (node (lf 3391755) (lf 972878683709046792) (lf 3391755) (lf 3391755))) (node (node (lf 221195) (lf 123156241973344) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 7527136360068471586846) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 140747018207246) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1153011674492731412) (lf 1138821)) (node (lf 53328528793617) (lf 9664315408) (lf 53328528793617) (lf 53328528793617)) (node (lf 141300197728441) (lf 864785697729937452) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 17180131355) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 107213659176976) (lf 1071957873766367264) (lf 9731907719)) (node (lf 11745468587) (lf 756691609017630744) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 1008901980485500974) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449927727) (lf 1044936279022436408) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 15033983072) (lf 1108015258624950320) (lf 96217938911367)) (node (lf 11216124826914795126800) (lf 10604118046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248672278) (lf 85221278220296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105719864) (lf 140753327317100) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 87421443301523) (lf 95668450803758) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845361676440) (lf 138552156323916) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980353229) (lf 1071941932995690510) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 1071933684510359564) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 9076545764274534137878) (lf 1409359877)) (node (lf 55528894341157) (lf 963862688898400272) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128261) (lf 1135006073419169844) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 1098968479434702884) (lf 16577847527) (lf 16577847527))) (node (node (lf 80396297311661228071944203) (lf 79172353941520) (lf 17181638688) (lf 80396297311661228071944203)) (node (lf 90673421238059478307651596) (lf 7527046284777389129752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197556295) (lf 1008905279020384308) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792527921200) (lf 1130533261996294212) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 26940249612301) (lf 878307491057238046) (lf 9076861034940148318264) (lf 26940249612301)) (node (lf 93089501971846011145191444) (lf 11543167020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 972854494452875272) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759301653) (lf 1135006073083625524) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 774711505488019486) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 1130512368053829652) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 9003074034455920082956) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 9076843001849941131286) (lf 13221666949)) (node (lf 56628540203047) (lf 9297942718657935556624) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1135023665605214292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270329483268) (lf 1134996726496591896) (lf 140748494602276) (lf 9887797121270329483268)) (node (lf 61026184060967) (lf 1008889885857595416) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 1008911876090232886) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 95668787241006) (lf 1099005866923688040) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 123156980039726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 828747552983023628) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 118756382867464) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 107215269527616) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 783713201815928862) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 137998776008726) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 1071934784021987342) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 1062940778772611104) (lf 13355786375)) (node (lf 128105521160359) (lf 1008885488885170192) (lf 128105521160359) (lf 128105521160359)) (node (lf 1908953) (lf 918828887084285996) (lf 1908953) (lf 1908953)) (node (lf 130307900154029) (lf 138004279394352) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 12885450816) (lf 9076861025044543668262) (lf 43432789811215)) (node (lf 1071952929991475342) (lf 1134990677303214104) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771093) (lf 112157702864972) (lf 134704738771093) (lf 134704738771093)) (node (lf 974903) (lf 17181638811) (lf 974903) (lf 974903))) (node (node (lf 810731505810817156) (lf 878297596391964716) (lf 1153055660864077932) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 14362001462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 698140415144149006) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 140751984984072) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 756688309945827344) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 9298023791147809767454) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 10402267168) (lf 7852597349) (lf 7852597349)) (node (lf 3260741) (lf 1098997065864609806) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 8707691946493453205524) (lf 1138823)) (node (lf 53330676293657) (lf 9664593936) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441922744) (lf 1008900885806055468) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 90170355744804) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432581) (lf 878297594512916496) (lf 1071964470836232224) (lf 84122371432581)) (node (lf 15772016811) (lf 7526983234382605828120) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601103884) (lf 8265006131814288850990) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131407344877742) (lf 1130534360702631992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908618) (lf 16912769148) (lf 140753461166128) (lf 783713206245908618)) (node (lf 3691405331) (lf 12080971828) (lf 3691405331) (lf 3691405331)) (node (lf 122610110881943) (lf 137997836484616) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072701) (lf 1108016360619688046) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532782744) (lf 917582) (lf 105565532782744) (lf 105565532782744)) (node (lf 794719) (lf 1130538755930636302) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 972867688861040652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 140747555078166) (lf 4630618117)) (node (lf 99517413531813) (lf 6420241635954756255760) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 123156577386550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 140754334023716) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 10200834072) (lf 1071986461069115424) (lf 11476787339)) (node (lf 103915460010125) (lf 7527055291976643887128) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 9298023803242437673012) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 1130537660042870852) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035244966473436856328) (lf 86866653634590) (lf 1153056756886061112) (lf 10035244966473436856328)) (node (lf 134702591025331) (lf 116559775957036) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509781) (lf 1130538755527983112) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720439936224313406) (lf 972855593964519432) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 18143619751945) (lf 123156241842230) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056383) (lf 92369580572702) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348640) (lf 1130531059751780372) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457327) (lf 1153056753933271052) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1153052356557783062) (lf 1006706695)) (node (lf 96218610196615) (lf 79170072133648) (lf 96218610196615) (lf 96218610196615)) (node (lf 13356277897) (lf 138549740404848) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 1130538757541249062) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 1376419) (lf 1062968270321975332) (lf 95117487743109)) (node (lf 34637770711055) (lf 7896071238244798824472) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 123151745400886) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 1130538759688732742) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29138736029715) (lf 11274731555) (lf 1099008065946943596) (lf 29138736029715)) (node (lf 31339772698647) (lf 105565196386356) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 1130512367516958732) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 140746615422984) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 112161125695564) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 810734797969588254) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 891797948437413910) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 747675606690611214) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 101158828245024) (lf 11208417415)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 130852286480432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863536647) (lf 13691805772) (lf 118759604289584) (lf 43433863536647)) (node (lf 35737416622125) (lf 1134990677303492632) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117540287063797563540) (lf 117655261069390) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577872102) (lf 1071984265065775208) (lf 16577872102) (lf 16577872102))) (node (node (lf 954862087049461892) (lf 864785697394393132) (lf 1153056760912593012) (lf 954862087049461892)) (node (lf 3825655861) (lf 112163071557696) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211535) (lf 1153052355618258952) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572064459407374) (lf 7084234350616960499728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 9298077834343338311710) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 138001997414432) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 1153052356020912142) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 9076861015148939018260) (lf 1204363)) (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 614467) (lf 918829992770109486) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 891802896575283236) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268778629) (lf 107212047826960) (lf 1071965570347876384) (lf 10268778629)) (node (lf 24741897609229) (lf 711652311524687896) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 963865983540903982) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 140754334187576) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 107213659291678) (lf 972886383511781432) (lf 9346855575561)) (node (lf 16308920467) (lf 1376334) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1130512367248523272) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585126035516) (lf 1130538762775740532) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 7895918115861830975622) (lf 1135014320159031342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 14227996756) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 85222083526676) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 1071933684510490636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 1153029266813255702) (lf 9463472261)) (node (lf 99517413499013) (lf 8264916043329066860560) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1008911880922333248) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161895) (lf 882796796832153638) (lf 7584161895) (lf 7584161895))) (node (node (lf 1155085) (lf 92369916723224) (lf 1108016358136594464) (lf 1155085)) (node (lf 1062952877763674276) (lf 810731499434704920) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339945998) (lf 9298077846437966217268) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 140754334285892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940489) (lf 1008895937332641822) (lf 1062968272603676742) (lf 9731940489)) (node (lf 101716973625493) (lf 138550008840236) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 698139315498287116) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 972858892499451912) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330428900450345598996) (lf 918839882200670272) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1400987) (lf 1134999475678314526) (lf 1400987) (lf 1400987)) (node (lf 17248821471) (lf 140747891441684) (lf 17248821471) (lf 17248821471)) (node (lf 3211569) (lf 747675606019473422) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 1062939679260966944) (lf 2617368583)) (node (lf 1035923583082487970) (lf 918813494055895056) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15638143175) (lf 783720900679024684) (lf 15638143175) (lf 15638143175)) (node (lf 62129722662957) (lf 138001057775664) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 774698310208405636) (lf 11678277678) (lf 1153055656032239652) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 918817892102406168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995510293) (lf 123152819290166) (lf 51132995510293) (lf 51132995510293)) (node (lf 134705544077493) (lf 129756868862060) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980840614172431630340) (lf 112163273637964) (lf 140753864687732) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 117659824472116) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 1062934733606715404) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1071931485487235080) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850651272) (lf 117660831105102) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091053) (lf 810734801861902366) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1044913185855242254) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3473791) (lf 130849266073632) (lf 1122313)) (node (lf 1044928033423917192) (lf 105563317338136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 8265105209906579554348) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930401964) (lf 138005219033136) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81605370723245044590043146) (lf 14228414548) (lf 118760543928368) (lf 81605370723245044590043146)) (node (lf 62126769446959) (lf 98966650126366) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834291348) (lf 1008923971792142422) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259798) (lf 1108013062084804712) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 30238650343447) (lf 107213927071788) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 123158187999296) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 882790748645785614) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 8781289767206029213708) (lf 3195157) (lf 3195157))) (node (node (lf 999886538786652302) (lf 86871082516496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 1134993975838097438) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 138004279394336) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 1153003977911222292) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548871) (lf 3408207) (lf 1107966880112705556) (lf 548871)) (node (lf 35736342749209) (lf 9664118800) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238511067168) (lf 1134993975838375966) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676933) (lf 134150821412896) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188963496839159814) (lf 10939924496) (lf 118759604289568) (lf 1188963496839159814)) (node (lf 3154485291) (lf 123155503644696) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 864786790262161454) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 891813891691561016) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387271) (lf 14362894422) (lf 135254426697776) (lf 96216999387271)) (node (lf 62126769446929) (lf 116558836432926) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 1130481580922486792) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105818216) (lf 1099008061853302892) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 47832446984211) (lf 107213927350316) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703129) (lf 117661435084876) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 1044920335231418382) (lf 16980386013) (lf 16980386013)) (node (lf 3408159) (lf 828739301008474124) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 140747554947094) (lf 7158066364012550996100)) (node (lf 1466531) (lf 92368640851984) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 864790095776448564) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342651529) (lf 107212048023568) (lf 130856380121120) (lf 11342651529)) (node (lf 59926403915789) (lf 1008898685709058072) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 1008901981559586862) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792662171752) (lf 1044942876092203076) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 26940249612303) (lf 89620801306654) (lf 1108004267937939512) (lf 26940249612303)) (node (lf 64325255864357) (lf 16912810108) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1062934733338279944) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 140754334695542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 963877534721294388) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 15033303136) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 882790749048438804) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 1062968268711362572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 1098997066401480726) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 783705505234534416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 11275206734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108541542568) (lf 1044926383417786406) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887652990688889487364) (lf 107212584697880) (lf 118758262046756) (lf 9887652990688889487364)) (node (lf 1433647) (lf 864774695634255896) (lf 1433647) (lf 1433647)) (node (lf 15034056848) (lf 918839882200645686) (lf 15034056848) (lf 15034056848)) (node (lf 8389566517) (lf 1062958374113345606) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 1135014319085289502) (lf 9076861042636729712710) (lf 12013707411)) (node (lf 134702322458773) (lf 11677581358) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272217) (lf 1130494775330652172) (lf 15101272217) (lf 15101272217)) (node (lf 3187075) (lf 1153003977105915912) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 1008911880586788928) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 774706004842872862) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 747682760361295894) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 118756785520654) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 91262686642208) (lf 9597689991)) (node (lf 92919941079177) (lf 79172354031632) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613961) (lf 810742498443296812) (lf 1613961) (lf 1613961)) (node (lf 110016382146554406048989228) (lf 14496784432) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401540) (lf 548918) (lf 140748628820006) (lf 918828891648401540)) (node (lf 131403384938639) (lf 963853888912998424) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 8265105220901695832128) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041811574325428) (lf 138005085618292) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108257235077) (lf 13087604848) (lf 9076870070726705397868) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 13690830902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 1130538755796418572) (lf 2056415) (lf 2056415)) (node (lf 3457291) (lf 8781478916191355863048) (lf 3457291) (lf 3457291))) (node (node (lf 1302683) (lf 138549404860528) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 864777995108745246) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 90170355646496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 972878684111699982) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 118757188304916) (lf 1204357)) (node (lf 53330676293663) (lf 116557896908816) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624304824) (lf 918828893258481708) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 17181138976) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 774708755769425936) (lf 1098979471933243424) (lf 92919001325703)) (node (lf 11611234443) (lf 6346391613663047041048) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 95665028251694) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449731119) (lf 1130531062167699512) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 1335408) (lf 140753326932016) (lf 6420178585566483398790)) (node (lf 11216124835161333678096) (lf 138549069316126) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248573974) (lf 738675560167014408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072827) (lf 1099009161364930670) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881064) (lf 14227767374) (lf 105565532881064) (lf 105565532881064)) (node (lf 1826911) (lf 1130534357884059662) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 1098955282677235724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 828744798566744086) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1008898685172187152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953868503918561476612) (lf 105564391079990) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 1107975678689460260) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 107212048302096) (lf 1071984262045827104) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 774702704026288152) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 7527136372163099492404) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 1071964473856475204) (lf 1990771) (lf 1990771))) (node (node (lf 26940249612297) (lf 918821190502998046) (lf 9076870042139403075640) (lf 26940249612297)) (node (lf 93091568025198314593337380) (lf 105564659515436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1098963530357309448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 8707493781512778776584) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143619768329) (lf 10939383862) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564851) (lf 783718704742776862) (lf 1564851) (lf 1564851)) (node (lf 193520556818524) (lf 118757658886164) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457325) (lf 9076861010750892507148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 1153049058022850582) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 810727102998806544) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630405) (lf 1008923975550238806) (lf 1630405) (lf 1630405)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 10940039198) (lf 8707691955289546227748) (lf 95117487743115)) (node (lf 61026184060943) (lf 1134990677303017496) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 963882476215304246) (lf 16309199059) (lf 16309199059)) (node (lf 112434676543674628493180980) (lf 1098987171132375110) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161436819) (lf 107214062026798) (lf 1108013066178445416) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 11677859886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 882790748511567884) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 1071931485487104008) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 1135012667535679552) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107765) (lf 7822203200455068467230) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1130504671606538262) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 1098956382188863502) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 1071947978161569824) (lf 10134610055)) (node (lf 128104447402121) (lf 1134986279256981520) (lf 128104447402121) (lf 128104447402121)) (node (lf 1777801) (lf 94563234922540) (lf 1777801) (lf 1777801)) (node (lf 139104127590605) (lf 129752774836272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43433863553039) (lf 13087801408) (lf 1153052357631524902) (lf 43433863553039)) (node (lf 1071961176664260750) (lf 8265105198911463276568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 1008918474234003532) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 17181925592) (lf 7986667575) (lf 7986667575))) (node (node (lf 954846693886673028) (lf 810742501865848876) (lf 1153056760375722092) (lf 954846693886673028)) (node (lf 1515577) (lf 15033172022) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 85221680873486) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 9076861008551869251592) (lf 3244301) (lf 3244301))) (node (node (lf 18144022421519) (lf 6346364587667236257808) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 7822338308443889827870) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 16844718112) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 1108004265119367182) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 972886381095862292) (lf 1204359)) (node (lf 53330676293649) (lf 138548129792016) (lf 53330676293649) (lf 53330676293649)) (node (lf 140750441906360) (lf 94569275195436) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 137999715532836) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454789) (lf 810737552788455440) (lf 1107993268392067104) (lf 92918464454789)) (node (lf 15771984011) (lf 711652309242986520) (lf 15771984011) (lf 15771984011)) (node (lf 13758980293) (lf 864786793483468846) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877742) (lf 1130537659237564472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908614) (lf 16912449603) (lf 1108019656671526960) (lf 783713206245908614)) (node (lf 7717969971) (lf 1376310) (lf 7717969971) (lf 7717969971)) (node (lf 135804250415303) (lf 882790748243132424) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037532) (lf 1130538762373087342) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118208171532435) (lf 95668451278894) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 16912449614) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 140747891392526) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 9002749775282748817420) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 972878684648570902) (lf 2483200005)) (node (lf 95119098552453) (lf 7084324422609508073488) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295867589) (lf 11275206710) (lf 14295867589) (lf 14295867589)) (node (lf 15503777959) (lf 91269867372582) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 10939990040) (lf 1099008059235991584) (lf 13624270987)) (node (lf 130304812884133) (lf 783709903281045528) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879339946054) (lf 7896125296833490157620) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 1107993270875504708) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 107212987547678) (lf 972886384317087812) (lf 79724190736521)) (node (lf 134702322573477) (lf 117659287601196) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384981) (lf 140747891343368) (lf 14564384981) (lf 14564384981)) (node (lf 141304224555201) (lf 8781289765007005958152) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31338296188949) (lf 10939662390) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466539) (lf 954855490583167006) (lf 1466539) (lf 1466539)) (node (lf 193520556818464) (lf 1062934734143586324) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506479) (lf 675618011578810382) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3506545) (lf 9076897045045469675542) (lf 1543577607)) (node (lf 127005338443943) (lf 1134986279256506384) (lf 127005338443943) (lf 127005338443943)) (node (lf 1777863) (lf 6641611587432091074604) (lf 1777863) (lf 1777863)) (node (lf 9224444023324234301610) (lf 140748629696550) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 1597608) (lf 9003074047650059616292) (lf 112709673787525)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 7516831798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 140754334302278) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801122323) (lf 11275624502) (lf 1108015265201700972) (lf 46732801122323)) (node (lf 65424767508519) (lf 112162266251316) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 118757658820620) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 1153011673687425032) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850667668) (lf 112163273179212) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980123837) (lf 810734799580200990) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 1153012773601722382) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 108856349163552) (lf 13355901063)) (node (lf 128105521160329) (lf 95667712540696) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302231115) (lf 918828889500385324) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598604) (lf 134150821412912) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43433863667727) (lf 1335374) (lf 1071957873766367280) (lf 43433863667727)) (node (lf 26941189365777) (lf 11275583518) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406036) (lf 123152819290190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577872086) (lf 1130534363923857512) (lf 16577872086) (lf 16577872086))) (node (node (lf 954862087250813060) (lf 918828892922937388) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558553) (lf 12885540928) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 85221681004558) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 1153056753664835592) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 7526956208386795044880) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 954849988058923038) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 14496784416) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 1153056754067488782) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 1153055654958497812) (lf 1335435)) (node (lf 319523) (lf 8264852992934283558928) (lf 319523) (lf 319523)) (node (lf 680003) (lf 95668786544686) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1130512369127571492) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342520453) (lf 864780748316999696) (lf 1107994367903711264) (lf 11342520453)) (node (lf 33538393350181) (lf 810740302104395800) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480325) (lf 1008901980485697582) (lf 15906480325) (lf 15906480325)) (node (lf 62129856946281) (lf 891820488761327684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143082831885) (lf 774708756708950046) (lf 1044953873154637880) (lf 18143082831885)) (node (lf 1089970077883973778) (lf 14228455508) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 118211661586583) (lf 118757658787848) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 140753864188020) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 963857191877664914) (lf 98966985687092) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516123) (lf 138552693194836) (lf 516123) (lf 516123)) (node (lf 778319) (lf 738675560972320788) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 1098955282677366796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 972886381230080022) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 774698308261478416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 105564391473216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161893) (lf 891803996086911014) (lf 7584161893) (lf 7584161893))) (node (node (lf 42332338626571) (lf 107213659242520) (lf 140753461166112) (lf 42332338626571)) (node (lf 1062944631225090188) (lf 7084360455804573614104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339913230) (lf 1008905279020580916) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 118760544624710) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 86868935335966) (lf 1071975471858434118) (lf 79724123619464)) (node (lf 134702591025317) (lf 98967723868206) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384921) (lf 698140415009931276) (lf 14564384921) (lf 14564384921)) (node (lf 141304157438144) (lf 1153002877594271752) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330428900450345598984) (lf 918841539252813888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2056363) (lf 6420241643651337650206) (lf 2056363) (lf 2056363)) (node (lf 15101305049) (lf 140754333892628) (lf 15101305049) (lf 15101305049)) (node (lf 3244337) (lf 78068547059726) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 1071946878649925664) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 8265060158517142978576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564253833) (lf 7084360466799689891884) (lf 14564253833) (lf 14564253833)) (node (lf 68727060930637) (lf 107762541953072) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918813498284261508) (lf 13087653934) (lf 1153056755543883812) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 7896125281440327368728) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 7896125303430559924288) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 138004548747372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516071190675) (lf 13087604814) (lf 140753998905462) (lf 99516071190675)) (node (lf 65424633258007) (lf 123157382692916) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 1071941932861472780) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 1098953083654111240) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 10939662414) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9297969747952281223198) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1062934734277804054) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 1071934784022118414) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 134148203610144) (lf 9739988966106397196292)) (node (lf 8560118005452542083208) (lf 112160387203096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980235) (lf 963864885774172204) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 17181138992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81605370723245044590043142) (lf 14227767363) (lf 127557845188656) (lf 81605370723245044590043142)) (node (lf 62125695688721) (lf 10603642910) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 1135030259722092640) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 1130538761970434152) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836387863) (lf 954857689941966892) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543157) (lf 12885819456) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 1130511268139532302) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 9076473701182937939980) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459926) (lf 11275468816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953509409) (lf 954849989938020382) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443580645) (lf 129752774836256) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 81367081943060) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p36873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc153822ea5f31ac48f752f7815e044a97ac0af021d038605780e0a5e71c3c39e46fb8d621b9237bc6f70bae1bea978c6750e71470e0f391c30ae9098e111863504c54bbe3478abaa5db0fd491752eb8d1649ca974c3b105794b9e20983f725c31d2c97047d791020e8c3f287d6a5cb0da4971c87b0f9721843e552e1950e4b7e1028b0aa5bb172c34a4a9ba5ba2a6c10b820d15252a6e96e8a9b04162b5a96ec205042608445f452db87ea1a52394c729042e084c53e52d9a5b208441058a70a5b329f41028b00a5af02bc06f52d583d6037a969c4cf0d794b460578110a4cf499c87f52cf844a0a3c01352a580b64a92966d183071605b2965c35704a54b261fa840ea58f0b1c34b52c58032179a961c6232583106c22252bfa2b61c1489352bd8c5e1a4a42cc41b00ca111a426c84d10b14aee0e5819ca23f1c0488f52b9839e05ba95bc3ab077a0aea95ac04d02dd4ace11186310bcd43ae02c805b21d54ac610f81af06ca01fc957c25314d746d43ad4a53858e1a62528ca6b14a61b145284a6b8d8e1b2c53552ad81061e5e3cb92ab90ca1d723dfc85b0f7d4aa63208251254f46d441c47bb90c61eea952c41b088a4a8e04192a18fe6218c3ad487590ea21dc407529f802e0074088529d851a0ba2409c86110254a6e2f387110d6e15d294cc6250c8d4a5e10e921104654a561f1840090bf21b438587518ea2217a949c4190861110e20d8442a523218c3f9528f843a08ba946c9ed070628a27fcc1b5035e06ec7fc528b85d21a5a944c2550d2d4a1e9438d0b03523422943c1b5035e3662359c7110d654a1634b828d07851ace3598574806f0c942f8803704614a0e36d8726a50305140b7527f83fe0fe434c40e7832616a410140e381c60034073527d83c20fac0be81f0a4f707841f780f703e549761f1925c8da31b5c36885e6a4f31bac396527787a2199438e52758b6a101424ac82d105e1f820ffc1e703fd1246248854f092949ce2c1865f232949c628692130f1149be544820516191d2e109820d14e11ca6543821116f9105e2c6872882ef1c3c39387290d6218142f3417182e2003c0bb4415882e0e9420a474980121d2c3a4526d8166126c070444d80ee1132935c5b50e6649a68c388248f0321843c0444d8846149c319844ca4cf43d43819106a4cb088c1368260a4af016c094812b24ae41da931c5f1045d495e095812924ad49862668174a4bf17fc323525d8796101292dc145034149667f78fe90e063f9a92bc45720f149562108221009e009a929c4cd0ae9494614682ba8efb21943be4d8f9b1e36342ba524fa49a20ea3f7c8230fdd49364328796a4971ac437c524986e22a7a3cec14500960d1c0b9474f8e9e1e7205dc1eb0175491e05b8110a48b18bc31b82eaa46b08dc01347578f1e16d43ab88308f0b48d43c252438d060bba920c7530f1546a62ca8687097e1ccc404d1a9101148fe3268692a47b18d4130523b8446098a91cc14b033548de0a2819aa46b21dc412523382c2059c01352318bba1b82917c28d05dd48b62c484f4a457108c2265229a42e16d2913c4230c6e1132912c2230c6e098a911c7eb0edf216c3b7522187ae104a402c87710091dfe426877e908f216c423521f8d621b7a90ec70f0e51486e43287e8a43318dc1304007800e00042f986670862211c42d87ea902b21dc40a47538ea620223d6c86b0f59485e4348826a42b205443b8866903320bc40c52138ea2205a908c7ef10461e6a907c58d095548361ea91d6a417064c0ed5209851a471a903c7e910ca20ea902c1e703d60442901c6c7079e1c6a900d1e90d5147fe3a887cb06d147f63168692a3f70a341754673851a19cc11c82bca3f3172c37a51f7a1461c1484351f58bae177434951f38b96173434951f18b3e46828f7c62d0de947b634391e523d71aac8f4c87510ee213a429c75310a5479e8c38866a3cb167c8f1c6870e5947861ea840ea3bf0f548eec38b081d46061c39180a3b70dfc20051d9844a089c1e151d5a3aa100a8ebc28d058147568bc8732a2fb1a1c8be51d38e02421a8e8c70f07ba19d439547598eb21f1c1b451b987c246e28e7d1bb080547363a9877902611dee8dd84008eab1d543bd51cb87b20a3411a91c72393129c15e51c7846a0f6415d51c5821a08028e1c14d03fd1f0e43587c2a38310942138574a327132c28646ada3261ab28dec3cb07ca0c0c33091bca37f0a341ec83c2a37b0dfc36384010e3246ee43487dca3730c4c1b451b782d207728dac8630f3d46c607b91b0a3671cc48bc84068d371a247e646998d32175434d51b18d163f3208bc0ed2315045608a8015022d46be44091ad88021f8e3ab87e28f731d5c3dc51ab8d121bb439748338d0e167c376872c8e8f1d1c41985c8a353215443e51a78e660b7443e87b590aa1ed28d2c6892347168c39951a18d0e1cca8cfc16903ad467616e884f0f6321dc3d8519b828a009a8ccc1e70401465e26684f6a32b1aa438e919390a221a64358868a323078418383e5080a07cc8c7c7db231b21dc3c2518b8b42078434383f30e6607cc8c4c87f0f1b20bc3c6518790ee21d28c2c54f0979460e1c2918187a6103a8bfc3d9057945f61f3859f0e6645ee202917990ea21dc3ed44098b2616d2203c409072e101a2dcc0a703b916de2dc854b0b6d45de32b83bd0ae9) (ReplayFast.packedGroup 6 0x1c148b5539ba67e4e6600e81a0a67f188c03291b5267e09429cbc2e7272b18c491d51f785ce47da925c63524954e4e2d98769104d03ee02f9349059e03ea07fc2950bcd03f63b980ff000a03f29c8c6eb15cd13c6278843ea71f175433b538d87ee104a9c5c6252601488e2f980ab006a0a94065922325254e268f99298a70f18949c2c5fd0c8d4d0e0309342a7070d04279538187ea10429bfc62f24554df62c284f490871934421537b82c605429bcc5f726dd4dc60c08446a6d317bc3f4535587ee07ea99ed329088d4cb6181917ca64f169c0fe531b88fe02ea70fce1d1c3e15d298bd2b10bde00e441d921b26dd4c4602e9368a5bf186412852b18bde1902941d32726651ea63d492c28eeb03243b687748fe747d43f952798b4e4662931c625247d1ea63fd87a904a147de318825ea38b47049b851b98c6a1bd28c8c057256145de02c9310a23f083c3734877841646423f4c6190fd121ae2f593548863106421848658c364cb2431c71322ed21868fb90a890b701549b446678d42199a42ac0592661210e210931a9083019499e483788364c5a417c6ff223d20b610e92629047084c96f41a38376068a410c70f250520762cd927883e707840f94233843a08ca118c21d046110be20c842e886b106421a481b86e246e20fac1e103e907c60f081f0849f087c12744478836111a128c21f04a11f961fc91c48f9f1f943e7478f8fca1e3a056c82f0159202e417882c900720bc40547d9905e200a3c1c82f0f051d8e3ec87628e9b208c3a647f990461fe23b8c8230ee1192e42a864a8e8b21543a2480190aa20023bcc8550ef11f1643087c48fab21ac3ea476990d61da23b3c86b0ecd1ffe43587fe8fa721dc3e947c790ee1f1a3c9c85b0f251db6432876c8013218c004464b9086192a3eac8410c95172641b85c88ab320842ac47d3903615623b4c81d0ab10e8e3ea83a28ecf1f4c1d140ad8ed202b23a2c767015900263a280088e9b1d3400453218e421814990534980be4d22999c06526654c161109304a5a71c44969422f8bea08ba961c0652585039e0f380e6882f1c3c20b527b8b4249ea8f0c3f523c105460f481508d7b1c4435e425f8446097a12ec22304b9120e2128482848f0884123424584420912120c2210481090e110824284b7088c12d443f884210fa32bc7130cad1c9e3878726863f089c18f44d7884e135a11fc221047d07f60f381fc8407079c10141fb83ce07ea395c70f0e554dde03a923ca4cb01d4932522580f248928e8c58d23a14dd63768a06a553133429442c5831a009a15fc2bf07520b12953c01d01b949ae32686768f531f643d44431806a030c21847f38c5a1bca3f4c21f059a1a8c95444dda54e190226dc0b7022511162ca926a886700e420d883b1072219443187e90fe610c42198447088a137426d859908ee205e2ac88170a194dce111863504b948f6111923c902321ac40853718d6615d40a684d6a44f01e49135303829215d2277c4ef26054dbe20c843284a7087c1295343843e18649a1532d843e4d2416b932ca6db18b4980536b823a020a99bc07504c54c8e3029336903f087c9914817902e218440f53698c324cc29b3c0b30ae94d96039922aa6c717bc30986a30c814d860958082a5971ac430592ca8ecb12f4056880710d61d929afc6350de54d763278574a6b719349acc7210ced20fe3b1883f0c814d5e41f8762a6ab1a943205353a5560212291ca6b00fd1476291851ca6a3162427b484590ca21123b9c8630ee5212e42d884a8ccf0a942f9848b0ccd4d3e3cf830ca69b007408c47bb843e1eea9a5c2a50916032a3e8c8770fa20e8a998c21f26614d2630d84b525814d1e35886f4a433088c90c44fd807e02a227cc4f90aba13f23fbc3d505751dde2ff929881f703ec3bb87f6a68b189c32347bb84a20c3c3cfc7bb0f3d4d0e1aa82528113087c04446678c92199a9a0c5d90bb6009a99fc2c702254cf620d8365262e4ccc993d3270ff1147628e8574a6771c8439d483590ca20d42e4426184460982965c4f106821b92044c6212595021e326867a8003021c0008088a67310640188432a4b7070c92d45318a6219da99bc6b10e421b7a99ac29507854aae95587e8a667087c3118252a4cb18ac93252af843e06cc1aa92af010d4cc61658250a65f0b1c08c532d8ff24c9c128532b8fe606cc431875b01094ca690d87f4a64f208c3d345158c5a14548f753258c5a1bf428ac5dd0d39144628a85110ae94c8e1668250a64319e4298c5dd0dbd14be29785630a614c7e29c931d899a14b298dc6b10c16179a98cc36506a54c5e30f8507088d4c56042876190461d8201bc21d006d0d4e10f83528eef216c3bb5313801e002c0cd5311843e0944535808486a718640308252869f0d4c1d3834ea43301e490c530f832616a42964c5fa61e32d41e88c5ea61f0f2c1e383c918d14c3684381a38372400a0cfc1a3002e067a985d0c320ca0cac80446e787ca165c93a46e3828a05b2340c6e70b9e1b8a33ec6810b9a19f2984c46f0b891ebe42a87aea60f0a1c16e53058c1e091a981c4e50ae94c063268694a5ff02bc06e52fd8d621b8297dc6b10c161b82100c3ab074a169c1004fe98bca009a7d2cfe91fcd3e8e7d28fa29fd33fa43828fec9f531ffc4358806907f1f6441f4fa59f521c147d2422f843a)) (q (ReplayFast.packedGroup 6 0x3ebe037934d034903369e48f6f025e458430b8faf21b2086417e82f50c824ac406685ed227212148b5915709d2503205fd3c9017e0dbc14045059fe201bc9cb8432868713fc7d790d9017e4f247b79257273e41441a182650a090d0e9e480bf0502496c1a1539f817e4f247b781b3030244b4999826521d9495e7f8807100de43b48288181266545de9e48f6f273e020a7d7c0bf1fe24f241148faf00e209f27d7d16124ae451c8bb8faf27923dbc02d910d273b00bc09592ad281d45de9e48229017e3fc421980af04fa0b9c8bb53798b5207fa92bc4331fe201cc9e48229017e4e5c13e51f7810a495c00051778272044a05fd3f5228e4de49e48f6f017e436401793cf0f2a4a3c41c939d22ae10cc7f891f721da188c236917722c14f3e8a384331fe247dc876862327923dbc02c93cea73b455c8a3937908663fc48fb90ed0c464f247b780bf21b200bc02c80e90d063c2c041875d0eb649348da928f04624ccc12883cd06260fa414387670f660b7417c9409283145de8bb8640a6f302fc86c85f122c210cc2f49298a2ef0c1488640bfa7ee10cc05f941d22c12a7e26f9378817f4f247b784331fe247dc8768059017e4e748bb901d009645bc19e916b048a17b43079139006202143ae921b22ae4dbc0e786cb153d45de05f84331fe247dc8768623279245dc7b753cfa36a294c128539d88663fc48fb90ed0c4644b49e48f6f017e4e7480e9177805a294c8bb539da2de4e7205fd3c91ede02fc282d3dd225902fe9e48f6f017e0cf49eb901c817f069c9e89051017e0d0e9e9901c817f02fc1108ff1009605141a18245047e174401392cf015e0b0205fd3c91ede3fc40379051279e4f247b78ff100e6451ca159161086647dc8768623083601bc828805901d21a0c785942d0f4e4ccc05f80010eba1d6c94892c3088e455c2828503030e4ffca19d21b00b2087c01885ef0e924dbc949847b286315fca17c4bd0ea6156205fc4331fe247dc8768073228e4f247b7805900de4144a159161285a1e9c99993f327923dbc311841b00b2087c78580850eba1d6c90d92912586111c8ab8505030e118c3a4913908f617bc9f880bf252550b69e48f6f0ec24fcc042542b8c064a6421951f780e247da16ac5dd0dc90b462f8802f0c3201543ae875b249a46d4416823110b64b7c1298313079a0b4416a87d10f560ab2a14c321284f073c0b85425808e090aa11c855284350843d353e980964fa2a10c7610105507e2d49198a83b180c94c541b84d209127f8d1571fe2506623691608d6b1ad418f5417808a05d2a0ac5c3098d504e03a82608687012c1a186e2a2df012c306834704893fc69fb915727fe455c30b93c91ede44347f8812500aa3c2c01885ef01064a943ae875b095e12cc90d92912526111c2429401017a45bca08c5c3027e131aa07c5f127855036307804f087d502e915851922ad502630b802f280f17c4a015405806202129fdc14909ad4fb62ee85cd0dc94dae2f886130d464ed49e15167805601549b54433a2ce4fb48b093fb22ae10cc3b0883d28094f56132921888674f247b7843300b64fda219d3c91ede10cc7d7802b27aa020aa02d16727da458430992b127fd500e41f8082a7f31214949443388664fde8a393f588ae455a9e9d3c927ae3dba9cfd3f7217110ce8b393ed22c2184c9e48f6f0866046c9cf93f525494e7e25a81391fe110ce9e48f6f00b6459c9f691610c263c2c9cf80290092011489c901d0bde4f4c320883d0ec210cc0d58084a7a74fb48b093fb22cd4e7e9e48f6f22ce4fb48b08613273e3fc425a93f527a64a929cfd3c91ede4e7c0189402a73f459c9e48f6f00b64fb48b0861321724fe496084b1095a111c05e8f0b273e40740da80850eba486ca009403a2724ff625092d6a73f459c9f691610c264f247b7805b21724fe422384ff258212c425680bd1e164ff48ab84ed08c644e4a0087f10ec602140d3939f0a9150062f793f0a7fb459c9e48f6f00b64fb48b0861321724fe496084b1095a111c8ab93ed22c245ac2f680bd1e164ff441d921b27e24ffe2319138a7fb4fb48b0916b0bda459c309864127f71a8c88653f9a7923dbc02d87fb0ec64fd404193f7825e44329fad3c91ede4fce018913908c6455a9f6d3c91ede44349f6812f21714fb69f6846522714fb68b38459228e186c9e48f6f00b644347858031254a020c25684b10eba1d6c90d924d236a4a4440f844721da4fb486c85fb27864fc69b792930afe132c9f7c493100215629f6c62b04d24fae3018646903f187440f53e984e6180c9f3c33d04894f9630e8854a7c30c9c9f053e38bf64a4a9edc61d005604749ed53e18bf208c29efc47d0cad4f760dd90b8a7b70b5c9ecc08314d609429ebc1b521714f5609490b8a7a7048c85c53cb80aa4f2a9e8d3c91ede4f3e0d790b8a79b18ac32353cba6924a8404053c988de455a9e3c0ab018d4f160338137015e4cfa9e1c03305424a3a9e0c039064a08c29dfc06106aa094a9dec60d04894eee0b49196a773063c0a853b787ea460a9dad24d107619029d9c7990ede031a3a7c7f10e9e08c29d8c0650c46207a9d7c03b0be24eb49b787e7243646d441d825105f219029d6c5fb251e48449b753ab83de27f29d4c60f04894e9e1ea840f274b0ec416053a38c1e090a9d0c041047d4e7e2e1916ea73b) (q (ReplayFast.packedGroup 6 0x3b1c032862308423aac01a83bd03be0ecc2f7950f2a261fbc3fc936f25264b04223857f090e132c2cc8769100e12f407482cb05d2237aa89c0650c4607ac0f387a7262209446c582c72a2304ec087550f88423aac2118ec70c76392c03280351a4e0a04095833d067e020c6db8f070eba486c54f550d83d207ac1118631004e542e2ef86929297108475585fb054200d42118ec7129609bca828d26912322442118ec7105a252c3cd80a50ec2349ca84c05b0105541e9da882caa0b016c06655038ba2108c2109503054a236aa81c1e91a9e354c6a185f30486099413382691a9a34046ac803100b61a9430b8641107620f490d876126de021426c81a7037205bc69e496d83d207ac4b6896b004d54061518d42a9ff07ac0f492551a9e184c11194f9004e108c2e88d5304864d2413386411a76340441e803100b61d8404194fd82364812a7cc1eb03d249546a780290082012c6808d3d262e190426f883d1ac21d8430694fb0372353413294f8a9f707ac0f3800106c2046c0888d3a9043162c1ed8820a9bb085ca6e54f9867e0902a7bc25504ae48aaa7ac6070c0a13caa79c7130ca615d2a78c21513d506660cb8199004d53be266853709e953b61a394d6a9d70a4c17746d98af6124a369c6d30db2179aa74c59528f649a42d954e1850e03bca7054e78bae172c37254e58b52064c0fe54e38b52064c0ff54e185ee0fc434791a6a9bf083407681f30f0b1e142db42af8eae07ca155c2af07360aaaa6ec20d1601536e1fb8740a9b3193c241549f87e6527aa1cc57b2871535e306824685e3095413c42ed85e20ec417652778af650ec93b54d583de1432a3bc59d28ed534e3759192a9a31984a67c303291d533634782dca99745e439854c9862603b4a3154c78626518aa58c587296153162d285c4a98715f4901415189aa0542a60c3f523b952fe1eb87370825528e2d183f30de2528aa5ec07104b5468e1f991a2a9771ce420a51a587de4692a5cc609048552de07b87b985ba1ee425e54b587ea4602a59c7370e4e487416ac60505aa19eaa58c737243952be2c1871ca95b1bb418987d70e610cb614d832ca95701d491b54a985f250f2a53c3d3082152961e99146a947062ca50c735293f46240fa524381d2490aa4dd49b05b9527603a825aa9371e343db50b98b0a42e2a4cc62d0d29525e2bc85ae855b0a1c17c82aca92b160c93b432f87420a6c197449388ee124aa49c3032923198ca47c3e7291b1a1ca45c59f240152263a685c8a90f0f9c200548587ce516e2cd945aa9071baca05c3e70e61214640c850c8aa74804354855328162142a40c23506320d22a3fc82528fb461ca3dc595221921d626586eb09c621d439854798b3a461ca3bc3f328b551c606a9470a8eb461c8d0c5a107e64682a39c6890e6551c60678026a8df08d413c477b8ef61c6aa36c5a3221940762c0870b203a1c6aa35d1bb0e3951a63439200a8cf47a4353546584920d9a3e2c3cf0f89518e1f5859d03161bbc0fa836928c31f2c3c452618016005c2d2853d0a5649840ea545f80e20bbaa2ec6ed0e624584384545b8dd61cc2a2cc5a101ee07d2a2bc2bb0c1209123e2c3310f8a5156436871aa8a70e2c04781daa8a34cdc140544f846a512ca26c7210579512e11a834aa8930f548a35447899a14aa971d2e306cd51162d2853d0b89510e376870aa88311dc25e543f80e2009aa1ec68924011d962e78764a87721c4a1cc80b0b5d50de376916b221950d606c82c0a85b1604901542b86821a02a0cc077246d48069008732a8171ffc24951578de20c4c8ab53ff87ae451a876c3f921d94fde1f98731231207ca9fac809096d4fce2cf93dd88ee4f3a359c6b30dc94f5e3478732a4af495c25b53d390f221a49015177a2ee2e529e8cc470d1e308a9e7c733101212f29e4c0b9273f195424152e9a5d2103a9a6c5810d8a1c6a92bc8090e69466e3769172a2ef1a3c5a7516b8e1645863a8887a8fb31f6443f51578fae1cd28a3c3f5082544e63788730a25b167c886c3ed0dda1cc285cc5a5217143b60849278a1b30e2c20a50b98a6a1712828c10905dd0976315825c8f731ee4406501d8ea221b27f8c66517553ebe050813e9033206443f4f6f8fb221c2785c4830ae91f3615d82910ced1df630286e10ecb177433b423f809608fa3a2c603048114163bc878a88f717ec9e144338c060e8e020824286c30154092807e868706e49e0879700010a7e2ae84e723890a2e10e841b0eba1d6c92691b525224a3c99992c1088e0a7c14d836106b6061c1d1874908f61d120adc06f233505063118250819b4f0c09592ac817f455c236843327923dbc05f805300ae016402d905121da451c318940a817f4fdc9e48f6f27e645847f8843322ee1d6c8da80bf25be033205fcff1086642e405f80cda1da01c49cb40bfa2c2185c8bb875b2522111c05f91b506864b042cc8761107a1d7c3c9875d0eda106c7f880e908661a0c785821f2666062c0c3800905164434066847b0ec902fe85c8ff122c2185c8bb875b2522111c27f9051236a141487692df058e3ebc0f6806f0eba1db43be875f0f261d8441e8343017e44b488680cd028206840e59156828346d496f82c920a2185c948844709fe4ccc7f8806f225a496c80e83e9043e4b0420d80e91e160504004847b015a1f341b4831302b5) (ReplayFast.packedGroup 6 0xef41d9836105de0b1c22983ab058207ac0f380070f8200a404b86a10f32340402180411a9e54046a185f3061a4a3c92687bc8f331a84152830d0f7a21149268667045e1a46348804f0086343a348cd170082386a04bc5730ac2357c69582a5008612ac757848b181e025c51c400786c20b1c2298029000e540434885f5251e1e643df8847061a1a943508ef51abe1164a828eca908f0ef41d994fd05dd001e1de83b306c20bac177845307560b042b981e90ac207ac0f392550956001c3e0c11b0221001e02581eb03d249541638029000e1f0435081eb03d24954041875b0ebe4a443df830d054a353c2f98d5729fe11b46ac47c19abe3abc152848b181e08ec1328c6118da0dd4749400783d607a492a8005000e00043ae875f0eda1efc3e08d5f26963aba3e0c05b0d420c3415286499aa6115c6ab400780ae07ac0f4925503ce069c3e0819b0d42192469f8dd1054a122c00347c180b636e476581b927aa3a4a348c0292a02350c715812b0d420c343de87c1108a1d843338e1b009a367c8fb868d83d2079c0d381ab033637121b0c45307560ef416086912a020d8435088470d1a218c687812b12e225b470949718d22211c431868d1a1e04ac1d583bd0582114c1b086a1005225c491d4c598b2e0aba62bc12b005215cc2b485610ade020c02d8e1f08ba38824b8c6110c6e18ac70e8e2500b617aca01494ba6ae020a431c68d108e0eac1de82c108a61a441b086a12a0207ac0f3822f0f321efc62c886302323412431c68d0d22211c095950103d6079c08c83ab077a0b0409f8a008d1b211c1d583bd0582114c34883612a0215842b485730ade218c0148d431a0217d49478795236a252c3468d450d5f016440f468d8c921a846a185f500524a3c926883b0f2a0874008801307560ee4a7c8d590c5609b46a6868d1a9e10644b887470d5e179c2ff8d6106960c9c63349718c3611646a9468d9a9a350c10e801100260eac1dc804d0c0234f41a485e7064a1abc4b88c570d1a1d1aa7cc6130c81252e1d583bd058207ac0f395271811211e1d583bd0582114c34883612a02211c4a58d3b059e2ca24a5c1eb03ce5442423c5610ae6114c02184ab07560ef4160869106c21a84a8081eb03ce252c1178799108e1efc3338c592a2235f262cc2cf02420c324a5c04303d6079c70d848b18b2303c1678097021e35c21b0d5011c56357c014822f0f361d844a58043009a34ac6dc85730ad215842b781eb03ce53e41b095038232363aa7cc1b51c05252e6af85730ac212ac4488eae8d230eac1de82c10ae607a42b081eb24aa12ac3488eaf1242357a425c2a516611a462b0857303d607a492a84ab08a601041d583bd05821924350884b1296353c68085f30d22351412f86110c5653e46ac494b854a1a8460b484b8d42012c02081eb03d24954014884b054a248468b8da70256252c71e896d859a187402c830d0f3e09424a5c1eb03d2495413282691d063a9c0dc861310d64d5c8fb4921854a22462458b3090971a84324804103d607a492a8d4f1a0217cc3488d4504d2356430994f88d2307ac0f382cd0c3a016412887a310961a446ab81191a7612d422b8d5288a70eac1de82c103d20ecc0f584531122088411492552a1e548c013951512420a94a818d5f1a8a0bac35082cd1331248621183bd076635747818eab1d8e24841758e4b059a237a490c61b006a099c1348d271de204ac02d80830d464d5c958489188a60eac1de82c103d20ecc0f5950d2a3622441758223004e540446d4891aa0207a40f581e712da54a44908f031c4e0b3416780331c96362c111810f004e046c448894b1de124864b681eb03ce04640f481eb2a4a088c0138421124154a64b681eb03ce357ca93c2cf023234eaa80d5272a023572a8dd50d08a60eac1de82c10ae607a41d9856103d612ac210802704460baca8b952512da549ca8d8d5caa4f0a841528e26aa4b549416782cb1c9954962b985690ac215bc6b982cd1b1d545e0f581e70231543622983ab077a0b042b981e9076615840f581e71cde352473a8e152a2e0a9c2558421004e088c1758e3712da0b5c08c8d7688a70eac1de82c10ae607a42b081eb03ce54347378d492a4638541539517095610840138223123e38dc4a48453045e398c3ca862300ca46d412882c7023225ec07b8d76aa2f385415381e903d6545c2458e5f0842009c111846708ca09f44a455239a9239bc2b981e90ac207ac1109255004e12ac72f951f891623d2a8dcd451a76350c16582a312d9543e0f481eb2a355436a87950d03d207aca8a82a3054a350c1108027054a108c6a981eb03d20a8c6a192551a9e3514a8f952180ca188ca898d0100625472a8fc5df0bb20ef41d9928aaa3b07ac0f38119240a0b1c08d93d8aa37090c11085d1004d54561d583bd05825452a8cc3e50805545e0f481eb12ee25e4013492183ce25f44bc892101ee35f42458d3aaa2b07a40f588d911b6009aa89c13b2409543e0f481eb1aba543c01382211c4e0a841d583bd05822362229c45508a609f2a87c3ab077a0b04a868e4b1aba1a0c0f581e70842108c7558ec7006a188c032950f1c4e0a842fd928f2a261e52a87ce4b08463b1c032862308423aac01a85d103d6079c12182472a1e3bc413a8d270256020c3ad9513a36a4cc4997c251265e362aa87ce4b0846)))) (q (q (ReplayFast.packedGroup 6 0x18b491f48459a0200dc00283bd03d20eac0f592550576343c9b58d2b107f1934303849f0cf51fae00284730f8318bc91f47719aca38bc9ce936b00b2015478a8e531092364a3b7c76f0c6218b4729476f9e2a18d4726476ba58e094237dc05b088d17a62f4923f1e1d17a630285e91e2a4d6c79245e98c0a1ac49918f191cae13ae32692b288bb1084211847288a707a42b0856f02de4e0c0b6443188ae399a064c5d50cf502060f481e70a32067201bce6708de031c735845d08d203240148e671a9200146898431010200dc2298e5a8103020404144698bde17c472f804f1c29114e3ae924d243600a42348e7b08a613ac72f85e90096368c54f8e770d620cfc37245e9805238540289429046113ae014804f009a38546d1823106420cac37d8e7688a7493490d802909b24dbc72f804f1c2a114c11844698eba486c01486ff1cee39fc23484d909d24dbc72f44698e420ef41d593210d0208f415d40378eba493490d8029006e397c2f7936f09b211a43818e7a88d31c1473b93231cfd00de027804d1c2a00dc6d1443183d2079c02d80571cc6372c28c81a48193117401480110026399c0638d49000a0ef41d581eb03ce17a430386090c0a397c15d8e7708d2344c028843109b248cc9b787f10ec60204041805900ae0322218cd131c2a13ac218879b04624f8419094271cb510c63b087ef0862020c02d84571cc510c62188b1089d7344c70a81e7050609f40e794ab02e2372c19082310f361d848fb81af1bd911a673b8e151cbe0eac2b083b90ade00fc6d184fb06a2137c1958b5a88bb399c0f481eb09d6009c2e881eb03d2399c27580270846398c0638e6b08c6397c2378d1300b617bc6a4803508ba13649b787f10ec607ac0f3916701061f046bb445d9cce031c735800508c6397c0f581e909d6009c22e8d4908d239dc2118e631cce11bc689805b006a07a46f6812901061d7490d8a9f0e0a368c95c8e5a89d7031c110822308de09f446a44698dbe1c8473f445d83d207ac2f18fe888a713ac2748da3065639da228c32b11c108be0f481eb268103266e594ab1c6d031e2368e66800b001c0028e5f08c6399a002c0071a9239bc22985f30916031c1538e150082344c01492930fd61fc43b78763045e0014040c1291bd900160408005019108be0258da30082344c0da8dec818f15842b984290956001c6a48e6f09160eac1de82c11661001e22983ab077a0b040038d5d045e3aac2288d270082540423480c708b905561928c0a818f3b1c0208e270bf6087401f8db7083200a4055812100be280406380950ed61dc453a80090f3605541194469800e114422d8d2688bb544c6c54451800e114c1178eab1aba00a409584511de2117423487bd9d8e192622b8edc88d307ac0f3805b0c2e020c3b081192a3a20f4725936305ce3c0a22ec00708a608bc2b08573095601f476e94111e19114675584511c4e180c234875b236a117422c8ec70c92392c348c269279919260f581e70c4621549974469825611a222ecedd00b611747634451825611ec3cd876108a23bc4234c4592a123b1a228c47b0f361d84095916701064dac6c580591e06545c1738e4a845f08bc6ae436180ae06ac03f422f8086349c095804f1c4e00a4117875d249a503c77884691db908be041805b1dba1144763400788a60eac1de82c10ae6158400383610c92010c25589210d2211c422d8ea71d3e17d4117464988a6001c1b085730ac21ef4214848b095619223dec6911a2e17d4232844f1a46346c117c6a50c2e4ed41174649800e0eac1de82c110960d8668080cb88de355a003c0cb0c92032c003845306c234ec01481250f7a35642368d568f33016c0f581e702320b9c41f8d4486c353f402d80292a2e0b1c1738d451a82188c12895210f4e353c3b0804d00fe06d469e40cb800e114c01483ab077a0b0409580cb06c2016c3cc87bd1b0e545c1738e47107f188ca8e47bd80b61a942f5861728051e6609582a5005202ac3de87991d4e013c71293b3045d1e6609587988f7b1a942f58617107e459a1b0c02906c204ac1528ec30d4a21143d087bd061a0b1ca8b8d8126224e5471f48458bd615cc0f485690ac215bc0f5921b249a08bc70f92551d3e1dde245929286c30a942b9856103d6079c227845709561ddc422811905ce224475383611c7921161528d7d1b0e122c3528c768eef04ac3cc8ea286c3016430c951c8197032c2fa93c30f361d840038453005207ac0f38459019a459c02d80591b02211471f40cb82560a94229802907560ef4160857303d215842b781eb01960d843bb92550096180c11d82730956211c598848b1d0638f46d381b900b201fc3ad91b501123adc35886e508da13d2423c5610ae612ac1d5872b1662122c7418eb31b4e0ca4633865f18d11dde0148e1300b204ac42384651c3617cc94992ab01050d8609582a5000e0eac1de82c114421ddc1d585610e56306460b865f0986303a065c00708a60eac1de82c106c2032ca0e862504be0b1c1b7812b054a0eac1dc8c570ebe1ddc3df834b06120dfc60540cb800e09a4065884983d6079c422c2e70231032e09582a508a600a46b880ab108a1d743b680cb108f122c2328e1a908b0154014808286c30d84134826d1c310d86003862527d60d823ccc48b24450d862368e20812f21243f79292800f) (ReplayFast.packedGroup 6 0xef42b483b30ac215bc0f581e705d6540a244c0590a46207a221d421103d0c3e187844309121dc251bc13f14451dc622b8ed8861f110c24480371ab21dc41de83b31d8628dc16382ef1dea3b0c30d8d2300b604ac0158dfb254a481426280830ebe1efc343830e946f110c24487711dea00dc6ac81eb03ce248408c8d868913211401b8c0b09120ef43b883b305de07ac0f483ab146e0aec92a8ea30ae615a42b0856f1fd2184431586292a4a3c9478c8e7f1846307c875c6871b1d3fa601b8c0b077a1dc41d982ef1e32097ca928b129e4b35147268e3f124235ca78cc771181600dc24483bd07660bbc0f581e9075628dc15d8221046e09a40139525027e2252787c2eb2a2d3a8e01580311a9d302e1d583bd146e0aec00285fd0ee207ac1de83b303ce046434882ea946f1dc44228a37181536461d583b3081d28de01b83bd0766130c72982ef09123a8c51aca351b2228dc17c8a5a9b230bd417e8a3e946b28d46c88a4a9d4700dc24483bd07660bbc1d58a032a4a18ac12f826d081d38ce91886789c331024a3a88249817001423288450bfa1dc401b83bd03d20ecc2b0856f03d619ec2ef85e10baa009c7198c0b08da191c279826d04e60bac02895170912549470c8385071605c270cd517006e2d3c09f8a351b230c0c5214c0b800a38cc0f581e90bfa19ec2ef85e1004e00a423288450ee200dc1de83b318161a4402582eb08da1164a8b84891e4a1d743ad921b2522364470c8ea29b233b3c78793491b21386654f8dae9817001471981eb03d217f433d85df0bc2009c0148465108a00dc2368e21181611b422c8e191e4a1d7492693e11d6611ec6b04e3383d607a400285fd0cf6177c2f08027005219f423288450ee200dc1de83b303ce1c8423684591e32545c17586911c660442741cd431c563874095861b254938ce08d8f251d0638ca792c08300b63afa741cd690eba493423d8eba9c3335347438e831c32016c2fd80cc9e3304fc2368569000a19f439085610b8a131a73fc0552845394e2619204908b11b468f47718ee22112717c02f0056350a422c005088600dc6ac8d23005604ac691923f0c2218bc31890eb1c8e020c3ad951d108931de02594ec908b46d442a8d868ee3498c002476d84d2191a30ac75d00fd110e01b81e903d6110c3b892550c2a00ac095876d108a31dc30b805b254a020c3ae875b0ebe1d8490d92910f7e20f437d8db71c5e395c09f8e529caf4d8c9a48d7c9ca73abc2f79293090a505478c4e2f8b32077c0f581e701d2481408c82c71c5e131418786a31d5e17bc9b79293090f132c2439430861f079c1878b0d041e2e9a717ce0326c637c2422c76d088600dc3b88615005607ac0f492550442108c013804b08ae36bc4228db69c5b046409f4db79dc24d8c7514d9f80aa115c6c24c77825600ac0f581e924aa079c7658e9f26c620f43b091f701061fae0d38057033637523b6c7710eda110c01b8615025600ac00287eb08ae48fc30886311c7e0164a8e80831b021d6c8da885a8fd71dc40f581e924aa18ec3f547999d46115c74f476d888600dc3b88615025600ac0f581e924aa185c02d80830eb64a4437d84ff0eda3a8c0f481e70fe63adc38188371d064aec6e8476d888600dc3b88615025600ac30b92a500b6020c3ad92910df616643ae876d2436001432686830c1217bc9b792930afe132c24284870cf60a649e381df285d18560f581e924aa00dc00286591aae353c01886151abe115c63b87991aa6185c02d8c6da5461bea30ac037000a1a8c63b86148f3300c422b8c770f32354a3b8c0370886001432c83bd07560aec6cf86a30ee2355c6a18d5f005e115c6a9861700b631dc041875b25221bec3cc894b907e353a3ccc05b0c2e077c95280830b321d743cc921b1a7612bca004771806e367c35183ab077a0aec2218005005604ac4a58c6d0c2e016c9ce80831c4238ac719875d0eb6486c94886fb09fe118c70d85ef26de136499087f31c5a1bfc3b8494b929600da6cfc0370886367c015812b1b6e31b44a5c457129638826dbc61700b6212c0418e210ec220f495884631c35367e01b8d5708ae25c463bc11b240a1222636c5730ad215842b78e1f273a4dac02c80551d9638fc9cb8d8098af3a7c4258e1a92974e749b5805900aa3b8472188491b0918564a5842303d207ac110860924aa009c6a78029009634f430a94fb06c2069c0408d3e8c2b1d743b0921b107a2a7c9b192b11ac2357c30a86190c9a35946a286b12565252e0f481eb1aa625c430b805b24aa353c018894b2561302e097812b1a8125c66a18d531097016ca044845907a1d848fb81b51bed1226092812b1a75110e22184571a3d110e69b8037108a345c4258d2b1a361a8c22180371a0224846828d1f03be079c25884ad240a170c68684c3171612245868ba7041216bc54488250a7e15143e98ba309962e72221c0371096346c4228d17088634aa431c0650fd1110e30981e903ce4d8c41c92912582110c031886292db1a8c62349218156048407dc4b501f5224631886929097001469b88451a2e347c68080370c9a07ac0f384571a36185c4238d331096248408c8d0500be2242490c89100ca017c68882e71a0922460f481e7106e111c431cd0b09fe0692425c0350bde1fd490d924d2526503c37f84851a1e34bc3049358908f)) (q (ReplayFast.packedGroup 6 0x372c0558749030a03e2421c5f10c2e00140ef939d1a764d044a5483f9d86398c92a882d1c390c2601b830900fa09f412c809900a638bc42d80830eb64a4441f88431d06212c778939d0d46357a421d301000920fe01b807d04fa096403a809900a638bc00280830eb64a443ae924d003239ac7128d591b0e376c23d80cd124220dc75385f91dea3bf4186c8431df10c2604c885b1c5e20fc77885730ad201f495b803700a615842b780830eb64a446088a3706123a0c70f4309813200dc0298e2f01061d749268ef106121a2c17c882d1de90c2695b803700a602640f3830d273a0a841848d869d0735c49a48e2a982338bc6088c1f1d060a8417c830c9de3398c6bb8e6b1cea184c518c4b5254920fe71792b7006e014c04c80050c9a20fc5188e6b1cbe020c2f7875d24364a4c34b84850b96021a518c07d013228dc95b809900fa04fc51082f914613b7630e881f04a20b5c6bb485b876600dc03983bd00f20ba403b805301320014737844f10b639d471b8d7727b6352242dc85b1b1a361c6b993691af9216e6ae875b0ec246d441e8ec710b64f9477a4ec79c8e39349b18e3c9abb00048b38d5c9d5748a438e4e6f8c9a394e31786969c9718c491f4e279e4a38da6ffc739098219da411c0471045377e1de83b326e6517c91e4d019a02047c6864d8b84122e4a6aecd41035e34fa699c123025234ea693c1c10151213e32480989047182415c8242901f23bc107890c8f7b079c469820b11dd192625392d486a704dc01b4157801600f401b40c1a5b227aa003c3ab0ac219f433d86050e4d00161a9932f1d56001471385fb0076087420c81df0c923b1c02d800702361ef43ae875b24364934948936f252615fc76e846d1de2185c95284471a2208c42cc847709961b2c3e993f1101e030427181570e911ef6003811b0c923b1c02d932f1d560014713803b0105001e3248ec700b64cbc75580051c4e00ec0f38edd000e021404187bd104637fa3dec5c31e19001e0028e271dba4cbc75585fb00760eac2b0875d243649349b792930462136424283210d963c1c26386810b864872002c0070016011c0024007800e3bc42368edc800f001c1a9cd2708de3b72003c7bd00b6185c9978eab006217bc0ef8d5d017a0d4c08e9167254a1d743ad8761096612bc25a921b236a4a4441e8f0326de4a4c37d86410afe13fc26587d3109e34cc72586a9000e01d46ef87f3106e02fa699c8550d510d4e05e932f00b6185c75580310832077c6c58d330236020c95280371cde1d743ad876100de01c48da9291107a377c72586fb26c60d4c2818599030e50ca699c05b265e3aac0188e530eb634cc0414e5380b6079c8da9205022a01c416382511c95357602d932f1d5600c40f581e71aba4d2c6c5813901be394c24280712526045472587e725730b1c95c534ba65e3aac0ef9341024a39ba9a0c05b0062020c952875d0eb612cc257921b25224fc437d532f88c63b7295cd1b504a146463109190a4c3012425092d49bef0ef41d581eb01be038c02382bc9a6704a46ff4d1383d207ac1118079004d34462fd803b1a174ab49474c8b8b4607ca4b8d501054e3852422c5eb0c811efe8c784028f5f23ac45b821512111e8e3d787de88a702644ff430f8b4651b48c4927c861b25c46ac4309975a03dc60840cb908a032a117c2cd269e207a065c037019634140388d111a260264680822f059a34ac1638d2300de342c03983bd07560c241608d27054a1a9459d43099a36193442086970c5a34ca117cd0500e234446898d2300e6346c311806f00a609443d391b50ff220e41868281045e041c18484471a3e13fc2318d1726c61fcc69543099a16344468d85690ade34cc299850706ca322a117cd05061a01c4688805300e6346c31182510f461efc1178d270f424934a078d0f0c1201bc685800b06120a641238389067a342468681a913d50c2668280711a22014c0398d1b0c4609443d187bf00de079c1848d0d140208d44fe836f040e083c4f58a13140a4984503831328c62842186cb13020e27fa117c2a50d4a0c32065c037019601d468580e90132079c09f93ab1a19032e0748d13077a0ecc68882e90596026409f8a028133026401b80cb1a9204a408f8d1300ce35da065c12f025a049c68080671a75026601b8ded1a8204840958d6f00ce343201bc3ab0766079c01b830f0132029c99780cb04e208ba065d32f061e0264053803707560ecc0f380cb045f103c96c8d4102424ae2065d32f061e11bc04c80a703ce032c96c8df681970c3c002809904d64cbc04f822f014e11c401b83bd0766079c2298e5309820ba497093010195114e00283ab07660c3c2338099230615bc2b0846f014e027c22984f5077a0aec997822f08e200dc0f3867d29664b8491f80caa65f0c3c04c80a5013e07a40f5932f110e009a997c30f0132029444452a3807617ec951847aa573544c6b740cb9bf635046f3936b1c05026646a830f006e4cbc02093410196350c096809913fd032e1d583bd061e4cbc02082bb006e4ae40655341861e11bc6fb532f83d207ac46b8026a577177c2e884c30cf54ae61508b10a547484494952558ae615a42b0856f1aa60a8470f52319bd20b3470152239c260b2c6b84f0f877a0ecc7874fe989f63c6626f89009cff0e2413c4c0b9a6e1c8469745238ae6) (q (ReplayFast.packedGroup 6 0x11a20cec047008a012400580bd0ae615a42b0856f053203540ce921b249a20b470f8e1b045e04bc6f3419d8a0607a40f3875d0fea020c0428125025e069c6f98617088e13fc902819d1ad606ac6b6450383d6079c02d805900aa38fc6c082e7021d11a60238045009202f40f380e3023611a43ae80830002016c02b81a726263752234c005249a11a46d38e1b0be208c433d832b0c0a3aca234d21b000a08bc6d58a9f1d9e181433d422f83be016c30b8083254a1d6c94880fb907e111a003c00503d6398c02d80fb045e020c3ae921b249a140c25380e5009201142348e5f1b464dbc54f84d91cee4c840034503800a0a6415c882d1c2908be0f585e881f7016c00281eb023603ec014803101be12a472f40fb82360014324811b0c2e02f40ef8049008e11a472f8e1501f6038c14c882d0f2a1e6c94887ef2582111c94984770b32500207dc4a70009000e00480050006046c07d8e631cea016c32480290c2e02f400281df0092011c72f8e15094e038c14c882d0f2a1e6c94887ef045d03ee08d80050ae615a42b0856f024a03ec2818d8f0c92148e00592048a07185c00286a30a06129c96a80e30052012402382991c3617c4a8345038c2e016c05e81df00624d8c41d883924364a44117d2c1088e12c4256940081f7001476584a70c9249840718029008e3a7c14c8e1d26c6493c4164003801207a40f3822f0446140c00180fb1d96184c351852326c620f43b080830002014c3f54523800a07a40f58e9f08420124013852300a6501a07dc0bd000a077c0f5805b0c2e4a94041875d0eb61d8490d924d252220f422380fb108e20fc7578843095220b4425c29901c920fe2cc85ef107e4a4a423c599017a077c02480471d5e38ac2f793e3107f11dc9f840fb800a1a8c25a9363109603ec024804718ad03ee25381eb107e04e406f4003844600140f481eb0052000c018802f10861a8c29180fb107e01c4013842118ae061e15c81868a4715cc2b485610ade07ac70f85231d3d210e0f58eaf0a4638aa41fc1eb1afa148c6b84503845e002400281eb0a063bc42f4c0290bd1140e038844382724812117c009077a0ecc175844300b208bc7318e7510ca140c6bb45e9806200bc72f8e150a4712a415c80e48a07079c09c8114845f110c02c8009017a077c1178503001600a402380831c560b442914503845e016405e800503be07ac253864901ca04e415c8d8d1c5600bc1688082845f016400281eb0d46207c11787a705321d840418029030d110e004800503d638dc71f8e4d0d46212c709821d8572011c0c3c4a701c9002601b809900a6002403885e9030e38dc6a2802b01061d8441e8ec708c6390a0c3c037001201c42f4885b088601bc02980990c32061c751802b005a35246a98d3f043a357c69e8863255e17b46a692cb1ac1061e30c803700a60264041875b0ec246d441e92df030e0b3473192a50d16399c23192b11cbd061e01b80530c320264041875b236a094c948875d00de03a40ef8ecb1bc23b8420d92a5088e1664281818708c650cc7574443806e014c04c8e6b1ab2391c77a802b088517a600480050c9a00dc037807110b6014c04c85e9107e354c71f8dd50056020c3ad91b525be4c6416394991da520fe04c803700a6216c004807100de001432685e9107e211c10e483f8c2e03a40158083254a1d743ad91b5252220fc6e38a5325bd20fe30b84470b32106c002864d0d06077c41b8503107e4b7c99982c7030e5264774943308c63ada41fc683000a1dbc91f45e99d8635647238ddb0056188c42080831dfa1d6c95c9498843b34fc6a288411ac9002642d80091d8636047318d53000a459c3ad91b5262238fc7258d531b023b2c8b38761107a4d8c74f84631d7d0026004885b006e014c04c821d0c2e20fc03a88430056020c952875d0eb61d8490d9291107a24846bb8d850bd236342318e568bd301d46b686830bd1248601b8075000a12d42f48e4b1bc117a630b8053088e13fc1248005106e1dbc2f48921247e3b82490c2490ede0014231923f1d5d17a6124876f000a1824005801b077215bc2f7929326de121426c85e912420994122833f12961af42758f1492971fcc6ef45e98ede001438285e8924348fc74948438c2e077c69d8d5d0eba1d6c90d92912582111c25784b31aae118c75194011a9d20fe41f8ea30056118c6ab483f87660ef4174807d006e01ec30b8053013200142b985690ac215bc0f380830eb646d4948844709fe20fc6bb8d73103e363c0cf884326da364a421c0830eb646d40448d85039635ea41fc617006e014c04c80830eb64a4422384ff236a0ecc1de82e900fa01ec00281e7269220fc73a8e370c9a52640cf8e7b0112399c0e58e5a907f4c4434c8f248ee717bc949421d806e014c04c8e6b1ab2361c01580830eb646d410e8ddb00ea391c184c62310a908767358d871ab200dc42d807d02f201ec4908ef50c62061691f80048013216c01b805301320ef41d981e7256e38bc041875d0eb64934948883f08360c2416382e905de01d412a80091cd638946ac8d871bb6087406682a101561d242e38bad030a111a004c41b013200dc0298e2f01061d6c3b99291256e185c22388431ae2350c6e280ab01f206140c589550011210e04c803700a6020c3ad92910c2e111c20d87730eba08744218d771a92) (ReplayFast.packedGroup 6 0xd4a040c08102ae001404680c68103055c0028081018f031c01b408182ae032c00285690ade01b403580930122019c034852b01020ecc1de82e903ce288c4f68a19145a05fc6e58dc7059635b20c2c5fb030908be3de8888843b036433b41df82fa3702065c45708de032a0cec0650339061601d821c81f7019443240cb88da000c68d8d230c2e000c06580bd000a077c0f58463094e345c0c281391a0a017c11780e505320ae4687803b010e1e543cd92910fde03ec960422f8006032c2f78005094e00a4022804701aa3424687867d18162a7c195874e830b0014253864901c600a40228047053234246878087275a1e6c26f87ef1a5e181469b87210309061e3118065236a1daa0c2c03b0bf64f8c9b7848509b214c2063c13d0c91021e01d85fb251d020608d884e80a70b3446e40038006116400280030102061c2328185018e3a7c04380370132014c041875b236a08bc0388e3f103e498c765422f8ad206142b085730ade0014001808108ca3a7c0438d53018e061c04c803700a6020c3ae924d08f6387c3ad91b50bfa0b447658edd0d2238fa043c00503d6129c324813901ca046c6c082b900aa387401780830eba486c0f58d11010e4f8a0c2c005000602040c28187805e00c40f584651d46061c70d418580b60204001800503d608bc0c28465094e192409c80e502360a6415c80830eb64a447418d111afa4d247574185800618940c2434380364b12117c0050006498c11742d18c4a19341de83b325164e1c312864d251200da117c05b0132020c3ad9291236a031c00280030bfa0d0c117862b05a2171c30d8d5f019a1db474142d1a54a0b4425a846d1b090d0e02d809901061d6c8da803700e20b4440f846d1c850b462368ee0845f11047139525028108769499211251d031e0638002810f12144254081810e08740408e62843b002c01b8045010e368c0238e150092397c01480050006016c2148e5b043a498c71b8e751e1e21946bb421d8c5609b49c24087801600dc0238045009200a400183bd0766020410e862b05a20d84177825f04da0d0c02d822f010e06e4218808508521d6c9488e8288633abc6be81252795021e0058037008a00a46dc80871ad6186c518422f9d2635ec30d822e885301e40dc93150f350d0e74f8dab1c3a360474385fb024a0d0a1b0c00b088600da186c20f14e10b46001821d0c56061210ec21d010200140019263001638fc0148e4d1e1e186c6b9822f824a28c210ec0810016000c002824900b208749318f0f2a4a08bc3ad91b5103e09443118eca845f00a404181251b0908762368002833b188c3d4408188b2000a03cc5fb27810026502815913d5001e1108047004d000e00180091cd61dc400281eb1d86001c10e8e24800f016c0038ea700f201146d98081025e37ea040c5fb00b600c400281e701060d0c3ae875b1d1a486c926929126de2a7c11884d91df23b6419086050dca1ac477e88371bb6072c9894079800e3a9c2fd8031000a07ac23480831a221d7414c921b27f20392003c00503d207ac21080490952039496a82990572046c712802f000e391c1118d13004e3b0c029807100ea020c6c38ddb0eba1d6c9269291251e4d2441b85f91dea3bf43b7830c800f00bc08d805901061d743ad924d236a4a3c2e388550272361a001c00900fa0014001842300f200a4018802f005a344c227800680f3000c0048005010201e40ce84310846110468980490f3106760048003010201e4211819d1a26012402280471cbe3abc351822f023604949028d7c833b0024001808100f2113c71e844300b2397c6be81250106397ca92836080f3001425380bd03be07ac005805300f201cc07292d50572046c2278e1b010638f41688d7c8103000c0048005077a0ecc0f5842901020674005805300e60ba42538e6f0c92039408d82990572020c6888e1524460d820cec08100060024002819d08630ef41d98e6f08860ba20cec0810bde10a400180090862110ca92819d00aa0d84281c12501050d863ad8761236a20f496f8ec6833b35cc1b080590fd102060018423001201e468980450102046c2818125033a48146b54503823601e49028d77024637b20cec5030236108c689804700f217bc09283610bd2184c351883b107a4c5c9268761033a02149028d9e8a0701e442484571b0a049473340879b4604946b540818012000c2118d13008e011431b85ef000a02040438da326c648fc6dc40878006108c6898009008a011c2f78081000a140c3ae921b249a129c54f868d000a115c7108ee5105a181414c80868d1b10c421484571b6d17a6221836126c635da281c4231a26011402385ef010201e4041800100aa06d46cf884906c24d8c6f643618ae615a42b0856f0886363a040c00b107620f490d924d0ec24dbc041800100ae069c0ce8d99010236ba0cec19d0d1908be0f38e1b1b4e17c475786130c8220f43b0800106c2069c9898dd0833b056411840079c36369c30488230572091c19e82808007002400280030c9a001c0ce8029006200bc00281eb094e039415c8502833b00140ce822f08d3046c324422f833a001423484a700b6020c3ae924d2436001405e81eb01ca0a6415c882d045e140e70d84631c4111a600281eb094e192409c80e51b020a6415c80551c3a020c3cb882c833b0014326819d094e))))) (q (q (q (ReplayFast.packedGroup 6 0x461c645835f01d21f4414282eea69746e41765341a65e01d4174435f87da168c416835f03e135963888d64a6631bb45b7532f85de0ba43188260a4a7162492953178016044a98ac6b123f21b7a982c4d50ae94bde1e48404a5eb166c37887bd0996060442852dfa59650941a452cb869218341a64d77850e35da38fc5830cbe1c7a035c27b050601ac91d4d4d87e63532962c03f02dd3fde7fb8bd09edf21fc3c6876c9cc7461c41647b19ede0d2a1aec3f10f620d7272dcb4d1cb6398a126c3e70809092e126824b29114afe037819aa57321e48b342d387d2461c3e382d30fa14ade315923aa55f019c054528b8b52080a944c3f101de5332938c3f105bb1a2416e526187ee466292ac6330de935de3458d76a49f1bbc265818b0a19492e1fb9180a48715b42af84f4a47f03bc098523d8dda0daa914c307080d488e3a088208ee316743b8455385fe0fc43448552a4231d0490e51f7a5ea002c96b51cd8b3e4f3a73dce7b1879396e72d8e5f9cbe2df28dfc3b7066e0af26abcd571879396e1ec8e5b16460e14207838507b20ebc1d8944f082946ae38783d91a7e0af42b0833f0e55459e1f491aaa27310fca068049057544962ec950aa03b0fdc2084ff7822e327a7b7c3af08213b2e3138ecb0de93c3637691349deb1bac54f4e5b9cb63bd41fb94bb070e0e147864f25a0e60d5c8494f158d0e42fa66cc6eb19b13a7e1f98e9e9e1f3fdc88d81251eed3c365dc8aa7061e30d277acef51cb7396c5be4f0783fe01bc8cc4f0390ce3bf68c387bc9df3419c7df82d720f93bd61ec8ef18e72104a774d2f703f53b9601e80a89dc301a40cd4edd8dda2a7a6cbc3b7057535a68c3872e9a6f365c69b811d1ad13b6631386f49da73b4c6464e138b3a0fcc3de818b1c253b4e66e8ea317c53b3e1f8945a9d97173c3234ec78d1e33da761c6ed21893a8e1f78ea29d7f01a40d04eb78f960daa74fc28d05d247ec07486831d3e322a759c06b04c13abe1fb91829d4f440c87f869f22013a8e34487551d3f46248d14e5b87fa396a188c31106a13a4e1fc91be9d1b05f41b44e878b4649f272dce5b1ba93a0e0c086f106d539ee5538377186939de1e5871a9ceb038c5c48b3901863e12735c6e91059399e1e48b389cc72ce46058b929cbf391c72dc307174d395e8f88b929c9b1a6483e4e4b8d121a6485f4e478e82420a169c2d30e5d390e2cf8c9e9c7f08d415f478b9a9a03b43c54e3d87b6513a71bd1c102ed38be3a090929c57046c2634e278db6350a712c55d0a5538862cf93d69c3f019c03781d49c3b072c0ff4e1b87ca3532699cd331101385690c852e9c2746240f84de18aba15ac2554ddf844e35ea6e8c3e71ba1376e8d192431915375639f90829ac31c4c14883c285b30d6c16c47558b4635821aec35d05b504ce3aa81329ba3219c43987a98f5234ca162c191058936666cc8ca68f1747343c542d387420b4c1b34dcb90d21c726e3c1e9063246fa6e2c53f03b5361e0868d869b731b1480e4d3da92a3dbc69e4db786f22dba6d9c6bf0e3536be8cc80af1ab936ae1c183791599369e1bc8c349a7b160c3328d3c9b4700840884d9f833207fa6ccc0eb1805364e23f8d5c9b1f0de45f140ff876e0ea41de80fe9b1b0edc1d4834a9b0f042c0134d85814e0a0a6c0c1ff2386068235ec31b0d7935f63308c749af70c640134d77a4f60fbca4d4d73860230523aac7550fc135c61758d6b05dd03fe8ec80ff078535b618883b706ce09241794d6b80e209826b2c31b0785358607581f29a7f0f6469f4d5f8f7e49f26aec1ff233201bc0894d59809210fa6abc2fb1841354e25384c69a9f01ac12d4d4d81da16840f94d45860e0c046404d43886e151427c4d3f857a0cce19983c29a7b030c2494d3b85224f7a699c7e3080534be3f184049a47062c2ce81f08d5b197c3568d1b8cbe52ba68bc28d0579344e1f894a8853f15ac14f4d1187da5172422c6191089343e2c994de865f0f341974d0987e251ca62bc59123250d4e10283529823016c9604c0b8b3e53825d6c21729e12a7e2d193f6946f00ac8fb4a3187b2512a516c05d266102b60f280ac905b168c41647bd87da1ef24aac03b27c505060328140929700e454f49218a36492a432c603283520de031883690b70fdc93c47e5a57e1bfc38191248a2f079c3f2436d8c120db219cc3390a2d137630584dc90ab013c9d1484f87ae52c2219c2750865212e027930490930fdca7148478af616d2421c5a70a86171241fc59528d120b61f987308fd70f6c0b486db06991ef62cd91388f2f166c1f386eb29961e5a3d4c5a3231a461c0f883590e611e662ca85b28f2f0e0c2034771a4e207c21aed1870e661cbc2aa835d0fa11dbe1d883a5057914160f9850502651db62ce817f03e11dae17e92948d23165c2da8445104a1a0c8c692ed01d207ca346c5b324d21cc2324c54d0a960f9c37588510e6117a61db83a7046a0af22e3c2eb05de02bca1f453187964d321cec675082d0db602382b9048d0dae1b6839d06d5145e0a386b489e3016496f44dd809a13c223dc03b0bf64dba234c069028a07040d0400783d207ac00344438a2e1bda218c6050a6110a639083618b861ce21a9c20914250b466998d41023a35ba065c4dd04a1020603781a48007032c00180811a3d055e0248472818f0e2c13c408d80ce) (ReplayFast.packedGroup 6 0x3c962c4843709553c3e30486769d87007c00c810e9ceb007400b81129cc70dcc1b44e438b9a1b82579c04502d92ba606d82ba93cb1aec26a831e84f709ec591431d87ba19d49fb91d084f74cc413d8e5b063a2d7a4e3d17928d90c7672d831d16160fcc5be83c71cc6100a18ec31d28be32ca18ec37f06ea333215ac3e723a909ee73a831d07ba390c1fc93311cb61cfc13d82b515d21cfc1fc828d138e48bc1748b6f04ae099c8fa86f50dda2bca4e3c2370ce61cfc1fc810b16de271c8fd912523ea27924e3cb6f0e7e0fe472d89c684f709ec73a8e4326620c741ee873f07f2396c574cae916dd2bce787911a84f739d47219331063a0f747618af3057e0fe479291fb24c609ea792ce5b1c8639d4998831d07ba3b0c5b7873f07f2271e17389c69e1f3ddc0958fb49d871cfc1fc828d1cb648bc17491f323ea2dbc37091ef1d8609ac7874ec39cb61bb489a90df22ea0de41938cb295e739d418e8e430ce64cc41ee873f07f2396c0858b6f15e647ec89291f515d251a44f24af3a662390c73a831d07ba1cfc5b783f91cb62bcc574cae907212bce72182e7266239d418e83dd0e7e2dbc1fc8e5b138f271c574cec329c61bda4f2d07321263c941aa90c5204e18b40cc86fc938f424c85f8ae90d0e2bca339c3f90bb61784349935a863b39d4721867323ae0c7433a8e2a863b39d4721828d0ce6475c1fc94731cea390c1468673057608dc110890d07f2079c6c3831d138e53c48fd49c78472088408d93df098d19ce73a867326621d041ce8e2a8ce74cc472183f91cea0a344f28d1728e6345c48681e707f21cf44e3828d1c562dbc33980db0cda361c18e93df0bce47ec3168ec293cb39d472193310e7a0fe414689e5245e0ba413391f523de2dbc787c6ed1e1d279673a82371c864cc408d873d03ce0fe44e3890d051a27946c391fb063a53c68f793310e7a3b0c5b754df860e45f2a39d22f05d2193412b869293cb043408583f903ce0a3411c823701be009c18e93de938f47644e389e5060e3a029efc28d04ae0b9c2f3866d27bd0c76388831d078551a611b803d04f151862ed85e10d25508600e800f01bd4f3e00e80dea663390c73a8e5b07ea4f3c5af8b0b07e63a7c5b7933104920c4c1ba92e31059376e8c691871bb54f3e73a83d51c860fd41468e5b29822d7c543838116de4cc41f6831328422ea45d394af174251845c48b930b3e20cc343847710f64f3c3e580e928e551862d483d503ce0fd4146870f0786474435a814b03fd50861c09420a8971ce4a245379878e52a27efc6991fbd4d5e2cd93569c87390c5a683f116161d543c6887f29bd390e9bc8e5b16fa390c6428cad05f651a2721d44b078e518464683710dda50243ed91871c86502aa30c3c705f610143ed918716de51841bf855505a70c4c169546986f251a2a76c2fb2105538629c84f6a9bf38845c954cd82b22e6aa12c3cf1a35330e110822304f52bce5798cc2a6f32c8c9bc8e5b16bd4de673a83d507ee4774a259425169a2a1c9988b6f06262e4c347859f0e6a21ec3e5836902f206049bc8ba09d8f3b1c65394b38d0e327a763c6891d8d52c601e80dea3bb0fdc8ee54af8302509aa55c3f707aa104a169c6ed05a552a61f3943ea9371f6ca44d18728b551d637694749ceb2ce473a8b7d0602396c5af83cd16fa0f9c20287db230e2e4c2cf9460a8d346cc65f542fa3ea0bcaa11c27b285e0a0256bc37f07022b5a579cceb06fa2bca73ad4231cb6046c5af8ba7060a51a473a547587da0dd418981e10b4620b454f94ad10f603a414287cb28e7519417454698b1a2dbc1f6837526622e9c1eb8b93106652348b586590d7e1caaa31c6290bcd5186998940aa8bf0de465652a7808a4a9ca0b545d8d62539c37a544f8cb2198c20b8b88a8970fc41f68c8ca8472ea4a118e5b16be2ce45be830106fe101c3ed87dd230e21a4901854b221a2dbaa1fc37f080550ce26884cf063d508ea118ba8a8630fa4344859b22ad508e39c9423082950be02094d6a853011497f542787da1bc497287bca84b0e041ba8acca847396c5af836f284538ce3028e32a8474cc45b7942197261b1c8b5912ca82b0aec3049414a83b0a348eb82bd008e506e3018244a82b010412254118bfe191c2eb86e0a8130f842014ddb87e6376a691c3eb1a45501e2e586e0a753052c18f404f809e4ea2a01c18b0b3a0da4a3081f0a80317fc37053f9801e005c05453f785820af49f8c04727794fae22d852a9cbf007c00880de9cb7397c72d838516454f961fc840e99b31bb466c53e38d0e167c37591870e594e5e666939719d5398e9988e630fb54f861f391f0a7b70f2415451b387c21bb42cf91b2a7af002c0b753d585de0bac03892d0a797008400980dca78f168c1f981f0a7874f3417553c187b61b6c9dac58b0e55322e1f98c8aa3db1bb48f653b3887a05ac9164ae999aa338c1bb8ae8a5974b2c0208348a75b17fc36f93ab8bae191a6d5cdab16f9396e72d93a387a64b229cec66519dd4e5e1f6948d19c54a2e074928a9a8b3514639830519d54e561f3859f080645e488653838d0603a4176536d8a6e4dae2669369886e48b287dc73f21f54d6e112822305d54b2e1a492cb04854d663048678a6af1bc439a53358e264cd29a7c4cd0a6e162421b84f286bf461c1af868323450d7e1f581e1231a)) (q (ReplayFast.packedGroup 6 0xafa3d8c3d30f6130663318c18ab3313cc2b185c49b3f0fdc6cf559782fa0fac3ab54f58e6e1c9a8cbc5850a6a465a9aed4f50cee1c4c9ae5595862652baac9c30325ed56461c394ba9cef0f2c3cc868d104e20c443487e31cee1c04201558f90be39daaa9c68708125536354885310551c1e3838a0907ce554caa6958f0cb219d450a8a01060620fc506558f8e0e28242bc8a0f2aa655342d693c1140a0f1c1bf8a0d142a28241f391f10e8222041ce87e3140256361818400a3c712542db4707a6ea285438391e514191c1e43e875310f61d442bc8a0f23c61334aa9954d142a15dc2a5854f141a1a1c25b84370a6e110427986bf0db62814383870b0c760e0423989ff014e27aa8f1ca150a9a152c2a78a110dd6283434391e310f621f443f92130ea6202c28684bd0b6e05e407481ef26aa27f2ac5c371080156262d68740ab0f49a42db558586fe53ea36bc66f0dae1caaa1fc3c7287d560e2d695818e820e72abfd4c113fd1f5e14387d71a1155f62c885b2aaf70fcc0fa450f8dd6143aabcc3f10d19493e2ce924e9c4f05a4713476d840e1db2a7ec3eb29f938861f88e209087161442153af877a000c32c83ab05810a2e032828a8d230fcc348539b8c324eba9adc06f2735171e9ad85c690eb166c43a515787da455aa56c3ed29593aae2be8eaaaaef10e49bd8026aaeb0fb4643557391a6082445c557195ee55be1048a72aadb0f4438d556b8afa2462a94d52911d5372e1e58dcaaad3005400580e4a773057c9dc556781620f0a407c80f11a555962bd8b1a9ef3240436289189e93182c21f4f2b81d654223b6c3e50ed9195e00a800b01b918de31b85e68c0f3d247958f3302563de2254c4a90c0d0a5e14b8656aac70f6c39555618b2a502aaafc3af074a0d2aaaec59507ce49d2aadc5b7092a101aaacc14902dd55261109548aaaf0f9c2225555816a0f0aaa9c57d142d55461db8d7086a716b41a9537b89a24deaaa7c4d1034955362bd8a0a8dab0c6c36a554b884e178c2ec86f50a5155061669540aa93089415e4c998af615e464c424d87960932aa3c6590005481e95892070ee54ee626a93b8aa8b551459782fb1651551618082f7168554cea9989feaa87084c53955418c3a1eeaa9fc3850e7954f6a06834aaa770fd491255398af615e45c24353a5c20d4c2d692e113f90d4e1a989eaaa6f1bb45b655358af22c7a8dfc3d9237d54ce1068af6aa6353a4503552f87b61b4c395468d8b2a1a3286fc38902d2437aa92c2212a49035e06b8026a6f70c649bd53b986324ee2969c57d0af62e3236ac6d525a554b658c821713fd54ae58c820f15ed54a610788ceaa4f15f42bc8b9eaa4b088c13c552396ea083c581430d861a548c580830d842a0c32a91c20914f9356685186172135181e3038d58aa4300fc1a84f2b824a0484795551d87920f2c59e47578b2e1d5c0f8433b81862c0a199c33b0665546e0ea833d03b5545e5508379154554562d68bad0e522822a89c51b03fd54460c9853f0a55543ea6e8a09041e27f26bdd1d91af60f0a837c2cf059641baa86c5d70b961b7a73fc2351cfd473e29883cb239d431e7cc82a7218d542e1f08366aa130fbc62c50e3a1c60d5481855058b2e0f941575503901616da099c133080d4e6600a9398a9ff005c0058174a9fb16740c581f4a9f70f9c8d7945aa9f33a34189939d0f911ece68491e71a351e1e34485a303c20c4c1f682f9273a0a1c43c87870f661cd40f8836505b553c68f3871c86631afc19854a786264e728d6c60d0dc13b0e1c2831e86873b0c1a185e6810346b40405473a35a4afa56bcc3518560dc461e4ac595ae2b146594f499f0a3d2408e8fbea89f00f496b5317801a4c5aa01c00d001604429efd3f91d7d4b9e02080a8a35b007400b810e86870d0c010810ea2630c7c1e150fb814e09e27b7c14b0d731ae418f4ec787d6500a639c59f01de3dba13dcc7304f60e74715427b84f62e9c18383e718e62ce47338b93291a47c4a27888107b61f8c5af840106e22dba13dcb7d28e609ea72bc1e1161509ee13d8c7307ae4b9a639cba918e60dbc5d394a707ce0f2c18384010fb6461c72b4c73975231cc5d393df1d8e529c87d8b229b4f22046d391aca1f70c1c87d8e2b16de0dc48e58b5e9d8f529c34c8ec71b6e44c2a53d3df16f94e5e5be820b161531ce9ef8ba7294e31ca6a2d1af0f7931ce6a28c730cc24e5aa53cb3929a22e4a9eec59f0d0e4f729efc41504f64f7ca3492e0a7bf52ac9ef5161a2c21c329efd3df28e71054a34c38b164550c61439430a7bf09ec9ef92e0a8bf062ca1353df96460fdc9ef8b5f070a529a9efc321174e2ea459c8661060a1b1c9ef4d9f8b52367aa17d42f063d4d5e1f693568a0b03ac282475587e21d52920d24128814f7e88c8e33221d49ae330926aa5370b5c8734ac587fa2b122aac3cb0e390b4e8c382d30aaa4432743c6332535364e2b28d928f133a1c3c493318f964cc29cec287079a1d9a998c6ed1d1949ae36387189d1b0c4c1b98e8c9edf1a3ca20433182a60cc2769c3f31ede516a6ccc6990c7135f64348d1a86473b4c6cc8edd18050aa63d6876706460aa2678d1f324d532066408cf11906198c67f4c819902197c6be4c81a73a32021cec3dd07392b1656b83831589475613282ba95d308dc57450df8a8a16e27bbc3dd0785) (q (ReplayFast.packedGroup 6 0x1c4475c91ef1d61397634c8f109c9f1b042e484790faa4ae2720c7110e1e366252dca5b1bfb1c3c73483611d01366619f91ac94b7016440f8f1b0c4236241398a5b0c5a118c7714a5b9e3636643178a5a9b333c6c2278638908b1a944224a5b9e3613c41638d988c4336241398e411b1209cc0318d251d5200c47278e491cda18843d387611bf9188602c87131cba3bfc310825104a60b1c34e862f1d8a296c3fd87631bf9397638891ee9c9f362413980631a4a392402c8e6d1dee207c3d387611c823aa40188dfc9c83118c76d4dfd90b204bc6fe4d899b12018c1404d898c8636226f5c6eb1e4d362611086031bc6368438987110bce36246f54e3b8b46527a6f5c46d1d8136266f58d891c7620dc72c4e3b86ae1bac71d4d89877e0ed473e8e55224a0bac6c48f169c774a0c3334deb8e221bd26f1c7130e22108ca314dd9828a07140d04dd7837250126e7c7130ae20f042b3855f1d723a842118e869b9b4d4c99c4dc98e0a3b9a521c1b91b6113a630787110e1e290a235c70f0dfe11ac74b84e92a19368641b8e9c9b2b1c3c1b0846a9b130b34ad98687133135d630c8059107220f48da92910ec24ccc22381812809351e3808efb1db6290e27486de909b1bac4d94837875a1e961da870f081e1cea37ec7111db1117e29586f684eb21343d2424faa1e4e5c50941c9861a2a1c585820716f903ee74e87031e4d0226adb8e8a80c709d4031808908b63b12044c06304ea03ec8da82711d1e099c7248e6d0392377494880650c4605049998667103e28b4163808909fe4c9477b41c98e2601849df8355103e184412792c71ded018e07d9291236a09c413387130392290c031861908be1bf46ec445f906e373c6a38de506ae4ccc22f8dd69a8f117c6eb80650282199c40f82c709fe4c946f148378c321c4c37ec061277e4c64128881f1d2a3a6c163949880c7099c1da8271148603ec0e49291077e1c442b38dc91a8e57047208063106e111c72a84ff0dfa18b417593491aea04ec0ff81149a8f099c22f8e449487099c521845b2b81290e133827101f607248da87111b12290c98882530112351c31985270df9351e94891b5103e094416386f70e2613fc2238dcc811303ec948827101123a6c22d8e8914b71bc4333408981f646d40448d9508b63b5405392910cce13fc052935a94873624133827101f60724948845b1c82111c27f8a5b1486368252dce3b077e0eb42b383b505d64d247278d750d46103c6f5813b07fe04546d78d47025a296a6d0c26704e256f26c4ce5d089a3974133827101f607243898da100ca47f46c482cd1b9b52647664d8980ca36241d683b5081e37341ff9343036e3b046d6851b08d147f61df8711076a0bac31686fd0a363b026d0c26704e2397407d81c900821c4c1df83b51b4247f41754da19c82017c6ba8d89075a159c1da840f1b9a0ffc6d080a7014a51cc4fa812d1b5e351a9a1c0a715653976133827108b6362472e95ba9b43069c0db8e451b4211a429b92809cbb01946ffc7031da937366fa80651bd5362674480651c751c5e35f86590e2d11ae3818e8a839346d471c8e5d268637343818e7d1cd2146c37b40fb84e209d438787e701f639b472e87051cf218343818e7d1cd211ac730921f0bde13649b784ed0072369207dc83904e2099c13a8dff1d1e392422d8ec500ca03ec420835701123b6c6ee87a703921fe433384ff08d236d474783ad076a103c6fe83ff036e2b1a07dc27504ce09c441c8dff1c92116c762862300ca3bfcadc82510f4e1fe433384ff01f6290e31695be81f739241df83b505d63bdc07d8d8900ce04ec08980af1ab63a3c1d683b5081e37f409683ff148556fe38886f2ab7309d477f82671c921c4c16382cd29323bda78dc7130e220884210860f0bcd37fe38985710782159c2af82211bfe108c728860f1d0e56e2728c7131ca23a149b192bd1d29394621187130ae21c441e085670abe08847288e870bce18bc78d92b18e063ae278dd3630e063c5a748cf0526c63ab2728c6090c1a3a4430c87051ca13a4643587051e1137fe3898f1b2b7e570434c82c71bfe3a448fe95ba9d231c144358e911d923b4476084291dad3a460a087a70ff2199c27f870510d61c0c3f980bf1dd63c9c2148f1c9bff5704389870f1d0a4ac435291f31d3a37fc74855c18c2e186472055bf8e261c4411084210c1e179c31695b8ab7b38ecaddc7031ca956e6adc846b1d1556e623595b78e063baa78dcf1b1d9a4d8c750846b1d813c6e30b95b71d2a21ac3828f051e223b8c2148f1aab6f185c35193630c8217ac23395b58bda3ab475284291d7956ce166819ca6934a448da93111c9e4d2472045ed8bde17b475a55b189825032a7ac3d729e956662c29598ab5f15d400a84829f2b0a8c7ca4a6f8cbe3aaa530d5af14de199453055af8cc6198453140cb8c32032a73bc3e70afa39daad6c5790f3156ae34484449aef03dc6bb55a987a2198475542af8b2e15f415755a781da5412ad2c3792811568e2d383f703fd568601885f326dd10d62fd8434a7e313640b8479f867e4fc2185c79f06154d860159360ab3f00bc041485980b2020a333c62310b1025e2458035012e199a119c03b046556762c484aaa7af165c2da926910594a5e2d29446886b4a5c21a4aa5802e4f5a546ca8d154a045c4f6559b81b2) (ReplayFast.packedGroup 6 0x4af4696444381f6110c68e4097812e03ec03e863b0cfe11ca04bc457006a1c4c95e8ee2806b00d404b84571cd1025e07d8e64806b018c01a869f012e486434183bf076a0bac9e84097806a17ac07d8ea1012e35549b1883b107a486c3b084e91a3a00c4ad087630ae2046c09c808300aa360a3b1c0630f3e3b444a58ec11b5a073c19e93f08ae3018c1d683b51d1237d420783ff025e28a2274c0fb088711bc760403581f600d4764870f0e8e130439c8ed683674aac42c403580c61c4c3888221084602b40d98ea91de6208c3048d5b09d2179c73680351c9218443178ef7059a0b2422d8d24859304ac02c93d883671c4c95e81b301f6088475686090592373a0d9c4230e2615c41e085670abe088422187631d224d8c30484e91d0e394478b8e4103651d8e21187130ae20f042b3855f044239c43048e871cfa1fe43d38e80888720ec90d85ef08ae116c76f86090e8e110c242803125251d1e389870f1e1d0db601a877681f703ec3a387fb06da1c14745436d8ff61d1c07d836d0ec51e0e25687d286db03ec1b64057907620e441e921b25221d8402b47638e0a3a723a3c7fb0e8e17bc2f595b480af185c018933900ae1bec60892930996166423b857f102d1d1e3a380fb00c61c4438787830c1a45bc2f686df09b23af474e8dbf00724dbc3f88763106e11bc69c483780b6375a3c1c5ed1e4103ee3c180fb106e17b479348918e2246e241bc7110dea1e0c2f686351cb21e0c72085ed106e1bdc27f86670fea486c448483780c60cf40e783928f0703ec03187111d4a3bac7208ee70f0636c48fc886a8f071c448dc8e4512961f9c948866709fe1bda3a3cee70c1a1d1a07dc7fb01f61e0c3d3c6ff0bda20da3c1c7f90ff503ee3c18f010dd21e9c72080fa91233c8475e894b1b7d21ae02593e6906f390477347fb8f063b6c2f68f008ff31ba46ca80fa8f4f3c0437f8f208f0711b43c186030f4e1d1c7528ee70ff236c49f487011d151fe630f805b12961f9c94886eb088d1e9e3018063268a11b4775474780c61c44387916f0e8d1e76459865f11451e0e238846d1a411d1e92186de8cff3b5c2f6c5c309db1c3c39c446ba5c20d4c50943618e52545450942c98e061bfc7428e411d6906ce37f8f10815b08843018de280c706cc23580ad04d20b2433f8ec51cca0994744806306c23b342769362836719fc1648e650bda018a02bc0570366501233fc221015a13a430682650cfe02b413486c188ae3b6a33fc67f08ae3a2a33fc70508ae3b9a31bcedb0c433724745446b8c420b24056826504d208847508e851d5213a4306846a8c430b24056826504d208843078f1b09d218d47448dff1d8917b60978df489db20f43b08001037637d2274c7130e22108c31b446b8e0a3ad2221c7130e1e4d6433b82b9090a340c01a877285930b24031c063015a099441b8d3886db0eb41da85c3081e4bca1b0c71311210b26056826905921c441b086110c3e1bd477f4361815a09a413282c91d1e016c1b6860d0c1e3bec754870100623bfc76d836109fe146c37d932b1bb90db6056826904ca0b24747805b0e220db475484431df61c048dc8efe888700c4056826904ca3a3c38987110e1e46b436f8235068e13646da81b9010a1d7490d95a1085e3bcc242867e86db02b413482651d1e1c443878f1b0c6a351c77f42c9815a0b2478d863506da1c143818eeb09d23c721b6c0ad05923c6c31a826508d63a6a164c0ad04ca368416480ad04ca0db422188371e41110e02d80ad0e221c3c3068443068e13b4a02875d24361b7c26c847889db06e40d98db11b3624843818dba88871c4438791ac86db0b2475a836d034e06e40d98ea51b52374c276879c86db0b2475a8e610c2e016c1b684430df50db63fd87f90ec620f40428a3710d600b46a88ead1b520d1c1b6444389fe02b41b092b0859302b413282c886c31c449af42c98e0a3682056c0ad1c8a1c3c1b08e5882f71c4492a40ad82f620e48da80631b1202b468a86211c8234c437f8d351a421c4422191ef1a3a4ec4696417b80c602b40bd8d1908c634820bdc063015a3454310817b1a621bfc69a871126c647bc696417b9c823622056cd891c82188405691b5107237f442287a70ec201649b087130e1e05ec37f8d6305923c220bdc621015a46d441c817b00b237f442287a70ec24d843fc866709fe1bdc389870f017e359c164c2b926b105ee05691b5107218840bd82c91cd23a949b188451dc63b043e08ede88f317bc99c42c9889e3b020bdc463015a46d441c87a70ec21e8490d80590c421c4c38784571cca3a849b0884500621dcc6aa8ec9090a182415c867e815b3624388870f1b32188452d8dfd1c9e20f43b0817b006202b442c812f1c1105ee02c8d890c42296c6fe883d0ec24d8441c9291103e4c4427882c71d6235fc6a880af02f64c646e9806f05923a84333933f09fe046c92d8083005a36a2164c7131ca505ee758871329323ae2056cd890c42296c6fe80591c9e20f43b093611076486c41c85ed09e20b2440f93110c32094c1f4821f06de1bfc74a841900621dcc99c894b280a2164360812f0e8e11e4056887f0e5d02b63c180ad037a05ec3a44e4f8bda016440f861909e20b1c42286411cba1bfc74a8031083213c417f82c900b2207c30c8253043e21643ae876124361dcc72793389d2b)))) (q (q (ReplayFast.packedGroup 6 0x22be48e88ae928f0f2c68d46e78afa0f2c37349018af2240249dc8011055125624a84029263085445c492d8b26165c49b49298af623d2282c3ef0a09248637680be91c7479c8d148c787ee3bc245dd1bb2a3122ce1c28414914f0f9c45348a98d8a1dea453c3c7293652a2451c74104f522861d7860e91331094210867501b2483a438c3af081d1dee1e5877a901f141c82345f78b525442213d50310e105ce1f8844481f703ec8e08eed02e6383c0f38d190a82108475d8025002605bc78c8dbc82e703ec8e083ab0766079c0b981cf0822383c2a3880e82e7108475d84271fd236f207dc3bb075a00d477780fb02e617dc01a8e3508423af42138dbf09f6296a2fbc0351c6a073c74e83270a7e22620b9c351039e0d2a07dc0fb09b2009400984211d7a137c0b78dbe81f700d41d683bb004a004c07d8173134605bc1a840fb88423af401a8e35007617dc21384fb11420c843a780fa91430094009816c913317642f186f31bd6269a0b9c0351c6a00940098321065605cc6df488d884a109c78f8f210ae921ae31d847290af0f4c47147f5904e16ba342d2690b5d08ce3568f8a845f1314444822f08e2244c119870f09821a142c3801300421fd42e285a701be008400d81110bbe1764349879d106f20dc79881231ef920de094811f1e6d1fd6119870f09821a1400d8d390fea481469b47f58bbe1764349870f0b0e006c2128427004215d42d381110f3a3d3c7c6811d1f991e7634388fa8d0b006c009883725aa1a12356c6ad025204bc7cd46ad9eb604b47974685a40a0b446808d04846708cc489448b81863e2a119c5df0bb21a4c117863b098208cc4f189db08e213142cf868711661a14356848b10d62262356cd2b1a5a20da342d0bf1eea122e09781230d56510440188568467177c2e884c10cee1764349822f0c76122c3ce89d308e2131432f88a7000a08cc41b8f71025e443a119c65f0846108401a8d291e0a3b247568e29025e016c34292c10bf61ab43fa83cf07a24934119479d804208bc2ef85d90d2613042e88677091622a4451801b098a044423886870f3a16f444688bb114200148e0479da2d23dd47fa81230f3922a600980210b821a1c8b48471098a3dd43ce80df02523ec2451c5a703ce177c2e884c10cee17643498425084e17142ba888d114300d41df86871e0a0af446347778b4a14a2117c4c50eee177c2e884c1045e19dc48988a1137e274432f8005138a177c2ec86930d0e45a4782883691431304450830707ce228c4ed89e308ee1a1ca4791cd115203a4077927907f22672451c8fb07960c1c343927311e9228645088a31166229c1e58d1b10ce461c9f0422f898a1ddc21284270e1e161c11789cd115e2784490894103ce3492490c01b004207b410580ed022235bc490422f91f61a1c2ef85d90d26161c38784c50eee006c2128427004222641178575106e169c0888ff51a6222844e280ed1259226685f8e03106d1dde3bb8899082924764a080eb1331232e1f9948c915327a44ed84c511521e72463c8c713ae19944c348c78cbe19844bc48bb8042006c0888425084e1e74454893113a603b487548a98cbe278c4a3889d88ee1a1c1f980ed239922663bb888d081e0ecc1da8836911b0eac1d688368eef0dbc21180250036004c2108473098a2234054838511321ddc2d2954a9133006c01095a31ace044437b8899119626cc49d88a913ba340c10280ed1f6d22666b388991176231c494884d02fe247244cc88b113a22644a9c31328bd22ee377891d0302062c45d491da06640940938fba911b0dbc1c58387038e568c6b3891d12b2257c4b0888d2992254a3e9c7d321f9359e21184271ac716942954d5b87d61e226aac3f7283d354634982ec9a8f0fd494e4d418036368a69cc0130042037a698c8890416234a693c2a3010d34962d385749a3b0fe4a714d19aae62432685c2a11f4d340e0be8181127510d601d843494b7137c19589a29487164c47d4a37a67a1dca4a5c3f9233121ae2ef85d910d5122e260848b11e921ae34986871c09122e38a848b0982177c2e8867710d6197c48949218bbe176434984c50846006c2128427004220dc2ba90a1217e169c25a81111fa521ae85d8e01106d122e2ef85d1002610840108df1098a130406f88f50cee35042458004906f109421385bd0b8215d2411c2fd24b9205e1fc81fe8ff7029c23947f987a6104a3f8c5c31c1e170c2dd85bf1c2247020d9c5ef03664ce202bc5ef00ad1f4e883850720611e9e1048a888ca3193432882ee8193172c0644253a36a4a449b882528f3f016c0178d0a8eef071c75f47478e8e1d8c7a681251f8d1d8e09781271e691d1e7ed8f59024641e2360c3d10cc215f438e436d8be60db233fc70322851846a958b228c1f105420783d70e71110e32692dd0ced03ee01d936e80c7161ca7a40358c1e1304031844322de03ec6d88035009e0cfc7458f1b0c22119c232844f1a423b6c7608747148600b402d8edf010a17ac3b0883d01121904316869f1dc5183e07d870f0cfd110e07d8063006a183c2af870f0ada110c43584f72b6219fe39c8eee8ae31ce4790444381f63a2c01a846501f6372476d80fb88c600d2056c4ff02364d6a04bc5ad0e7100d601a80fb0cfe3b0201ac035015a1b0201ac035012e110a274c0691a4d110e389844308b6) (q (ReplayFast.packedGroup 6 0x1a2467a4875899a14d4279484d80260b0415e80af24691a461db83a90691035e3488b3881a3004c06880d68fe31fc48108f4b035640023f8cff91e7606a47a0479d8026182427540078026001c01b4783aa462e2234dcb390cc62e9a348caf9041e2cba30dcaf9041229d22f4c3990805177e710918924f508be283909a80430c0497b4013845e24342ef859511f6008448993e10d0e21fc40585e90a8a004c892874122b117a6117890d120216ba117c0210a8e08ba2f1c59b099615e42d78825230e2054398872d0a120e7c3c145df802623ba012c6c50b0221d2010c021121a08bc00980250fe223bc10888b8804300842db8825230e51ec4744025804a22222ecc10907f248ba211c3f10d1e1112210c3f920a10d0e3428d0881f716a44a54025898a004c3a0890d004a029407d846f215903ee00988bf042a256a012c4c5121a0084012842308420d0c07d8472868711b485640fb802613148928423084211b43a090bf213242847aa803100b6186c486811b0842020c3ae875b24364a4422384ff0a9203ec010909881f7136423c80212165009601284c51219009600995888043004c49888ee8027004c07d890d0b2a0d0a009c0250026008407d912525da261c084888b1a310d0e1a180fb121a1a1468045d181d21e72012c34301f62434012892d0b6a20948c389130042234c684869111bd0d0e009802101f624342be857b11ea226448c402581f624340098595004217443878899125216d44129187068617644dc802511bd1766009802101f624342ca85d1113224a42da8825230e0d0c681894e868734241a145d181f60084212c7392955004e0098888868738844f0425f85fe0fc4a1e401384be03ec4868907002603ec48689130b6e20948c388df00371654684401384be008489285d90036261c1a181e704c20084146912525da0fd41ea80fb121a1094009870f07850d0e89280211a824bb2012c3f500420f542079125130e0a3401285e31d8609b44ce83c284bf0084892825f1116261a12fc5e904be2124426425f8bb2006c34d825f01f6243489285df0ba2178c4ac8343129e259c77c469b8bd200841ea80fb121a0e2c8ee895913d21a6c4cc89251c32264a34dc0fb121a17642ef85e30ba20d0c34d88af11af0fc4ad5469b81f6243434d950912811a6e17f8fd90e063f742368fda8bd3222c34d4013804a004c2f1831f238e17a433a92d6911700841ea91250bb2222c1fa828d298235c2445c5d9003648ea34dc0fb121a235c445895911ae222c8928021130e1a6c46f488b8bb2178c42486f28d37449401089870bbe17642e885e30686222c4d391250d35222e44580eb126d269e54f894093473f9494d9114930f0fd48fd497d91b63f8a46bc0fb121a44942ef85d90ba2178c46b83f507ee0d0c4ac89e920e242f47e882d727ae249246bc02107aa103c1c588d692cf0bfc4b3491da2e243c4166911691b7439416b911290af0f54a60479da0de3be222ec68528f51096ab5890729d223a2010c0fb121a1174010890711121e7407d890d08ba008444488db12260c1448388572796109421084c711f6163425586592aa5215e010845d01f6243442b8907923a22e242bc0fb121a00849e5859511b624642be83d10b6a209c4348a5b292a1c6c32c88f513463de2010c45d01f62434010957307ee290c46d8907138a04242d48856920f244c46f8d130986269a010c0211226236c22e80fb121a00940098421257623ec2c995a91232162c9e0816d0b6e53bc41293e3120d24e6343881c8043130c07d890d127216541fb8013004203942ef85d10cf6240422e85b1104a461c4be898711f61a1c4894987a24a10847c6951f212925f64869125216a42942a485a9138a25f249cc0fb121a240449c8825230e234c48991a111f525f64ed89b8927316d4ad685971271215e07d8025003616ac0d093548f3b03ec486857d0236109421093cb1252236c48c8913241e0c1432c879d130d1f5e934949688bb117446b450587e21f5a22ec97d08ba215c1fb80fb121a256428248578716103c1eb80fb121a246442b8a430afa3416a1d92028a0b22249e585df0bb217442f1834311a6181c2cb807d11be236c17b850493d31c1c46f89131d46234a4bec97d13bb0f5ca60495d8cc2344a22ec95d08ba25f64f490d892bb1174050801b002600841eb94c123ba130c682445d8bb2174432385e30dea03ec48684c32576028c49489dd08ba14fc2d7884d104a02fc8c389b912ba47944be495d8cc625724dcd47b137134962be943b0d81277607d890d0b261644496884913b934160728e2c9a0744942ec810926aa504c1764d0191f6388446f4a5b90d2246438e83d111b527a607d873893c70fc434780ef239903ee11785c301f525e61df897881f708bc2df80fb109e1964387822f0b76000c8e0489581da3bd207dc22f0ba2178c2dd80fb0a821b7a445c88b112a03b4492488b81ee03bc44549db8d121a1c4c9488da3ce525207dc0fb1119275e01a82ba8eab08343aa49d3875e46024e8c247050527361ea91dc929704244a549c5821246624dfd4f1234526ce1f29592934f244c33188f493471094210959c933b000c6f686a51bf5261eaa685b6909b1bb44264979806a0af24b0c3971a35257e01a83bf075a0af24acc889041a234a48ec2131111) (ReplayFast.packedGroup 6 0x1a0c4d182cf059a3f5a153c6bf036e0fdc1ef83a5044608841938063054e25bc48f897313061b2c376947b12fe21ec4a4858b0f961c9c746840b21f62302153c6bf064e06dc1d282a705521caa153c3270bca06dc2ed86f50cb21afc1d282a70e4e0aa62c588e10d9623f2153c3f707ea1afc03182a707be17842ed840b25b6165416e89b7133e249c4c682f91a120f340f08287055221e216ec59504421bb4a3d887d0f6a0b741ba8e9912790b76111898b13560a1c17c88db05b924f637683cd06ea52b487c829b21a10a9e49e89b5132a0a9c4d448b1850e15c61e694ac864f06dc67a83f707ea0c9c36388e0864f26b44a189bb13360a9e1e681e10b460a1ca5641b7836e1c3c1d68ef10ae20c9c2e981b70e1e178433c88b109820a9a458c5d30bca1c3c3708f091ce2360c18284c5116115c619385d30bca06dc38786e10bc2262467a85710cf22614784865f098225da2b8c3270ba617940db870f0dc233d42b84327a3060c9c46a8329870a330a192c5db0ba6191c1c282a3814a54920dbc1b70022007c00c8225044e0f5c1e1803701ca130c6c441b78ba617940db832511b20ca41e986e10022088400f82a3122a19846c148cd88ce11bc27c42a3854604f406e4329864a089400c8227078600dc09e8d88864f176c2e98646854f0a9c4f3866313b10a9e332866113a90a8e15182a7054a4322151cf9705463e7a192c1b7064a0ca420a83d3064e33142e985e504421b844a488afa2320a8c86e43278ba6004401185e50442031c96686e1064e33d446688af201a0a8c80848af915e0a8c83281b51ead22be84181b51ec50c9e1109119064e4372194c413064b06dc1128227064a0f0c46a8325081e0ca40f380110032008c06392cd03364a1c45b43298442379c6f6832785462362192c40d2a4a23520dbc00323b20f4c0db8329081a549419395250649114608482e886530f4c2e985e50dc223846cc85e10ba619e48b641b7800647641e98d95115e06dc206888711c2174c2f286e111b20ca46cc822121b90ca66cc85d30bca1b842f083290cf2442a194c5d30bca1b84150813d1f6506de44385e10ba6004401185e5044206dc1938cc3014219e4a00816d2256433c2289014864f17842e985e512a225a437086c70cf244aa0dbc1b719860c964a8837512ad06de2f085d30bca19e4a0080a30022008c110816d036e0c9c47041b7844206dc46183250652435a457cd9b115e2352193d01520360c9c80548af87a6174c00880230bca32ec2f08223002208942f28221003e330c6cf9401115e037409b907b2116417483690b705d23f2c19382cb1315366e1e985d30446004401185e50442235413c8cbb881a4b343708221197536566ca8d9a818f088c11080c69b3f17844578da09b37004400f811b01ba367c6cd4da18bca08847c5908b20ba3294a00896f064e42da6cdc2211f16329446c4d95800647641e98011003e046c06e85d30bca1b846ca8d9f1b3604b46c18fac9b3f17842e986789b3736542e985e50dc2360c8854d958ba617943708011003e046c06e85e10cf2365488588e11b331b1c48a4d958bc2174c33c85e50dc204b41828cf51f5936260088019003e037401b4d87844a089c1ea95492a8e0f0a6c1c9ab0d8e279a458c8b10d8e225a6bfc67507ba55226bdc3f707ae47626b7d5291211068e0d18f65036e3cf20d1c1a3036a404a6b3cd67035e06d47fd4d679e7a06a47a146778bc2174c11282211cbe19dc1614d418b4e006400f932703fe0fe40894d39939224ac08b89c09a6f08444754d318236340c4674d2d86020c1c4c24d2b930a277c60589969a530284a924d1991b2030c4784d0391d6082c4434d0185463e1267ac96f0d8e2622466c8c30d8e2332662c9510d8e25a265dd30b11c1329664e905d054241ea64ec2a7054a4162634c8cf01da23da633c3131cc5298604d823704f1290636d93ba8c5318a49b24a3fa2421c048aa4a3994c228e451f865f148125c6001865912e1318617784eb05d1296e00a800b01bd1efe1fb94be83e31efc0f84a4384ce3aca4f4c3f924f127861fc810903f5276e1e39584938b0bd494a49b98bfe487a4d3d5a31282216a4ccc3cb28d610123cec28d05d2475c3ce82ba9327169c28b49678d1e4fca4add18d24f525661f3868c856f1b1c1bf958e85670acc15b83c290b3188c37d92a110b10d661ac835521c90d5e81983572055253e04e8091004d25060578045002524de316921d0c9a05da281c0550a0524c62bc85b2925b169495440e182720382254c049095210fc305872a82b7193c05984828027004c0ad49298026367a492c0132aed2466009952e9227004c6ef490d802635ea162c0130589241e0098d8681ff004c07f45c78026171a275c01309d5066600981989203004c91946d380261b4a47dc01328e123d600992ce91df004c95946d180261b420bbc01302ed179e00985e6804f004c01348e98fc60dc4a04445f8ace15b40bd845e91bf1c442af870f0ada1b84340860b09e9234e34092fb09e922fe45f88d318c2197c63348d38cca198465d48bf997a31a43318cc491731c4c38785fd0ced22be2fe867891330164acf461b8c362ce2065c0351c2d017616b805d019500ae166802b059117ce35285f300760a8ca83488b805e4642444c8890d1e1a1c6524889993a))) (q (ReplayFast.packedGroup 6 0x1a543bd8741217d223e10089089107242410b88ea8f930fd46c347c59f7a3f341668fbe84bf165412f4789860e52321fdc6ed0d122632087c011003e0fec3c4810e8f5f2724344898e8e471ebc39143fb844a0884391810f05e70f7415d4201a8c2006400f811b040204443d7870f0446089411382f3006e0bb439183fb1eee043a391c22504420f5c15d80c685e7518400c801f023608040888223044a1c8c17983f51a62233c48788f718d2462a391c2010e461f144278659121e1f2446588f68f93248c49983f129191f166988d388e47518400c801f023604441fe8d310ed9080610081e70e1e35ea100c2010e4634dc2a388b68e47518410085c30e46272478a89c08e47518410085c3044641cc85f8723059a0c1c33989968e4708042e1908284031ebc08d8d410b0e169c2e287370e4617842e982250032088400f86730226080439582bb098219ea391d46103ce046c38785db044608942f2822704421c8439182c30786043c1fc81f70dea239446e86ed12f91ebe08d8011003e03743c4cd7f01bd1dee46e8689121d1db648788dd119e46c447b46f9a30e558233cd5472a911146a3082ea85bb169c0ff42b787fa088c1128019044e088448a83cb056e22dc1c182dd07ce1144481945b29f61bac43d887f11021d443c687e30e161c343b684030d7e366431d88cf1a6e238444390ed11ba0bd446c88d507b2471c518827d06a204dc92d932688a30ff416e84510e7642e2228c915056e22dc1c183cb11fa36e437688e485bb245415b83fd0f5e39dc48442b791ca0b7437682b685bb176c2f286f4856f0b7415b88e506f2114429c912688a324542e985e511fa1b7c22842dd91ca0de415b85db0bca1be448186ef226a19e41fe873d0ef6424215bc91511ca0f2c16e8903056e569477e87da856f2454472837905ba240c37787c511fa1dec484857d056e1e2447047c58b021b14ac7477b91ca240c37785db0bca1be41fe85d30032008c2a187c5034a233c0c5877b02d21b844708d9920ad1f161fe873b10851dee00c802303da340c0d285778146075216ec8e506f224541f083cb07fa15dc0bc8193119e1dec48482dd0a961f140f842dd922a0f2c47283e106f215dc0bc8193119e1dec48481c307fa0b743e2c4c51a050b761bc891507c20f2cad282dd0fba465c4348db28ef70ff4a94859703e115de48a88e50aee24242be878911c21bb415b4577922a174c2f2853d0ef616042c1857711fa23c4370816926d51dee29e877b0f130e2446a477b91ca0de448a83e107960ff4470838f1b320c4c901877b0f8a21cc0a987e32b4a07540508d03110e233c17d94e307f223722bbc53d0b4a15dc2c088fd288e113c43a469d8afa083c1e5837f1176480a33cc8e5120623f448a85db0ba6179436f86f906f21bbc228c6c522650d766528f8b193a34047c1435999164e0c8d14357916e233c18788e486531f6c8c38e2111ed0c9e43494c2864b15f42d942dd91fa473c48a42a7844608941fc8450836f16543994189850e1a241ae410f821e34b444783031155043e44f89c9060a25d2063c5e5036e176c37a88e5018e0fd41fb83df04460064011810f070a0e1c0cd81891236168c4a688bd0dda05f481682cb059a52820c4c91b117a1bb40be9032821f17940db85db0dea239406383f7074a088c11382210692043c46a952503120a9c16e8357205d0b761b2835921c10a9e87c83592065062600c80230382066a087c8d5018e0ca40db83f5064a043c0c4896b060a224a0c4c2f905fe223a087cd2b1155031e06382dd12ad031e0db83f505ba26344b98189018e1c5415385d30446179411086e1064e102ca9290fb014a043a193c3d10446088488c90f3115e0b34471871885bb031c38a82a7036e0fd42f085db0ba6179434a86f50dc217842e987150cf20b744b589970cc2248216ec2230dda24720c4c1b707ee233a063c1b707ee233c0db82dd0312031c087c023036e00641fb819b07ea007c08783df0bb6179437a832712e6226c46282f701d608147df432784460c9c075869d05ee25bc46082050f111a767ea8fe306ca3ee2193c1e1112e223c44186ed29f1062647285e5036e176c37a81e10b46031c19383f50032007c1fb810f07be0ff4111869d112e223c376837506264e7443c87c922ce1cd41b483670d060624aa0897c8d3b17940db85db0dea031c19383f50032007c1fb810f01d61a7417f82f713091a763768fe2864f06dc1fa8223044225341c590fa818f06dc06382dd87ea2372063c1b705ba22c406383270bbe26ba193c02300320fdc0cd85e50bb61bd41ef832711861bb40be9024864f0784189939d0f122302063c0c711620c9c4ab40c78142031a193c1b707be25440f088da85bb22c40f081b707ea0fdc1ef82dd124e0c9c2f285db0dea17842e98019003e018c39b86e521721a7408c893d135e26c434780f70dd63fca49ec1e106264e744bd891f1301249e2e985e5135a267c03187370dca42e44d089a5123f1a3c07b94a285bb23840f081b707be0b7449390d9123d249e0db83df081634a448fc95711b70c4c9ce8948864f2624a5389ba85bb078416e94a7064d22c62d181b707be21e4458899f0dda1cd434789a09163131443c85a303c222c4a3d88e49163260c45889b4864f260c10488c085bb26d410488c48553) (q (ReplayFast.packedGroup 6 0x1742056c2391a2d0216375916128b5019611e8912806742041458f53010a425c01880ad107a1d842818fd104a242c441d921b0ee61214926803306da349c7c890630272015e02392d6806702fc019907105163d4c0429097006202b441e87610a063f4412890b11076486c3b9847910724a447058065217a184c02b857f0062016c60886fb010612c425684cb02564fba032c63100c902b6019907104a242c4042909726c642f431880ad017e19340d982e70d2d06ce12890b12156115c84f8617218a170c0568085212e0a2c7a980311c163f4428181250eba1d6c952921b252212cc25784790ee61bec242857f0996131c9f780e1817a04fa056d0ab04a242c404290970bde1a94320861708ae427a019c03300af427c22b90aa80670a2c7a9805904a242c430c8085212e00c4705844108e600cc41c883d1aea015c8da92910ec2409484893110df6020c0e580ad1fa100ce019906305163d4c12890b1108a02fc0d9812b024a3e447e880470572129c07041b384a242c41458f53010a425c018844108e6211405f90c50852430438290910b8606cc42c84d909be13fc80381cf0a910a2e23790aa84a71c84218408780de021ca39425188da42aa043c11303ee5552042c463215501961739300806701947a9803308b6427a032c065010e425c2fd80590066427c30c85f3010a1fa405f82c71cde42f2043c033089e427a032c0652161021602c861909e246d444c40658066116484f4033810a00cc2388f52806702143118065005e021c7c8803302560b242fa86af058e02fc9c590bc810f00bc0428465212e17ec043875b0f2a1f9c281928f12aa3f4414c84851189021e3118065236a207c1288a532179021603290b10be2021c7a980330109021e85885f110c6382c043940f0f2a1e6c8da92910fde4c44961866708ce166484b92a3090e11ea043d0b1010b3e442f8862300ca382c0438f53005e22648da830909e23f441638139015e044c037902504a60a2c0424899805e17c43ad87951072020c94783050c81021e2f8862311321e543f388390c821a9405f90c508ce425c01d808708f608c414c84d90d964c848604899a36a4f149888fd08d5f226453586ae918b04e4071485f8afa1b1c42f9202918700c46e648c1801e002c0d0450f8b36143a159c035056522f629c8a4091771654a4148b783ce3a4a458c2f91aed22be1b99594853f158c14f48ab817a25c2274c03f09d1227e29a892c90eb161443a46d78b1a1b5a24ec5a32af503fe1d880fe82b712740ad466d8cda34ea44dc0351c45225e01a8e3084970dd48b5421f843e092a449cf071b01223e3878e3691170ebc6b64887879a50c2441c59b22ad21de1d795508f8b083ca8247b9879a49aa066c379236500ce01980cc853f15bc14f4333806a0cca3d7d4dd272d1db61f58e8c81ff0efc07f4723a30e468458e46958d4630da33cc20d164a045c58e46778b6e51e4412467387ca008224ac57d164d114626884f487f70f8c2a5854f097a1ee4406839b1a5d0d5e24a85b2856f256c41242a387ba19d4a1a401991b2014c00c422786ea0aa200cc2a30032236415b8119044e0fec46e4227844e237215bc223044a0e9422888dc844f19cc11342a391b20a8c15b88ea80a70f7433c8052856f0bf448742279a060adc4954053844a089c02985d085470f541518676803323641ab82f300320f5446e86778232221c17f890e8bc30adc47545d18e1e3dda1fdc22328c2261a1abc8d90bc2176c11182f30d26261a179c2f311d5080610082b685e7006415b42a98626509a10ec68f217d061ea3090bf0442014c1d28225030e031c15d81192a92129c33b418780a61cea08cc5e10ba6089411082bb043a5522087c3c911b1014e00c805304021ebc26294da8033006415188eb0bc2176c10082a70d2a23743bd890f05fa41f200cc5e10bb6088c349801905da03a448788f72316233a00fc5d10f89006600c801f023217842ed86930ed9014e0c39083044641cc10085e10bb6043c153869500a642fa087c187021e0d5a0c3c10f054608040c382a70e45061e47585e10bb61a5c48788dd11ee0bf43459114821f080408785e10bb617940c382f30f5e0a9c37a86952236445415483fb12c90aa61798201021e061c3d782a70bc2176c34a91150bca1bd488d822321ce088486680a11ec600bc8c8903503ee0aa23d7c2a309120802179c8d5021e0804151818701420bcc1538489898a35ba179c223044209f42ed85e10d2e0bcc23691590553088c154887685e717842ed86970032179400f811903ee1bd424487af10ee0bf41794877932e1a1c4c844898446088486d90ef1eea41544459172830f069c2f085db044608848399065210621dc050827d1eaa0164017807f09121d6c85f818708b2428243bc5e10bb6174c4b2864721661a8c34990be8e4723ac4678207116d0a8e391820110ee102c15188d490ef1c3c3c5cd87018d1c8e9ff85e50bb61bd42f086950ef6466c47242f38d1e277a100c887021f1c8c100811b0e1e08941138883021e224c17981e707f20f0c1e288eb121e45f447b42f3912e223c48788cf0b2e1e2c179889b18d221da179c0bd044a08841798d189137225c1e48d7f11b11e2e08d87230402220c0878897119e0f943c588f6912f1c8c475489384021c8c44185e10bb6) (ReplayFast.packedGroup 6 0x304c1828c5091bb23745d14913841a2c22488c6ed186511762ca845c921f085c5d048fb849a284447d8b7a921304547f148f99d6e21ea126c24d1749239603481a49197296c968424d849a122c4728a1111f224245848ba307e62e4407688cb2341242e8fa91309213216c0748b9116da2e8c89683ed1197142443c854f10d252d446548f9849a122c4728a1111f22d2c58480eb022a2d2c5c8868f1fbd23e61fb885b16962e8c0748b6d22ce21f43da82c91642477c59b474d8e9a2d2a472cb7b07960f9c5b68b9106f2238e8d7912c8e9b23e45c3424d849a0ff43a6424d97422dec5088217049a085c471474d8e9a2dec5d08a11041a2c241fb848b23022d740658b6c919f479ca16474d91ca37545d0848b0afa0fd48c08799119e209a2e4c74d0b91241e6058b90920324045d149058dda333a481cb8701862cda472c73911c924065d088d7169523fe07489e891fb0e6c063448b974a2a142458a1104222e442cf87e716d923ee1838ba2883338845c8421f8832087a2e4c4190b9120d620c88348e9b10643a6474988321d2247cc77b172123de0748179264d122e542848b16f523761828b368917237424584c111b9122e5d18a11170e197c47b8b09040a23e45c38a11166e19f4071848a91f33a8c5a583f5051a376c4338d1b079e2d749d18385164123de42d80e9172223ce343859f08ee201ea208509100e0e5c6be48f18d1223b632f82ff24e61aa41cd8397233921be23284f29003197c2c184930ffa20048c3886f12c247c2475cdc70341239e2c98b9091cb1a6444490be91c715f43f0880b08122e42258c3010961237646e8ba08ef71dec63948e18b262b9a46ec8dd15090fee1e883fa91bb2e9450882130afa53a45b648db8702217a46cc3771abd23561fa8ef091a3152483c48cf90d2232e9018b5c919303a40bc935491531604454425ba97a096c03a9354918b461c73548ad87f227a40ff818d056522969a691e728f522662d0868b01ee490493d488f8a9242b2431c3e705fa45ec68448598706556a41ec14b107921361c1835690470f9c1e48e2105ea45ea192c3251045211617e83e324e920f603a81a090731a3caab481f8d42555a406c6872aad1fde41887f58fc64de21b6c2fd06d90abe1f780f7055d1fa608a8fd28fcf0f2c88691792b491f26192824c8c9f193c90e478f84024d3a3c5c3c72b491dee3a9887d1c411b463b687cb0da11d762c99276883718ec386441991f2244420d875310fa106437688e68833106448585950e620fb4473474f8ffe1fd2369c1050202009a13dc73f04f51b4643d882c8d5f161c39b85c4839f16940e74697844a009c21e84f48ccf1b6c8e844bb9b9621e2246c2fd07964baa20fc36906d60e6416584008833244447c841907ce107a029c6f700a5107e8f88809083510761f891cc8837167c20d841d0d0e12da20cc41f098212ec2c388ed0e6e213c32c87bf125e24d42cf84190836107448886670d0e15fc2464667883e234447f85a70c9b15042e244bb8832106c20e84bb139e26f44e1864d139512ee47c88f30976106420d841d128a24fc326c5830cbe1a1c2cf848d891a3ea425b44bb89761a1c48844bb8832106c20e885b122e244407485830cbe12ec7d4848c8a131a1c8e6441f883e131445288ad0b46106c20e91a10d0e4fd220fc5a3083e161c284841b083a199c47c84b9101a1e3c645820b11da1cdca62864c8ccf03b447c455987965462285c3070b06197c4cc441f883e245a1aac35521d1107e2d184c1098a107c2c188f2883f078420f841d0ab21d4c47c841b083a12dc25c80ed0d0e22b2284c53b0a8e142c464859d083e106c37586670a11142e29d89050b3a142c333d21310f651da285c41f083605fc285464d920a53f4473461d8c3a03bc0758bfa8c3b32840768bd28bf71afcab645f58566080a2f9c047004d179e211854f13c517962a6854b0dd614222f0c68f2399176e35591e92345174e1bc837b06ea2afa2ccc5870e55140e02293cf02dd12ce1e4958c819715f49e9947a807700ec06544b187925572192c7e11016165419244ad82120bb2244d3e10d0e519a09ec13d289d121e09b8ee4802300444a0447b8022253a23cc011126d10a600889a686c7004442640d180220342009c01100250cae00889288653004449242f380222462162c01105890ace0088906854f0044447419980220662112c0111201088e00886d28443004447d420180221b420bbc01102ed061e00885e6804f004401341198412565a087c2b30485032e23d85fb0e9d00ae30e802a818f0fc48d340198ac613ea008c0110196031c14c80191bde1e2c3e4877b030d032e00882f280a71bbc01940118022032c02980c711d5032e00880cb11d6031c1ea8221044a0af421484a71cbd032e00888eb018e0f5408c401187fa178410083fd0022122402988d9021e080415388dd05ea23941bc82a711ba0ca420040238dd6444a008c011018e11e2008c8d507ce23ac029829907be176c2e982230022008c2f2878b23060f5420792cd0dc2006437a8da51cf2032c71c8e7d06560d8c4cf447987ce23aa214c22504421fdc06343fb8cc20c221b6c68b01ee0fec3e243098afa4652173c0f705930a1c938428b89ee10fa128c57d081108f6376803284731bac01941cf899a14d429641b387f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2834501927b13f921ce98992808fef058c9b44077899a14a403b931c88eb11d412886f90cce10d624284cd09b209441908361053216b43a1934f086e426421a853726d20d1c83247f5a8f6334a23ac6f908ea0d842d68741073a549c73b880d175514c63768b4088eb1be423a882710d216b45c785312b022e5a3aacaff0eaa2d0237cc5ad098d193e17d8b4e8bef2c343aa8b4e85e71634179447586c256b45c7425184a211d450444b98b2611dc25c447588ea17dc12883610fee164c38385b48bef0944506447584a22812153c5ad0af656045ba42518bee164c15383610b5a0944ac08b750af611d42da45f7854e2dda23ac825230e2642153c361054e11d41e385f726f21f6c8c68e1b29be2c322fbc3c706fe16b458285970d3a54645cb87e1101625442da44758b5a2d6457e95a70afa15ec5b1958116ad0a9e2d481e706c216b43fa8475099a14dc37c870f07ba162c2ba89890bee4c3c31987410c9e0a9a37cc537099a16b439e89950bee4c3c31986e9268e4d3c96986f9081111d61b087f508ea21cc2d68741132a256c1ce853f2a724c3c20486e90df31be44124873aa4e268a23ac7f50b52079c1b085ad1cee2d8c387887316b613342c5857508ea0f9c2f38b3f07f22d843a08509132a03a4073487386c215e4a748b528feb0d842d68b590fea2e5c43989518af656045c1487386c225445ac47f58afa480c3fa887284a32d545c0825116ed26968c7943e93471fdc2044251a986485c12849a1a87e2d624cfc57d1701266e2bc8b788d670af4160860d09361aca4cbc2fb1625256e1ee855d09a61c9c4ad921c83670a340d949958722174c8494991a8f62d924c7c43908e526361e58a16931707a498249898722174c717496f92de034c013411d823a3f1a004c009141d047608e8f88930b0e442e990869307172c2e785cd063e4a124c0c06f246d25fe329897d816e120a2e9c97f0ba625f24bfc5d307060dfc55e497d958e0e04655497b86f630ba130c31f0bae09824bbc68728811ea61f388250f5220c24b7c96f004d25d6a0d804f08e5138e36284e285e31ccc178868f28f6321a4b9c3e712e30fc4aba45f587f217d24b7c8f5263525ae3448cec92d3007426a8f0a85e351ec664408f871208d404782f092cb20c43f1943e926f065449b4961979e179c5fb495b8ce21b924abd4e9199125463fb8798929b120c2ee85d50de9250e1d88f0711e925062d483f9233207fc0cb82b2927715e42bd8bee86c324ec1b085ad08d6093c4a68a17128628141c389412a65250e4a1893b07e6165c2d68361049e11aca99838b140e51ec376831306ea21ec49087cb02f20d9c12489511a2218ec4aac0a7050125463658a0f0a72253e05381da929b24ec1b0894d140a16b4127846b070e1c1c8c08a07075e0ec4a3d887910d254cc11a8a310e2e45fa4a6c93b128925260ca9452928b032c503494386c224ec4fe4941a30643641d783b11c7924fe28a90f6927708342d68361049e0f54235893b127b530457b493b86c216b4127846b041a2bec58682ff0b2a006c344887d10fe214c40586ab292e18ec5838af70a72029c1c581db05024cdc9334937831e009a49ac6cb126751ec376824a925f0fbc495c0f712cd244e3eb801a91fb23d41e147fd8fae38823a7c073004d0d862d481e711fa0fe428b94e3233207fc0858197033216b41b091e107aa0a343a7821314f62a04489839306661ff48bf491387aa0a341b182370ffb196415d80bd01b629fc2bd87fd09251d3e2d6836123c20f541468707141a164c489839306661d3c8bf49138b261c1c1b182370e9f196415d80bd01b6282c3a786d88ffb51f43fe48fd8b52244c47e884907aa0fdc0ff9183081e05e41b7892f042629dc53d892b14f124be5018a07140a24ae18983e912431bb4972947a91fb23f410b951516ca539407494e307be064c2d4947b10fe202c5bf8595042e5454a4b8b790a72511c22091a916ed23f6a8a94e501d2280c5048a0706f251ec2ca88810fc6285434482fd11fa1daa489d52d1092550c4ff4901920e0aaca2485ad120e09341ce891b1201241e155824d0e6e2e84489824d055628444958b3707ae241c4908b4a92270aac12687371742244c14682ab049a1cdc1eb892b296a5304496c31d098d24ae4958a1092270934155873714222e8449686f72a6e00cc48989cd164124b65d18b4b150a006c109958692571bdc5429537042600ca494c691289a0d3a493c235238e0afc3908d8c924b49a400d49178c4a0bb2487c499098d0aae508890f0556245c5bd48ff8dee54dc7da42ab855628444928b6d17220f842608ba3170e11dc3bd850911fe2d2a492cce1098233a46658cdf08ee0fb428489e301d227a4649490f97462dec5088307172203345b648e981da16846a68687248120f641e82e88cbb24ec24842ab94220aac673890f14220aac67e8ce7060e396c66083c711d10aae50882ab042e2dea155cba3049a28445bd83070556249459b42abab02246c4068b90845b197411682aa924b0f248be8b9092471a2c98346b78d6e053426b491b8af62e1a474d17d19e52376338866b030d122e41883c711d10936508824d0916237247dc6ed1995122e24588fb07aa246c490d4c1164124768fa831e923709345088ba305fe2d2a48cc6ed19b5245e1058b08922b) (ReplayFast.packedGroup 6 0x20e4485d3e1169d20e62bd883891fb216417e8b948d53030c17b923e8b631a2c35442f196ea15ec20f88fd1922164c2d88825230e0bc247ec41f0af6108c4ab46a98cc61aa2359c37928f645e41e489c4883f1acc10a85ad03922a0453f8a770b5229ec1bc83e30dda259c71080e910f622040fe87cb0fc605e420f47e98fc61daa3cfc221238d1cce2bd86b987e21a3c34287328d530be435446b396ea184e2ca857b0bef1a14178c59512e20bc22b7c57b08b915a6a3f85b68a67299c3448a46886b1a24672436194ba199451d429789020a5a167c12b1e95094636d84fa83b3547421a8c5e80bb094402e9449059e017412885ad06c252d442483f5051a0f5439c92f103b21c3c18e920d253e0d8c9ea8533032a47d42b4856e8a670fd414683d5241a257c48593d486c3094402e82cf296a21241ea94c112de0fd41ea92ed1a8e47cc8fa84eb0f3a37dc1b042cf84a201742d682cf0df214cc8f042cf84a2017416791e086c30fd414683d5241a257ca1091308617000c2fb93ae859f094402e83f507aa1acc37c41858d1e293a034c7e5229901760c2805d13fd010e0348043015109ae2bd88d6830b09441ea8185061609aa14cc6b911f909ae128818500ba0d8414c8707082a26b43f4922504d609941368f5520ca42cc85085f10f3d06164a88251030a0f544d441858df209444a8840b022a09441c2838b0b5207fc0cb9317030a0b3c33a86810c2526ee1fb81849353103c1fb811492a3094402e83611aaa1c1c2ca89508fd31a6400f87e88c2701741b0934f001205c430947e99496286c70c8a468c27294480242778e1e0aec15e80b30e4a15d202ec25100ba512413b430ba71a045213bc25100ba09dca55807a859f4d3c9b6834102d909de34c805d06c242fc841825107aa104c1fb841507fa0a643f482cf024a3d5413b826b216641cc3518613061628b24c5d2fb29dd0ac6158852e9313164ca2049838c0a0d424b0d47b159515be14691ef063e260c2b783c28dcb0e2c140405d8b5a094402e89610df2076442486e5130e01c496892f124191b962d6825100ba258437c81d9296a212414683d50e724bc48e8831d241a0af43068ae901a624dc8fa92d10dca01cc29c91ef0a5d260e29f852c83b34bb46a38631296a0a341ea873923e64bc48fa91d1063a483415e86e515d20e2c12a80d3148614e4112893703b1258637c825100ba16b4978920d01b647844a08533a5e2483414683f527aa036c1ea82bd0e7247d48f991d1235647bc12286e504ca13346a3929f25a22584039806f0ba215a4299496fa8064b5c4d8496187ea0a341ea8393063e47d44c393d523a92046007823704c1015e14683d500ad1fd6392866b1e151ace14681e712822ba406d855d072519e603792388cdb000c04c85f78cb237da2f6c6cb1801144e0778bb4894708940ee405d80ba09441ea8513022a39d498b81e70b520fdc6d784a31286103c2aec3330575144e1288d5500ba01ea270c687156d13262ae855b0a55129605b94d889470fdc4248393081d0cae2e791f8833b53a4644407b8cf22bda02ec25107aa017420783f7022a0f7c1d883af06c216b439c86991c7a131c242867523a219b416082bd094201ec053845b04ce067203dc5ad0e7213fc03d832a88eb14fc4d4407b8a6e01ea195c74728ba00cc2db8989104a18748c3801b23e22d1a158c4d30de9080631993468087010c01f84f480d301a4036944680f70804224864308e5017602e853700f506161ea85a91aaa3c1c0ff8197262e23d41b1407b80ba0d842db8825230e09442d6846f081613fc2f684c7090a0cac08a86071aa601ec2c785130066262430e84750af217da03dc5ad08de181c24d80db094a12142f685b7104e2044412918708da102c1c283d5053213fc4c5896f00f61ce48e886bf28ba00cc4c4861d133a15d435984c9056211d42bc84e1030a416482d86a320bd11d63fa91a112c101ee4c5846d08ae11bc27f85150066262430e899d0a2215d44c1807b0c6211d2195c3d50b52355478381ff032e36bc98b88f50656128c16049919f9e41fc0928f5091a7234c27b419d833a264417f8b47022e2bea4c8ca89161a2dc46ad8b608bd74c4c52d89ba80bb017408a805d04a2102c1c283d50b5a079c2d484c71aba36bc14780b713220b0415d84a3006a15d202ec3610b5a131c3a3826b08e2116c39c86990cea429485185eb20d63f1c0ce90a70d4601724e0c52f09a647ba0cecef920ce41f483b8fbf096a067202bd20d00ae0af24dec3c313221ae429649bba79e066a4dbc1dd09ba11ca4dac0431e910cae1fb85a903ce07fc19580b70a2126c614683d528ae48324d7d30d1e9926b66aa82509357172c9c747558ade26422fbc5b5104a46348c387550bee34244198b46935324dc0ed47cd8f9a0afa4d3c57d0af62b924d1d00f21ea06b4818491d87ea0f549768d47123a47d48f9933511dd24761fa828d265e4bb400b891c932315b44f283c288eb134c4f28d61030d10d61e78b8084a356241288475104210d437c4475ab121be41ce952708ea264412883610b2a16d4412918716fe255c41991cb185d2646ac4847506c21be41ce952716fe235c5a142b7856e102245ec58b11792626237845708c611b47998fc51f863f2402d861f006228da4adc7072a6125462d98825231a)) (q (ReplayFast.packedGroup 6 0x2a841bc9086956f0a348e38984956b0e442e9907521161a9484449f78d32138485f48ed847a13142c38e0f07ba487433587270e1e23b4856853b0b76115c15586f7214200cc28390272732120c8e248ed90422652285cab3291e2ada1afc6990d12445211eca8714fe142c5448a8b047a19f41af865f11d90d7e53a83d1292a219c8c3835f14ee26667108a8086bf0fd48768a7106be29ea476c0e31f161f9e4f580c314e908f653f8a8915161f9c4cc823d14ee1a244f588ed14e203a442d4999847a1f9c4cc44e18d1213824ccca771d4627aa11eca8b047a23ce538889990b603a44798a80847b08f454547e794fe2a2454587e7113229dc53883f10d12216c4c1ca8101d24fca44cca8b0fce29dc44c8a808fcf43b4538823d851a0fd432f800307aa3a7c6ed8867284a29e46b28a7b237208f220ec47708391f363e683b71305142e3f3850b15c22b8c5728ad10796266460989f693330f2c8768ab510c6167c56e450b93322a245458a7d07ce142c4f5499995162a243f385830cbe2a1c53e90ed07ce266417e8a768fcf1f9c5388a7b15162a2453e8583079637444d647e795ca2b445648a950b461f9a42fc6ef10bd15562be85548d1b16541f686f110a2153434647d9990e1f64662821516e91f663ec8c8719560fdc2ca8b8b0dd62e0c34391e50e5a21ec43e854f0a9a484c3a9850d097a05e407481fa998b32ac6438b8b17061bacac391e48bf721a42fd4cc38d0e3306375872c8ee30fac377877090a31ef40c0885099770a4c01347d99956321c3ec8ed3160532ae0cc8c87170d32963c6887f26ad28d6aa28a3499430bf459d4c9d8a923eaa447c5ad111d275e1ec828d13ae22da644c3b707520d32428c6f110a1321e64385910af632242d78825104e461c40287bd19270e7c5b44c898b2215ec5b887698d0a1ef21cfc4770d0e47948f884b70a020e7c3b44c878af60664275c45d16d9099608483f707aa0a348f092ed1a8e31b48fa91f309d6099468b48db8dd6236a639c6f10bc531b6084934113c131a63428c5f8f7a3b3c5a04c518dee08e2619c6eb2af1304ea6f8adc85e354e4a748b66833330cc6098a3b03320bc43ec4c33947629fa609ca3b0b6e20948c3947b16cd0bc607d82f0914b0f444524c11a45e08841ee91f50f39300623b83ed0a1110ee21d809f0c8a11ca51dca3b0df12f2622e8b1694871174503497f92fe2f242414a3b947616a44a581988917122c4234a3b948629c451d830d14760d4c6008a3b0332290c2d68a891822186c544866307e62a0423b86870db2473405e80e92ade0296052813e98232a041f983d725920dbc23b91a10d0e21ec8e687cb01d207bc6a38249247a29ea600ca3b061a06645218a8b0b5a1ce48a383d314f22fbe0658a7a9477290c51d8825230e2a248d08a80979f0e149c04bcd978e19946034359a30e46349e3835902f238525e5ca0701862cb25e4c29505d52ed60818107004d2bae5868abf8cbe2c3a55ec9b316592aee1e48af89523212c13e4a43948615ec535c45d15fd290e10485970af6290c412918d24fa2dc470c8b6894cf386458e4a43841228ee2cb88468f6f202c3db496b8d160be41fd47d9947629fa0ccc7d903322d12178c2131415066617881991aaa03a41f887d916ce2e0c4b591cd0a9e11720ccc1990fb229fa0ccc7d9033228ee1048b028fb328ec52146d9a3421f6436c4a5d84122bea527c2f9050e0fbc23b868b296d28ee17881991476293c1788d5501d215ec490859506862baa51dca3b149f08245278d5501d215ec4908a5388ba2da2527c57b148f2c3400d85950d09290e2bd8956948350e443f4a3b94e224bc5404a378b261ae2396c5950d0a1cb24f2c6631fe125c61f894a6884f109c360496b8d1e25aa0ccc19912e1277e0618af8938b11745e546558caa120a4b7d569027d06fe32f866317910676412918715f646845a341998df206644b7819d0b6e20942bd91871389067634c811b0af613fc0ce81be92ef1a1c5a341bfa14e11bc22b846308da3d3c84e9095215e016c30b803118d90666178811b0b5a0fdc2d48d5503fe03a408081790c1e06641b781bf12ed195632a83c2837f00a434c857b0b6e209441488050f0206fc4ef9177033b1a1c344819c93bf429c4c4845708da42748578617254925de2bd8977104a1e624bbd187100a25842c9897725de26224b7c57b13be27944b788251437164c42349e78d0e2f324e2c9c51c422f4c08c8c8e93cb461c4ef8e2112dd277e5488ab71c322aea4d7d5132159259e73b8b8c9023002c408492187e2259a304c3ed12410db6107836c85cf0be4173410f8c12043a0d1c1a3135d27661ec948085930be416449d58b2656a242cc21510b1273e1e4932c80a713fc029490180ba2402243c067090d0a7e2b6829e8cdb046c336455da3c20a341fa93af07aa15720f8c3e503e1272e4af8d3e8dcf083c37349c38afa270a4e4c0f718b127165fd811919ad270e1e5884c84470f6c1118726935b197c2aa49a9878e0ad22e4c57b168910b670c8c90885715ec5814291885a10ac2e4428f851e0a4424148fd96a25254594441f87c623f2178c41f05e225c65a28b8312a3561c71048fd85ea4bda178c57b05e2107c4a88b4711fa25be46b8aea92a315ec178841f12a1255e22e8b4092a3164c2da8825230e) (q (ReplayFast.packedGroup 6 0x1002337cb4d11622e4a179c66f05e517a6143841f0f464f6a2c1c6050ca219ea28dd3e1193d12ee0518dc48887074c28d81dc8837106c140435f8d1e220a0afc2fd0e7e0d7a056cb8916fa02b439f802302be110c2f48cff1806160c68e879f19fa337464084bb0f7917a6404879f180a160c4d685e910cd1e7e146879e901319f464088090b0626b4433918727c2443c1818c789013320c181948f19f1110e5d380ad0e7e20242c1865f135a219c8c393e1193e0bf43ea8443221d20264048ca882bf02b40af8ba6811f0e24047415f9752160c32f83cb137e1a1c5c9408f811e057c4ec40ad96fa02b45914835a7c22e4a34dc3e71a89176e6798cd50de2502a056c023015a1a6c2ed8ba68e930c4c1b8945e8bb7176c3a48b0b01420f9c6db8b6f0dda20b443d87cb17261a1c9f981ef06d6206c1248e7f16bd1a6e34d8ba68bb72e9c2ed8834913303a49ee483587ce1d044048bd10d32327c34393f301d2539464686f72335202634c87d48bb70f9c5a68aa117250b6e8d2887d0f6a1a2416d8249050218ec2ed40ad8046202441a80ad0e922c2a2f4d18727c22fe2056c5a303da02b45b783790bd21f9c34189a916bd20d65d3874121060c0c59c48098e82420c4048ca70d32087467b480985fa1a6478a8c9e86b323141ac47e7a772023a34dc69b1672533c5c947d58d120bf488a47a1a9ce497a3cfc9e107f204240c6819118da08847d7479198ca32144fb8cbe8e9327841fc8109031a0644608408f851a023a379c7e306fe12ca338c53f02f2076a30ac7490c2916760af8165004d023e047879e89c314e495441f187620ebc1c48e3c815b2c2c5d08b6f0b3a0de40c586ef1d8e0e640f84023815a2a1c0118ab114fe138433887910de607b44798a888de7216c0748aed15ea3004567467194fe27e42708791151627ac538865f07e62a04a46812d1001154e2cd86eb232648549a644e194fe2a242708a8b049a226453889eb0aa651dc53b887910d2346c33893b714e518f68f288092881138653f87bf13f21cdc31e94490d32138231ec063109e18143df873707ae032433d85dd0de6451c31e47918b4a14ec357476b87a229d2270c6f709c223b48b94671879e29e231ec699151213848b986eb138e25a454c89f715cd138e26584e28923219c244d1871331111e2d18a8c84ef3c0ca4a402394fe2a1c056827700462ac44fa8ad909122b4c3bd8687156627a407493f307da2b1a011c0ad150e09dc0118a890912124422383f914ed111e1f384470a171a1c540449189120bf41f180f513e61dec5654447930649e207ac37922ce22043f1887d0f6a21ec3e586ed0ed60e6c1cc927111ee0da2011ca8904ee2a1c056848921da07b453b86990046046c34482fd09222a0410d8a7b0a1621f423b91ed0f22167c07a87530c7a4a4422384b6804713fc37b8a7705fa1a24011450b94ee2a041f1868927e512262448a8889234f84540448994fa29fc2858a77051a29c445a8a8107ca168423b93e10d0e473443c887b10fa220407481ef0ffe1f2c3a987e3096e29ec1bc86ed06d20dac40d83a107320c5c124862314f210041748a2d14e61e8411a91c70ede02f432c849109121f542f788348a170f8c3448a71149e2a0213bca8711e22a2453f84c514fa09dc4f480e907ce4f74540427784ee27bc3388aa884ef09dc33186990a16038c3f386891f3923c653f80ad156223c44fcd26f13f523c64788aab152627d4182866307e6523456948f184ee23c413b820b13de198ca4789f8956313145434aa18d12293e23b8a4e951b1a3c07b80c68fd30f1c1bf87e891e32a745498a8f29222a5a1adc35b09391c5e11a838523061dbc38b955e865b52b4189832c8aa7160c32f88f1023e154a527c0f7239927de2d08a4e8fd31fa444049c78dd62ac24b4c6eb157123b63758a849083492455047c18b0a13da2f4c5a307ca1bb41bc8a9f281603a443d888105da1f2c3f182490bd20d9a338c77b155d19ae4e393788ba734cca0542699a461a24652423d907a1742056ca87047a02b454482690e6e27da134c73727fd02b60568a8904d229f228bd1f523de00ca13ec30314e909a61348a8084ef0c0c18389ee84d3273c53a40ad94fe02b42628a7715021dec4f540ad951208f447684c50b0e16f42e180ad08e211643388269279a4a648fd83f9151909a614683dd0e1e190c185826913d20fe408585d115ca1fd435d88dc84d30f742c382770cd61a4c134827304da494446582ec84d31c841ee826904f20ae455b4269851a09a492893d52abe261213bc3dd0e56345c8eb826904e608d452d94210ba6066c9a39021210a41a44208032815b170c0568395159102b62de84c5051a0f74387830b015a27a428b83f9021617440ff814b06c60acc3fa809f046e1aec13e825711b902b62e184c5051a0f7455a8721015a232c8e38ae0815b0f7455a87210cd60c2c05685c30b7a0a342c3870f12d2333c3e082ed04ae53dc0c38ae309a609dc3fa4969861625a42f580750126471c1c88280999f3324665c6f70066428c37f90a8999314ac29784d323de4d2a55acd17046a2ad2655c3dd0e564f049fb4ae5851a345c8eb804704d22b92609d1bf27ed2b9696b82e88ce30f7433885ff0e5502b61ee8671015925a60cf819b0b4a25a2571c23515c30e444304ac99546) (ReplayFast.packedGroup 6 0x3a45b78b89174e2d345c983e927b90a3e0568b6f115e2e82072c0e5174d08de005816c819f033c05681a7158a0e443a08b6f046e07244ca423780c20a3421091f523de3c32067cb7d019e2d7a115c28f0ae9033e056837d078e2e9c5a682fd252a1f6c8c3916716dd02b626180ac818b0cfc30740ad80c202b455880c529564364a24829c818b01840568ab1019e52d48c083df07ee07c40628c0319ee329c4958cee819f01841ee80ad156208dc06a82b9019e0a341fa94c1057a09140a0c5cb23e635c2067c2b900c20354067814104550a6e1f98aa0828301841ee838b139a477c1ef8ba716de2c2c3d186ed0e5e21f43a9887b0f961a642d1829b1936321464f81410626510484681ef06d10a6e3d186ed0e5e21ec3a882db05360ab435f93b485b732e45508cbe857301841ee86590572000c16d94c10272247216dc0d5019e0b6c115c29d058a4d54074822b18a50b6e1c580a104f20a0c315923b08da01d40ed42d38b1632aa156c6ed05361b2c5cd429b86ea1c2a11bc06107ba02b455893af053601840568ab1046e51a49d3429d818a2e9a11bc061015a2ac43928721046e27345914237846e300c67b8ca7125e33ba11bc659169a1e8c34c806107ba1c3c14e8237018b2ee4062822a846f4ebc1c580a123be04fc1d882bb0a7e08dc2dc81db0026063c05b8175099a15d42c785251a121f94a33429d87e21e8c66c86f70e5e45c4051887d027e214c07486a704561c141c5912e815b0184ac080ac85370a341fa94c113620aec2e8800f10220c7c8fa8986850b53949dc86d284eb0fcc143868f01ee1d9c1ad82de84af074c120c0a12595079632988ee83130f34143835e8307212c14140c5984203dc622406180c22e9a042c8af19fa03ec3688c0280c32ce43ac80c507ae4b241b7808529820fd4a5a81a7185630d40c483cd0dda0fb40c1887910f61f0c3e5836900c205e44f08bb904ae07842d1945f050a0cbc1968c4f0eaa1afc36581531892162ca7041838f7a20b462788491771018661a83ed0dda06244b18c2b06ce0da4124817900c227845dc825703060a1417482eb23e647d48f7824103ca432a062c0c51645095e5dc8c2b186a07842d18570831330ac1898c34818b02143ac83d7071602848ee840f075e0f7c06287eb0312316c5e28c7118f6168c8d2887b10fe484c3c6924f18fa31e407b867103e906261eb8b4d23ba0e2c20783df01420be414382db161503163ac83d7010a0e2c20783df23ba1a643d18e570142031459c82f9190a2f446468141079a0c4c2d191a30dda517c43c912f19461f0c22181530659031687b8141018a31941ba8c70828332141ba8c8c818b0a1c16d88b517b502163ac83d70e2a0314190818907ee460c12b82c72592252c07d89e106de163c0bc8aa7186a31146278cd907da20cca578851010a21ec18b84cb0c7e1f2c90987511d06143c385814104ea1b3a144d38924ca12b212bc4c30eb206243d180c507ee460c60a8c2105f230546108c41188a0fc4331948a84571e8c6108c41083a31120c4c0c50eb206249db8b2283132c8c0c4861b0eb203141c28a8716de0dec3768b4d05f21a2410fc93f21f10796144811b04560a6c14e86151f4204dc7b040c5898603120f1c373101103963d181e4818b1d6406283d72592078c08480fb13c202961c988c12732039405241e383122a1c5af81e303cb2c2c1f991a316de4cc443d41e38d0e362c5fc40c58eb203143d18a8703c6319463a8c5b18f231c445783f118fa4fcc0748d5483c71e8c34c8b4d05f239cc5b7916710f221f44b88853197216c465f40c5950e095c5e28bdb17a22fc41f886890cc60a1c1e68be306e60c4c8b386ed05a621e443d887d04961eac4b887cb0d861b24156855703c607941b380c50c96087a12bca870cd21e8c12b466f84961cc2334cc6518b631c48b386ed10f61f2c3b64257950e095c8d186ed10f61f2c3b687911971095e6468cd513ee3342111c3f303161bc4972935683131d640c4822307ee460c5914189844619a40c48849118906261118669034e06240568cb304ae042407d894b13c2339c2c78179032206346668ce30de2034418983ed0d0e1cd47d7887b15ae47fa334c2230cd203ec4624669950e088c3ac83f716de23143d186ed07da16a439781ff10f605e43e58c6716bd095e0c48c950e82392a111cb3904461e1c441818917d252d45e8868905f252d472642238f0e220c0c4866f296a30f41c480a1034e52d4056858d03121d0433d8669199a088c3768257153e0a040748916918b1bdc66c80328f0f220c0c4878717d20f5c4628bd129822ee2462cbdb05f22ee41c5907506ea2f8a3c3c8830f0e1d641eb83f529822d7c1e6947518691e1e5af8b6f0f0e2d32441c883161522d65f189712571220e5438835861e2dba404c38119591e8e34494b28eb306245be45db87321d6228dc3e1040e23620c4cba703122ce2200c6db269d06260c483031cce2e4c1f391f111021f8c1c1948683130c0c73383fd015a0624200810901f6252c4f0858f07ce146c0c8818d01a23ebc6d385da8cf70f6c90845dba7c2176a28dc30307fa2b345778dab0d35100633d83031cce0f9c5fc91f111021f8c6c784008313399c6db8303290e1f6c8c3851b230e0c0c0c493e119a919ee1818e6707ca20d444087e31b6e)))) (q (q (ReplayFast.packedGroup 6 0xe1c1e9857d0d6605a4594918116820ebca36834d0bf621e2359cb49165222945a046978b5a5642216c0c5085a067473b8b42833b192c0ce869716a11aa657d820d14051a5e5a083870b5a1a5c353c8a10fd51a5e15c845c8ae316740ee419d818a0674216cafb041e2d0a15cc57916910676062819d15f62d445a18597057217242d98825230e22ec5a542b985720bee2d682fa85732d2c15c87db231a348c5a042ad83161dc20cec0c515f62d445a7864b055a22f464c80c50b2e06742d942ad8b5a192c45e82fb169e10b42cb8571055910b64cd842c8cd31a14a3b464b818a29dc52e8afb061e2d0231fcb2906062d3a2b8c8310fc60ae659489b3169d09564bb872c818b031412a8b3f16860fdc8c18b12830b175ca0340c5818a0ae40c288490ae20f5c8ee8b14830b03142ca81850fb22b043998ac2830b130c0c2457196b22d745b1868f0dd615f439642b9818a09545aa418585720614062825516aa273458a42b98572031450245578b222cac5b08d2516c5111635d831e857303145958c0b16b1061606284bd05721c1c1f8818508890ae625e82b90aae2d6225eca790426281215cc2b913e10a162b58284884f0e141a642c987a2109c9a68b9c850b162421b84fa81df03bc25e40c584aa0314164924b0b5a1d0434c82850dee15c48b984358d1e10d22b8c6eb11f50a16142899b0b2a15c2292c2f90a490b26062825524960b22318c80b100646142d746159d9e21fc40585910c29186ea4b8b8e8c2b16bc2a7857913c62e3a2aace210aa90b262ca85ad059201745bd8ecf10fe202c30a9223292e2de230acb7b1d9e21fc40585951702179e2be85ae85932824597829d98162dda062c255053a179c1fb918314e61f642f3859507ee16b430a80c507ee460c58e8e2110fa1ed458882c901d2355459083f723062c74710887f10162c5c428854d0b5d0b261648b248c2b0f4c2d688c68beb2b74a4a8aae8bcf29f43ec85950b5a179c2c6867b05f62dfc32c8d13165d179e2ca8b810afa15c61a18b7e853b0a742b889eb0b2a2a2412f801b0cb221fc9e0880b292e2a0a14ec5950bce0a7450a45e78aae16545ca829d924a0a722d8c37b288515c62b885b100ba29d44f58c0b150116c612683f10b2a2a2ca2d857d0d0915c62ca85711c4221fc405829c8ae328341098b970afa53a45b445578426179a2aac01b17290a762db85af04261c1a062d1d10cea0314acd425584aa2cfc12a8557053a2d642aa8b570af62d8420e8b5c853b130c14e441d8dd610722abc25516b229e410a89508aab53945ab80e9124114962ca86890cc6480212ac29d04aa130c2e48956855b0ff42d682ad1262488c5a442858a720a12287d37b02c605349a8425584aa0a72265c8252aca16ba12ac3fd0b5a1d0412a84cb0dee1a6428786990dee54dc44491728a1f1bac8b9868f0d122e52265c53f05090a3e5208ece84ab0ff42d682550e82208414781990fb254e44768a89083b1a2439644178dd62462147c25507fa16b43a0882107b60f8c1ce84170cb2110c147841c894729fc1c8c57b0b5d0a3e2ca8215051e15e459a835b90462e3a147c21507c6213422283c90d1e2cca12ac2550fb2165454583cb0721095612a80d9051e2a2c54485951a1221e443485550cb238fc539428f87c608542ca89c306b62eaa12ac44304aa547422182150b2a0f8c20287db230e38841474255951629d454082551511110e17a8ca088431644470441d950220fc544432d8b2a0f8c20e82fd10c620fc196441d9676208c5ca4419970e2e0c5b38c7317090e4e5b88ba3173a31cc5ca439195121ecc53f435f98be1062142c28502ca0a140c9809503a90a7614e8a03053a085c1af8901042e0b6c2db435f9652085c1808b47019a2d02156ce7716a10a7614e82ad14090d6e17e8858855b0a7415642b98bce2b0a156c2170bce2d6214ec29d055a0ff402e82b905550ab61568a0085b720948c388ba853b085c14e890107c60b6c2db42fb8b1a19d433d429d853a0bea196c3c916650bee17d82172ab616dc1bc882b16d22d9c59687790d510a7614e832d1c4e085c1ad85790bce2e3a1adc2fb042e0f8c2ca92750792179c599432f807a4bfa196c29d07fa16b491182fb042e0cbc19688310fc6107c203838314e90cbe2bc885915050cb610b879885bf55f416dd48910490a7614e82ad1402017412682b9941a1c1c3478cc0855b1acc503429d87fa16b439e821729d90a3e54089c3172d096637887bd1032315a12ac68b07f5078ea1d89ac82df14e425140d587de5162067c5890d2d02b607b89228117003c00581a4810b0a8c1d883dd081d0186261806107ba1c3c04280cf03ce022c146842102120fe40d98d650f3a0ba46e380d5044218c412a807511ba17d4609855b2ac5022e030816f019e021405681a7011652aa0b7c741169a1a645be87d5174d033e04280cf02de22cc591416f819e021403080ad034e022e59183dd046a0e14493892901aa039418c808a81cb0e1471e83b12305022e045816e819f2c2c05681a7039220d2045d3c10db6249c51882210636022c46e825928dd021603080e5010a0a340f38421036627848fa93a8810b2d7c06780e500c202b40f18b6f17120c4c1f686ed010a1b445fc91f127ba21ec07487cb28ca351a072cb5f019e02b414780e51aaa) (q (ReplayFast.packedGroup 6 0x23041908173021a042c1e983f903ce16b42a488d11e9a37e448688eb05ca0b8497f90a720d600ac7c440ab864205cc9db83d3012e164427f832102e60fe42d680ab091a0dbc93093550ac61ce437b817911824e649ef86db2782199c36b80dd29721af46308607076e1c1c1a885b302a620a43c081bd13d902ae04b84ff0b5a1524242832102e60fe40f681e7058e12349aa8fc70e724f7c7a6874701560a3433a89ca8157015427f939911824a0406e90031f1200b4055877501f11236190817307a64f92164c3b71079025e246832102e60fe404b80fb23061bdc0dbc9110065025e2d68901012e0664508824d120e038c48188211939025e04b81b70499025e30f848d12020c840b986fb021604342c680970d1a0b222c6c53726da1634361428188da11bc14042c98b6e209c4348b2705922c42385c3d307f2104a361c163004d0a06086810b07f2079c14186c305011bee6aa848c8c3f1004246832102e64edc30f46c385c208ec48642b1856214aa346c3d3179d187ea9a8bc88a331c945bd448d891a146430f868d0fb21b2473b8af08d1b130c246462f82120fe491384ad01ff0ba48fa91f30c5e03fa2ecc10907f2079c14683d90bb203646b2879c8c3f0c8407d81728a331234190817301f60352246c32102e60aac2d68199128200a424283f9091a1d0c28c458d899a4eca28cc5a903fe26bc85680330a32428430f851188da118c23790b321323d543b993290df512362d4832102e60fe42d6819903fe079c387858d0cf616b43a090ad121e1442186c085085a03140b9830d091a29ec48f8a80891b29c4186c30d041213fc0cf86f715fe1bac0c0837b20720e14ab8432d8afa2a2a0b9c32d010a10b4062817314e1111e3c28d22865b02140628ed30d1a2bfa15bc5ad244509a62bd8a7e83e315e46194173951209a453d411989fe03562d687410231021604280d5085a03145848173041207c45428ba3003621e443482b7091a2e9438b8b20856f46041d78387082a039459041f196122cdc5d1828705f2111c5c84173885a031406a80850b5a07c40b98387082a1ce4480918107620a8c37b8033123209ac482417382e62c2424682b682e72c240b98485190d05ce385866711121b0c0b941f1818a10b40428b0917462cdc4588b90836f241c08cc821111d021606a842d018a02142428a3b070e16b4a5d8119090a28ec1c3859707a606dc20a840f03e20cb4265c01b230e132a0dbc119090a28ec45e832d0b2e06dc4898b34836f0fbc29241198232121434b8a3a8233121451d838707a622f408c8415081e0f7c0f885950e6a06dc43f880b292e2eda373d4e91659192e57c8b0f160e229457f411995f22c341f88524810b0354216864b02320214373461b84ea281a042c3870b2e16b40428b8b234a21fc40594bb117a525c5c240858d2e1d641c38597117a186c0428b350ffa2cca30dc8bd0aaa21f443f87b51016186c5ca8b9d0af228da30dc3ef0b2e0be4056861a8eb3083402e8a1514020be4143844714191b9e06a81190c9610b434b86e70bbe2e52373c8bd0d86235a08cc64b085a046410487a7234a21fc3448597150203dc31841198c9610b4373857d07de165c62c85b301ee0462373c7590dce03dc5cb81990b2e199c36185b3023320948c389610232469466b47598dce03dc5cb85970eb24f0432c8b331a262e523acc5970d861db2373c59707de07cc3c6887f0aa9192e21680c50c961b9c2618b028dcf01743738b0d0eb22be23b8c01103b51db62d98825230e1552325c42d018a192c3388a468eb32c3c4b58b048c971d640cc864b0cce2be23accb0d0b2a192c9e086591a251cd6347868917f51c9673b8ba4856f0adc5c8470b8fb22b7a373c8bd0c9509d60f08e2110f221f443f87b50f1a09d2361c5790bbe2e3a345c0af004d19c62be8b0e8c972c1c2ca85790d722c12308cabb24e917ee2bc8b06891b15f45d2432d971624bc5ca43098bbe2dda06ac42d018a17ec19680d5041e2c2406a820f161a0354338820f161e2c141e582fd041e16b4246868b12d6548c1848af90c961842338c0d5041e0c3445e8b070af2083c52340d596fe2dec3618b010b5a2e042be8597061a2ddc2d78611104a0e24050918d0ce20352361cb010b2e0c3445e899b06850cb63618ba3085a0cb43618b7b06da2e42364c7d915a91b0e216832d0d861b2436786d39cee2eaa367c2fd06da1b9c5cb46c9885a0abe5c082af16ed1b0e196842d0d861b2436746d18af22e72367cb950d9e03dc5c5857b0f891b3e5ca927b01ee46343e287db0af2107c5ce866716751b26216836d05fa1b245c788bd10b22a02364c57911ad1b0e216832d16ee1e1493d432d818a2c24062842d065a2c045868b05161e164c2be86bb87962112359c59514dd192e32c80d91c7d0cb6062842d0bf61acc196864b05f62fcc41c8bfa8c97192c45e86bb05f60cb6586864b117a0cb435dc93b11ad0cb62c685ad0cf6196419646b3818a10b42fd864b117a2fac4cd88d68c97066432580d90cea38fc5d98b0d05fa2164538464b8d662c048f1864a8d671acc17e82f5178d1ace5f582f91781192e1f192f7080e0e0c54745fb818a543c155805d146a16b4723442d833a2cfa1a6c7a90b69067632580c5033a10b42be8afb069a2d04a36887910d21c5c589434d95f6) (ReplayFast.packedGroup 6 0x8ec1098a4285c74edcab842df8f7a2daa163c73921b10abe925809484b31bac22e85e316d1025604a8a6a84af223488642298316096204ac0950052083c22e8b64812b00a404a8321061a4edcab74095812a07c62cb8668812b0e1c19093a3010900a61908029018a07c404a8671065107c6194857b03e202541908029018a004c7138b02812b095c2be8229012a0c84014819d133e0b8c20f87db231a49ec5cb4257864200a404285910b6620c43f1819d07de316407b8229012a2ccc20f82ae84530c8404a8029010a13fc114857d05e508a61908013070e0f4c0f88029033a0fbc0b4875702f208a4438825684530c84014808506ca067204ac321002607c416f93c10cb21b6c1ed8029033a0fbc0f08169010a13fc04a82c7050e107c17a83c90bd21f6c3e8822906210b7e00981f10b5a0e1c35341f1864200a404280c505be06740f88b0685bf0c84014819d07de0214156c2df0a9a15e41568b6a86cb0fbc3ab8f2b066f062c5034329864200a40428c3303390bce5b98447174902565b2844716f500a604a802921be004a163c447165900a60148b350af21b9a014c029065217ec58682c716020c0c01482f286530cdc1f28329173a564c3ed918728f62daa19bc337058e2de21a2ce1916ed0cee70c8a0c866f15e400994b529d22d92194c5790792165c2d9911f10620c0c3f195a516e10bce2ca83e70c210bbe70c8b96812b02542db42e38afa2cf2163d4b500250a064ef833b1785025641291870129055e45e816927821b6c0e9834f011652e204ad47b162d00a600982e3005200ee4f08191031a04241fc8095014200ea014c01305c627840c8818d07f2538c014838900ff072c4f0810907f204fc01d828900be055a014c01305c627840c8818d1296156c084828107f216b403f80291f5e034407ec3db0e8219ec2c187268053004c17189e10322063408483f9005207740b2803a805301fc1ed82e3002627841fc8109038a4d04014813e80ff004c17183f929c61bdc01989e1032206342ca810902360a040f682c70b5a1cf47aa8fd305de3ebc06892d30a3242b402a8e0d034e071422b9009214200b4280807f27261d6c25780fc85df0a042d6873d215a004c17182810b5a1cf408483f929c61bdc01989e1038a0bbc179869118d90bce1a2833725be04fa177d0930e02430a176c10b021a15c2172cb1706f22c62171c28107f2004ca71829598a20aaa142c30314510a061fc91810025094604b8900848753a453d423b88ba29ea009c013198907e626887f6837b127c27941b9a4323acc31a852e835b00bc11840138986004a0b9d4e916e101ee2e585cd05e5004e03d8013215a14dc410815d812e093203dc15d002616b42008738802716b40098741111e13fc242807a82bb025c483407ba15a115c236846308de428485990991eaa185c018851080270c840b993b7002601ec4ff414383322a1208cd24526c903fe1fc934103f503561808c1680830104a90409789fe314201dccbb265d00ae14a82ee80530edc96f4013864205cc2d680d50212131c015802901aa004c04b84ff064205cc447843709b24dec84c82b3007608ec8324013864205cc015802901aa042c04b84ff111e384421b84d90b12426401d90ad20ca08ec1598013029a13ec1a2833f050103561908173005600a434680970b2213fc1fc81fb01aa223c70882c901fe22dc26181bc81ff0c840b983f923321594708908303f6164427f88c127320b2445b81bd01ba121421b8f251f264264328935925464192064c6430c8a061a02fd22701fe0bb2014c02b012e13fc190817307f216b406481090216043444784d900be07fc813832926f6158c2ad9099056600a40b5900909f6050c08c9093035a05743bf84c70fda1214217411986420cfc01d906480bf00ac04b84ff00be0c840b980c90212042c1ca93df1182424c7aa8013201206e453940c98232032402f80970b220c840b983f9098606f41468c6c837b1f640fc8a890ed606f20fcc7d9134e16d44138869151206f42fa8d1b13aa2ab20dec7d9134e2bb44068ada8233017c015809709fe0c840b983f91fa6420c0fd839527be424c7aa81252519032602f8119012d017e01583210e1605ca015c5ad0e8200ac19093b702e500ae2d6802b064205cc02f8109098d017e2d6874107a61ce401584ed012e13fc190817307f2079c9aa82c9266a22dc02f93c10192504c6a8405f8b5a13b4190817307f2025c27f874126aa0b2445b802b00be131a015c5ad00561d02055cea701561a8435191488157454c352914a80570c840b993b7064205cc2d6802b01560fe40de858926f60acc0b5843d03fe158c1288738837b025c27f85ad0a920c840b980ab021a00ac37b902311a200cc283909b244e4dfc314906b214e428c1b2869481574d54015c32102e602ac08493b7005502ae1e9809709fe0c840b983f90b5a02ac8c185d90e722304164805f0db64f04a5c835108d203e6253813e80bf0c840b983f9012e13fc16488c1230631b49d182890c5e16b42a488d12502426c6ac90a31f8e017c07c82e3214e12d44b640f9a1460fe48c1811b07a60ff416384ad20d647cc3dd82430d4a0d4499090a480570c840b980ab021a07e41e9809709fe0fe42d6840f24b64f7c0d0802b0e72162438786db050a470a015c09709fe))) (q (ReplayFast.packedGroup 6 0x530408782b3058a0a4c1e18261285d043e1fc8167087a13e40e5860e820b01fc15b4101818a0ae462f403b820200ec2618b2d16d21d745b341018076040406580c48203041401d84c300420404014894b13c2163c0bc810f00fe318a087c07f04ae32da082c03b0f7a21fc40585910bcd00ee0108101007604145b6403b821e04142618021020200ec5a08b2d16ce0fc42928b7080772dcc01d8b64821f130c1f3859103120314087857b0d0a516a087cb31021e2d120c4c3e70b2227840bc945b0c921a12082c4c3004204040c483ed00520b8c59b8b87169614945d14101a9ca0414080822505990b8e07d89e116ba0b6e0bc807e859b064c29c857683131ef443c8869059a13fc37b84c300520bd406282e3064e0b6c0c488fc85b7130c16682e3018a13fc37b83d723ba1a6416d8b12864f2e341eb91dd16350b8e1718b7485eb27840bc82f5007601fc5b142f596aa01fe1ba83130c1100ee4f0818d032200ec1eb92c923ba01fa166c4c300520f8437887bd10f621f43e58753064e0314189837106ce0bd459483c70d360b341658b3313122cc217ac7bd11021f8c1fe82f505c715ec17143278de227840bc881b05bf15bc5ab418997022e5c59e8b730dd60dd40c48b2707163a6216dcb250de21a24789888716210ae61938878853b29a4526892114c5078e299868f0d0e292a04acc511421008614e81e3012a2cd450782b910922de41f391e300410ae614e8b99012a0b7c2db429d85720b6c0f18095065a0a74424809505b616542bc85b3104a461c1af8c5f16950cb62bc8a0d0846280a15cc2db07ce0ae216dc5791a3a13ac68e809518a1078e16d81e3012a2cd45a48b6b00a62e64424835b16f10b6e0f180951a3a2dac0298b9883c7078c2bc832c8573031404a83c70b2a15e41bf835683c715e41d189e1031a064468e8595021200ec04a802903c60ae416d8b7b16da122c5c3431194120a76597829d1685025604a86f906220254a9c8b8507b60e4c5cc43dba9ca34740748b4912422e3a1c9c5950b5e0b7e412918705bd0c4604a953906220e8c42482e316da2e1c59b8b4b07da14941c943a38b2a21244f0817909d616bc41288150dd6315a188c0952a720c44196c59508ba2da435c8b4085eb0f345a28b7516ce0bd41b892948623025468e82db16f62e1c59b8b9129260e4a16dc5952a7216bc4128827230e20141c987bd1926106215cc0c51a3a2d745ac8c7316a5025601480950af2549c59a82db0e0e0c4442483d717320bcc30a82b885e7530458f42db8af22d6c2bc8b8f0aa20bcc4cd884905b62e6415c818916d50bce2bc854f07ce2dac1798b9929ca347407485e105710bce2a8831306e20624a1382b902f22782063c6870e5902560638095141e0c445ce8849173216542d78825230e24e45c74259928a285a04ac0951092096427542e38b2231a20abc0cb04bd025606381570556347404a42b7940a085c5aa425f9702085c50b41578b2a16bc41291870dd655842f18b7681f30dd442f40c7818e055c42482db01f21a141af415785b621245a58b4f0dd60952087c2f513b503e62c888e6818f0b6c04ac5950bee03141f3807b11021f8c04a84430c7d02561e391da80f715544858b46805300a404a857b00f603e406385ad03920c84171830c81f31f6453f40c780520c8403d830d012a055c9db80c72a861c1a063c32100f60c340ab93b707a6031c04a857d0a9a152c2d680fb01f20cb45d2885116e503e608489e101f60fe40f393c10db6043c07c850f1d7d055e014807b012a15f40ab832d042a2e020abc2b7018f01ec014809506420c342bc854d0a962a0c109870701f62e644288b6a80f702542bc857d00520c840638707041a01ec0ce80c5161e2c1c9e0865904be2c3203dc029012a031c383820d0af615e42be82f32a1e2c0c5878b07070e4edc03d86db02d2055c1d1834e85e70bcca5a8029012a031c383821707b50bce01483f9012a031c38382172302266a063c029012a15ec19080c72a724b4c17980c5083e548a179d2d32a7222f448d857b296a2dd4a9189e102f21922063c3210802031401480950af215f417980c707b61a5c20fc38713a61faa1edc5ad07b5031e1908085018a067401480950af215342a585fb166a0a1c76786d10dd621ec17c86892426535406342f38b5a0ff410782f2880300a404a94b505b615e42be85ad05e6083c4cd83dba446267a179cb0f24462c1a16dc03b13c204240c8818d03c7034409f40958512078c04a95150051078e26180950fb20a2453e81990fb2108454282db094503f63ec8199084220944139187100a03f43648ad915a20e7c56940fd95024f84544409585e6130c1908095018a0bcc1fc94e31296156c2ca8109051216b407e840103c649dc1ed8b8329a22e2a0f1c41f03c62cc220fc45d18d5100633e86f7167a2e9437580bf13ca2e321edc45d198d078e0f18b3a86cb0f9c194d1f116090c4610b8b7882cb059404e81dc85e70a2401483212a1e03141fc94e3055600a414485910ed20b265b28217140d0abe47c87bc85130c84157830d05e64edc1fa809501f6278437b810907a6451c96481e70b5a0a2439c810f05921bac1888b2485931bdc5d195370621043e16488c10a921b6c9e0810f06a211a46ec84c312dd0c46883914f0d461cb2179c029055e) (q (ReplayFast.packedGroup 6 0x1a1c25b86ab088221aa141d47b15fd06f600c80d7015a06f4141838b0a8a029c0ed817900fe2bfa141c019008e54ca07cca3f017d011e02380d70b5a0b1c02381bd00322ef40658bb0808f006458682f901ae00a417a838b008e028414182790c5648ec00b800b00ea03e2023c0d7015a00640148047085616541a189c4808f02841eb86d7048e003400580471c590be606b83d729820bd600c8af6815b02b459a80ad05e602b4365893316590bce0148b2a85c7479c00d42cd841a2802164c73513cd0b165e58b66854b2c3c1068a1684af2c341068a14847f08fc86382a51f2908fe86a8d0b220107ee0fd8afc845b08fc9d081dc83f70834502410f8ee20772056c0ad01ae16b439c90d903f6165c08741fb815a0064325410f964a349459340ad845a02b45ce86cb12662dc2056c1fb045a035c1eb80ad16d60f342cb81e1062614141798b48815b1b2c499857901ae043c056422d80522d845ad857916a61bb411641fb805200642fd81fb058a2ffc5f086ed04ad0b1649a8afe83f72f745ea86ed03f50ae62cb857b0cd102b65a080ad16d1095e0638bf6845b031c5ac41fb818e2f5a098c145034901560618663060a07ec09a8131045a015446141fb8cba211a0ecc3e12b15074e1f98d0e81f3076c0e9854502e9035e0ec801901ae543c07c40d781ae076400c8b0109862dfc5ba80e907e64f745bb41f387e614220ecc1d901ae095c107859701d20f940f9918d104a1f6c01481fb143626820fdc029287e2d5a0ecc0d701d2006401484c32a1e07ec2cb83e503e646343ed81d9079219cca8c82b786fe28120fdc0190986543c0fd41d9a87e2caa06bc01901ae543c0ec80f981f22c045bf829d822e2dda0ecc01901ae543c07c81fb03b203e48f1867283f72c3458289cf15f1076659d81171665072e1848b428313165c0ec85b481af035c0e5818916fe07142618b74838b15ec1a240d78b5a006406b818903962dfc261952316ee198c36c80bd0389072e0c481ca804307ac010418989860a7412b81fb00522d845c5818914362e52159c69d17550a7612b81fb0986165c014829d16622cac0c48846853b165c4d987e11016211c4e78b8284bf46845c8425780322c340fd83e700322be4181802915fa0f1c20287db230e0ca20fdc20f00322c3401480e70b5a035c58283e723e21bcc44041cb80322c0201dc03b16ee21fc40581ca815b0fbc17c81cb0f6e02b20ecc3e512c9062641887e30f1606220dec0190379072e2c985ae838b3ebca9541bd80522bf20c4cabd16e1039e0738b5482af05d40f4930281cf083c57e403b96ee2dfc8d08b00804316242ba847f019d006601d801901ce008442480e31422241c48188fe8043008400c803b055616a40c9931f01ce055c0e281cb25a61ba42ca80290b6a25644138869165e06f4a6181888397071400c803b0556085c68e8310838b039c010801900760aac0ab92d3005207642d48193263e1ba429c84cd0a5611042ca94e501d2538c68e83df053a1cc443c887d10d21d4c38e8361097e1a3c25c8a4482af008400c803b05560714073c0e700760fdc00c8849120e488412640e7804200ec00c80290556539407381cb0a7213342d481930a5601cc089934f08fe02bc7198f2481cf14e426685a9032614ac1fc80e700e6042c0ab41cb8a7213342d481930a564c7c31981e70e1e494c23e878e838b16a40c9931f03ce14e4266852b0b161c3c28e86330dea177424180b729c906f60de8caf196234f465a41bd842e0c0425887c90af632f20c4cb8104be12c200cc01900761be207cca15140228344e78a088033006407c80210b5a1d042a290ac81f303e400cc019007604140c48b2d16d2302c5a041898076041400c8b2d16e22da4182868707f62dcc087c9dd162d04163838a151986283207cc01900760b2200cc4ff007600840148c51003204141fb80f9021e4d540ff810d0216158c2a28157844a4da2087c019005200ec27f8c51020a0fdc07c810f0b5a00840c68157056646642b1854526d2070c3074157831a06440148e3307ee008427f8167087a055c8cc8189245a133c6f086e1280200f42e5936508e506262a2802082af00340e240f982ae0c4c01484ff18a204142d687390dee164420980f90dde0f145a88bab167a3c8c282410f805200ec27f8c5100320414010810f03124d52087c03b003200a427f8c51020a0fdc2d68021031a043c15991990ac6183c0e581c326a1055e0148556821f00840b38d42820b055c15b401989fe00ec628802103ce00a438780190d7e04141fb83d7021e364c20987211e4a195c774818d037a1ad4ab382c4837b0fdc00681fb1ab9043e014803b09fe314400c86bf020a0f5c1fb8021021e4d540ff810d0216158c2b281bd001e037479287212719043e014803b09fe314400c86bf020a0f5c087831307ee16b40bc860f06de509a0fdc18d032207162b181bd8a8a033a087c0c529822c52082c2b70de2092c3de401989fe00ec62880210b1200a408780c5003204141fb83d703fe1cac2b185450379041651a89db06210066087870f0b12079c0bc810507ee0f5c3958019058a07142b194332aaa46620e2c5891a8607140de40198b1200340b3843d00323572087c3f9021e07ec0c4c10d021608946a1410f87f21c3c0f385ad02f206440c6810507ae) (ReplayFast.packedGroup 6 0x214081857b04d614c49eb4085807601ec261807f0e2a02b42bd826b12ad011e00c803b00f6130c03f8047085a177c1358b8280f701fc00c803b051a47841fa807b01ca0a8c1b7859707e6376c74f88250492211c5b386ed28f60c4c971407f803200ec067808516e20fac376947b10f61f2c3a8807f01c22d84189837506ce2c94124838b0142106a070d181070e0b341d782290fd62e7203fcb7128f621f43a9887b0f961bb41f5828d23c252d4151836f16c22e2c189807f06ce07bc12489870d0626245ca4085810a039c06781030af6038414d8a5281c30fcc5a082c701c1040e01d84c3168a2e0c5b3891f00fe2e1c0bc8b1b071612ea042c0e7085a130c067810305362d6415c8084820710b45ab8b8316ce247c16640e78076033c00c828d054607b42d681032a72039a081c28d05460fd41ea94c1289252d42c582d30cb21c8400185d1123a053c081810701ae0894a7085aa81cf165c1f9845d16d22dac3eb91f081cb006414682a3296a0b7c5a940cf803200ec1fe81a7023608643c9875f019e2c344e68b24819f006401d804700f6130c38a81a702361a6405680cf15fe0b241ba8af700020e2c0508f66819f15ec00c803b139a255c58e892101d24d5409f8191031a0882056c327160501ee1ea82651279011e0238afd23020ebc0728af6807701ec0568b0116fe00ec06781cb00320a3415181c516e9033e4cf8344815b01ec00c879f16862dfc01d826b00362dd443f80e710162ddc4cf840880f702b403d80cf161a0acc03d80cf161a02b401d801907ba06242bd8b8b01b219d48eb8b4f07ca2e544d2927a819f033c03d80190f3e2d3c01d85ad0e7e2e5434c821c819f01ec01d80e7171600643cf8b4f10722e5203dc03b015a01ec0c480cf02be15f42cb83c70d0e0ad41b88b72819f00ec056807b03120f1c00c81fb0af6165c2d69581019d07ee00c828d054615ec2cb8b83051a0a8c1e38687056a0dc45b3415f86122e5a067c863168901ee01d807b019e15f40af80cf0af600ec056807b01ce2c0c0fd85c8819f00ec03d80cf101a0bc45a340cf84be00ec03d8595019e211a12fc03b101a039c5c1407b80320a343cf807b08560a8c338407b80321e7c03d40ad84be00ec05683e50da606765b08019033a2e2c2bd8172833b0f6406c86750cce475c0ce86d113922e5212fc03b015a097c1418597108e209c43489470af60bba141c25f007602b41418b630afa2d6420488310fc615641bc8b5286130f2c2be85970f92207c755428384be00ec05682830d9e10b2178c325172d0a0e01d8019051a259c06c91c7092a165c4068b9716d20f2c1a6425f807602b4141825f04d610b212fc03b015a165c1418847104a461c12f82ada8f62d4a12fc03b07ca16b43a08821055a165c4238825230e15ec00c825f0fce299a141c01905062d5c5b38e13170e22f4178428387ba036433a91d7085a0db45ac8e3f163902b600c8047161a2bf405682cd033a164414186710d762c3a141c0ad033a0bf4166859100320a0c581884710621f8c203830386f22bfa141c0d90cea38fc57b40ad803202b458783cb05061acc5814283851a03648e38af6815b006414682a3085601ee4068b04807701ec05684c32a4615ec01d413f814604fa056c07b041e130ca918b0d0b2a15ec582868527c101ee261807b16ea00643cf861280f7130c00c879f0b2a01ec5ca8b4f0e662e2a03dc0190f3e130c056828300f6251a141c0190f3e0a0c02340ad80321e7c05680cf0b2a0e42070d3dd168d033e2ca80e08043008406742af8de20aba077c59301dd0bee6b3900281cb039445942f98b02138a17ac257174d07661e381d885e7166ca69426983a609a20d9c1e703650b9e190830c859b0c84042414f829e11120cec3210339074e0d387d881af1c3c3fa407b90ce461c03d40ad803216b405680d703a61e0c5ba8b8b0f3e0a0e5a281fb803600643cf87e91689074e00c80e71702083c587879f02bf2d445d58b810b5a057a073d58300310386412918700f634245a140d7808e039a056c0190642011ca9182fb1702083c58740478f3e031200cc0470032074c0708af90b2e0be40568b3d01ae16d4413886924060bca070c1d3015a028c023828316622ccc59d8b3d0cbe038206bc2cd15f102b617a828305ce035c1eb80ad008e074c17c854503f64f5c3768c6e83f7035c2cb804703a60be470c85df18fe31740fd85b485f315ec59842f5850619dc173c04705062ccc02381d3166211dc0148b2b16762cb40f982c783de01fa141c019008e2be20fdc82529820d620e9c0471666011c2618a0103a62cec00c811715f1074e023801915f2130c1664055899e1b82023c0550e2a16b439c804701ae436459286c10e46219a02ac0d70b5a01540dec73921b22c9a02ac055008e06f450a81d3172906f602a80d707ae011c00c802903f60a0c08b8ea303790a0e383833a83f708340fd8a0d079a186cabf8a0280ab035c1eb84c301ae011c02a8b8b172a24bc5a794c11649015602383f301ae028c02a86630a4a03840decb4729822c72070c3f327ba1b6407480e080ab2e0c8d0887d0f6a0b9c5a294c11635011e00c8b0d003202b402389fd060a00a457e8545037a13640d3859505ea029c141887910fa21fc3d687790ea6214c40580550b6a2c0c2a78437160a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e00994cc80c3004c03040238026008a13dc013118909ae0098e7a84d3004c72d42658026355a12fc01314d909660098a5884af004c52f425580262e8210dc013043509460098b0a8487004c50f423d802633aa11dc013150d08be0098a3c8453004c5534221802630aa10ec013177108660098c34842f004c59c421580262e22109c0131735083e0098a12841b004c5914209802628ba0fdc013172507c60098a6483b3004c60241d38a8e076a0e5c5c308e5072639d90ac838b2944004901e837b1504a06419da2b21fcc8af41998e221c4c0c341899622030c58d417382360b120afd075059e3e1a084c3a52749034e0098b6e8197004c5d440198716477c86c83af0762006471e87388033004c42b838b139a006419180131fee004c17f90751d462f8c1ba8bda8033029c4e688570196006408d80d323ee14fc3a340d3a3be0ec41c583d515d2034c23a401982360bd408282ff00321bdc0538f6102462422065d0d907164e9c9788e2a81430284065410580262d32080c01316f903f6117803281ef1b1c38c86a50e1103d60098ba681df004c5af40d981b22f643628bde81b31b1c2f640cb9ebe3f84091899080d301a435f882f0fca453a063d1f111021f8c25940c5802635ca056c013187902960528c4d0d8e30a2052c6c50d9630b2050c12f024e3ce204bc8cf10590216882812f1ed1017687f870521e9011e009827a8053169c456401f85fa03d200dc0131145006666c80138026006c10782150032007c0148a71150a03ec53b804709121f6a023c0130036085400c820f14e2007c0148a8501f629dc04b8a7914f6076417e8a888053007c00c8013003608541fe85ad010a072200fc01900262eb400d40198026006c10b801f00320174063401b8036011c06c80a1014a0fd42be80130b5a0d4c0f380ad097a00a414691e12892272c97881d3047502b619080ef17dd02962be8013014a082407b80cb018a02b2065c0fd01962d0207ec0cb2986219c8c38e2116d103de05282e701df004c109871501ed029653b80fd01490366023801b002616b4a8a81c914fa025c5aa80d9168603ec46d8b7a81b3006c02380130b5a0724a8a809716aa16542be8b7f27a63422023c01b0afa036407794b5008e11745a940f784b22812077c019003603bc00f871500ba040412640ef8afa004c077801f13fa1c5400c805d049a15f40f840ef841a29aa023c01f00321c5402e80470499036600f801b0e2a006402e824d0afa04145bf401b81ee006c5c0811b0026084c54582a500322734593401b802603dc109811b0212006c3a58a8915021a1c1fb801301b201742d4802914f607fc16d84bc81b3165454288ed1982036440e401b823616b400c815f139a006c14694b51259006e00c89cd023601740b9839d120e2c94589801b0d12107443e854f0ea603bc58e41738236006402e859502e62d3c5d1828f171505ce00c89cd023601743a685950dd6132c2e4825482bf046c00c8013041a095c0af86a910ae0a34a5a8aff063a10ac22e415f8026083408d801900ba2c2417f8689003621f442986ab0c7621ec9098013198210ac2fd85e52a6611042a284370ff5042607b811b00262dfca8a801900ba0aac153810599862dda081c435020503de05087071485031e0828a10812f007c06382e680cb0a341ec89d700ca0aea009c0970052004c00f805d0211025e04b85b7104a461c15640978142057c4ad8251012e15a45b88b2d16da0c1407b41098dee08e4084415f82be15e45b583ed0da216dc412918723e22e3a0afc097021216542d98825230e090c0af8b6b173a20cc5c7415f8b2a16cc4129187012e04240b8890102be1b9c0b98159060a3ffa0afca07142a20cc5064143a6da0cc49a7413f90d2251a084c019003e2402081cc970d0e324207ec57d079e1b1c248871a81ef14dc83c40478afa011a073ca0d01ee280a072c6eb2a6d038617f83051811033e14387668143130c0504085803e02140628a79018f02842ec8028810b007c06387150afa0212063c0cf0b2213fc00f8a8914fa23b454080c70d0e479406cc54d10f621fc909863111921432067c0a1003e2a2c1fe8a890b5a1d044ed839d04f902b6050801f0b5a072457e82e7051203642ae40a585ce29e2050c01f0332074c542801f014209a40f840a1803e074c0508a95015a066454c8591153a211c4138825100a461c2bd80ce8143038405280a081c3007c056801303a629e400f81d314fa007c0e988a70285033e1cf8a96815b007c05080cf014a074c53840a5803e06642d680a50e72529407040a593c204240f383f5003e06642d680ad0c1e00a405240e193c204241fa87390c1e512405240cf8142007c2d681c91296163c00f826901fa16ba056c28d0479028600f81d314ee09a41f8819903a610842d78825230e1ae49c88730810b011c545407f8e6a0b245e9407b83260752023c5911a0900ee3758910803f00ec0238b71003e2eac2d68739082a032c1c38b60808f011c00f807b00fe2d045b982e3298501fe03d80cb003e00ec2d681bc80f7007c01d85ad0e72436420a8053870e2c52023c5ad003200ec1ea88d5003f006401d807f008e2dc4376805307da51ec0198ba310f621fc42487cb0f1a2c34645819d01d20c4c1ba83670492351c5a78515003d011e03f807b008e) (ReplayFast.packedGroup 6 0x28c04e813b041a071c0e8836f07221694260829d03fe00a493f83df06be0d64081907c86bf4c9c074807d06be265c099435fa64e03a450a82f506bd0a7614e8af68723028c09d829486ff07ac0f4847a811b038c046429d814604ec4ff8b25053a074409d80a313fe2c94183907886fb1694984845b1c4904ee09d80a306c30d8457b43718b0a119ca77436d88b614ba1b3cb79160e082c507436193fe0d6e1058b188277071c106813b0b4e07fc1fc84c106b627fa1afc5a703fe0fe493f835d83c6440a1adcb1b16261dec58e4359987e28a417f8c1a827704ec99341438236050a198c0190271008629c802085130cc489d41a9851206a21abc3792729051e0a2814684570efc115402d8cb200b2120c3890481031e1f380c684cb1694132427787a609da10bc2170f5d041e1f38106865f09a4a9f4137826e0cba1a9c5210d6d0d3626280fa868b02dc4bf434386fa0ddc61242a190822a8a11bc017046d055615081548043133403b931d031e008219dc20b15d62c0a10ed18107a605a41c383af04390cc68218507229d03f607e9022865b0a341ea83f507850ca63278b7e864f130409e43258caa15d2191c47309821372188c3110a262eba188c0eb01da307a17cc6871455009601282f90d8a16041cb881328a9092e24d9252811b19f41258f8b00e70234039430d987e30e45d988e91875081e96c820714110c2637b806885f707740d18022829305240a680ad83aa02b217ac2fd183a4f7460f426980c209a2179c6eb1421095e12b951685e343b4177c0fb01e90bb607788a7020109a6107826900360b7e757820c84d3083c16f846b04d10b7e16f82e78036083a16fd24b041e09a41278217070e0b9c16f42e9842e0b9e60581fa85c702dc3a742dfa746041216dc3ed0cdd0b4ea108af2859f13349ae42cda2ba454437f915e84f728140618b5684970a044fe422181862e12056c1ab0045004e0b8801300464004056837d0441004e11d801301dd081e10389fc8057120c329802a842f046c10b801908d504661ea941d270e17f408c40198496083c00c820c8497018439c90d90419050e069820f00360b3410783f704d203bc16283ed06260dd4167827b03f6167c398887911021f0c3e780f506d2050c0bc928a828707ec1ba831307da0b4c9ee824b042a1b2c0a18212859f0e6c07a82d310f621f43e587b5059e041417f928903f50b4e41981fa859f09a407783cd02720c4c1f682c506ce092428b8986859b083c134825101a603bc16283f30cd60c4c1ba882d153e040443d80eb0f9604141b383f528ea09241e68e9f02710a9e1538b60859314f40ea42c78202034c0fd83cb11c50b1637680d2857307ec605813884b302e41e140c5818a02b211ec269041d035e1ee828d0d6a053c1c791d101ae0d8a0f2c259047902ee14994eb01760ba48f991f503c904669e6898680bf046402f42b586ba04e2068c9e501a10ace5868ba3298e2dc2156c6c70d962e7a04bcbbb1896025c62a42a78d8e1b2c67d42a58e2a512a151ce3b23410a3e14782a31832310a151c6610cbe303a147cb8b182e199462a41d981f60762144c1b5035e3ff20d4cf3f03523d1a143c6ed16c90a0e43a804d232d09de1c2834884e7285c507816d140d071634081710389099629a889f1ede511a061c0c302710826132820884b303ec00d825884bf0f6415f87cd057503ee07d825f03f64f8443c8869128e0a0a07dc0fb0201097e03080ca81f70184065825f04e603ec12a80d304ee0a0e261821484e704e4030842484bf1c5439c94ab03f604e4082859f12b906c689181b12089051e26e814726f654f212bc38312f506ae6b382fb1e9a06ac811422b877a08aa083c10728b5090e1f385d2848300a44f4809b05d908be2d2853d0d5d08a639c87f8843b09040ee401f87c6007a10dc75f0f26086a10cc6a5222907c6290894d0ae9077e37582f3103247920b6c37b03e104e659981df165e0f9c10b813915f22cec343821913d203a49f9816c84332ca40ef8b2f07ce085c09c8af91676007c59641f18dda0fb436285b11b72176c42e41df842e04e457c84c116622cb442d80e91676300459941bf8b0a19320a8c18f02c2054209cc2170272280459d8b33113a05b62608b308273131410b410790320bca068cb310cc22e32046c1bf178619845fa4073979a2fca01bcb3b13ca2e2a016ca39109e095c117866304bd001e07481e703d607a414180030cb2001c01b8523004e01c4033802d01324ebc0398a39109e11ac121825f231607c2039d3b7275e000c32c85730ac212ac2328a90805b0a0c00380370a4607a40f580270cae000c32c83bd07560af411a816d14b601c40338073000619641de83ab057a478413984a1090a079c01684c108d500b66ce8d0d1bd237c46f9899d1bf600b43119206806f0a0c0f481e7176a041c0468037008a034495f81df0045001e09c800683bf4a1c6ce8d0d03563702003c0030cb20a0c1de83ab04320c2c15e800700de13040ef4219a40a195c22941df83ce11ac114821d03be0862141c3ab07ea103c1418139820e04e401b42838716000c32c81e903d60ef41d580e90a46009c0398283057a4bfc04c8a212a0222ac6a4428387160e1c1b781e903d611ec1d581e707ea25d429f854704a2104c4838221298e086213ec3a71b2d)) (q (ReplayFast.packedGroup 6 0x74c13c804b028a130422c80e314b608d40d281750136227a0a8c0a71e51013e1c5804f12a903861958068809f0e2c127801b009e099c0ed8075001e07740a281a50096038442b823504c605740ba40e18716093c027826703b601d40ee804b18ee01a41958263276e091a027c38b1b09008600d804f0042003c12780e107160544154803282a30e2c6c8841502361bdc2d2894904c6054437e80a70b72074c87d81450a42045402580270c0e17049b3415187161bdc4a4826312a9038600d80210716105439b80e100660cac98a90df25f9038600d80210716105439b804f049e1ba40a880e10716105439b815d0d025434035823518ee16e20aec89f244a25520a8c11b03a103861c584150e6e25240708459113d0386340950d2476029c2dc834704f10086027801b049e054401980e1045e00840ae81cb275a0aa20aec01b045e003c08d838700a61a04052824a81c3054411c81b68043013c070801b0b0a0f540a8824f023605742d281cf099a063c14c840f07620ecc1da8575004208b214cc01b02a2057444f84cd039e161412781c3089e13d20a8c04f26e6006c127811b01c21bdc19585151d9608bc0a8809b243e0a64430838708160294861429981c20f54007811b2302103c0528053049704544c8409b8dee08bc2d28585099a026c4af84c126b90546918899d1845026e37b84cd2172161411785a50aea026c1d783b108160544116824b09320422116c3d526ba4e9c15e80b314b617ca04dc6f70b4a08bc19583d52302103c97e91970506070c0b0944708960a62027c01b049e0fd48c094bf009e103c1d483ab075a026c2c2822d02ba1694266857505c60cac76592fd10c10b8e26685a5113e00842969219068a4d02112c1670b0a0fd42d28949099a15d4112926d016e02ea154d1d3215108b600d804f23c2093c08d84c1014e038c08c41cb8066421c38190a2826f465caa787c08137013c12781370b720fd48c091e1001e046c95381cb01360aa20e5c24f07ea46040ba8145129d055694f8174826f006c1fa94bf23021a04027840f07524784127811b014a04dc9538f8f0982062209bd08f045a41840eb81dd268204dc80281551f1d013e00d83f5297e4604127838b009e1a0405290a8809f072c1ea828d00360fd48c094bf071605743aa8053049e046c02781c305c60dc2027c28d03aa4df49a0804f05da0aea0e5c01b07ea52fc8c0824f0722072c1c98185268e0e6c266889f089e4df21cdc01b297e05721c9d19702b9072e1c8838b00a6006c1fa94bf23021a040e5824f001e046c7a889910256387c9688f8e87230e2c029801b07ea52fc8c0811b03860b8c1b886811ea2264409594291f1d0dc60e1838b00a6006c1fa94bf2302093c0b0816702ba16940e7832b08be4bf4703805113210b8e00d83f5297e093c35f81cb02ba169443a844f288d057608d815c83970e2c00d94bf2302029200dc1cb0035093e007811b0a8e14fc1b882ab049e0b8a1b8c547039700640e580f4836f046c48384150dee0e2c0db433196fe082c58642ed80924ff2171c23d05d90aa6a01860683b307645ba4293960a082c5bb40dd85260a3406e42418712014a113c53d2415046608c8f4d02563e2208cc12f025a3cb2028c585099a511c1718574801f003c028811903cb2dfc17f8b4282330c1c19440d78236265c1ac405180a2003c08d884924961efcad1824d02f2035c08c82f70271046608c81cb860a04e208ccb61044e323a070c0e118460bdc60b40d780a2568c0bc811b0f7e212412683f72496003c4e683d5081e0dbc58982ff16c20aa461b400f801e014607a8305060e0cc40f2400f87f2538c08c8051139a003c1ce40558a8e1614112843909ea015427c400f80a2151c12081190052273404d812f025a00a400789e90216264c2d381e70736072c2c381b301ae17120e5c73b1ed904661fc94e307221bdc01986eb0725035606a8305060e303206ac0d5187d01461b883f929c600a42d380510722478470e91e100a64604260811880a30fe4a5f91810052003c4f4810b0b4e07fca7189930236151c260847b0232038c02881cb245606146654051a3021d1423280510386103c1d4839f82824e249e141cba97e263c3408cca82330a341ea81192892017c0a081cb131e44e21cec11b05290e4626083908737043c796439382360aac48390d912290e462a3812f025a046c07189e9021600a4007847b1e590dc658c835f860e2c921adc35b06be0c1c586435f86b62eca16ac0a700a50a9e260802284470454089806f2b450766581820b14150746375824c839b40dc88e8507224d071e82481af1ed5053e03081d901e902c61e88138812f16942de819c81230c4c1114053841a040c0e681c72b460744029835f012208bc1b8836d0dd2025a048c1d1038e083408181cd070e0d7c02995a30dee0a9c159840b081a16140518a1506fe024404e84c108ce2e2c9be84512486053c23d83c3016223d405a8293018618747bd42b3837e119c2b1937c854f028c50a8387038e568c0e8836f054e1cdc031884f09820b54a24861d05650a9e12682a70d020e4422d91408723203c8ad435f80a6083408181c72b460dbc57b8b1707d6168c4a986ed0e622c8443c822f098221a459394251635014e0298102853b1afc8cb80a482770ec4a0a81088207) (q (ReplayFast.packedGroup 6 0x130401186f700c2039469a40618e1e09343758033036a06bc6dd80611bc904360bf82051b85042e1868a28820b00642d2853500a104064d5938481ff070402340fb89aa358a07bc1eb03d2009a07ac3311429035606a8139050a2852077c53d003103860618b8281bb081c01140db805a19f405f407187a6083c06d80710a82037418c8147069103762a383d3256a0d241a783af0636182c20887370dbd01c606d807101ba1374026843f0c02038206ec34f136a0bea038c0db07a603740a384dd02d2557c3d8834b07720eec107802309ca161450a84670b7a113c2ba80ef00e214a40f88015016e49e491b407180e2067c4c981a081df083c94b86f705e603ae0e3803281bb119c17d40db81b6503410781bd0b0a00d41e980dd0b4a1334357822b08ce0bec0a38d91045a13ba06ec0db23c2083c0de940d142a1a640f180dd00e2119c8db40dd81ba467c01140db841e06f4a068855276e437c34c81e3142a008c06d807101bb06c485340db841e00b40de85a50d5e19f434c81e322a5034e27393fa81a3023c19240cf87a60e148c182352abe10c497440cba7c21a1c8f540c58b860062050c0a1142902d67f787011fd90286505865f142d026611f8138811f09642ba4065851e03e2030caa51bb100de01b80d10271013e1e4813880330064080806500c2032c069809904a20de41f282c700320404027810505fa03d2027c0190202019403080cb0796034c0fd809904a2168428d823b041a013c09c808f01de0064080806500c2032c1e580d303f60de4162912d10f221ec434875101ee03d204cc2ef00cb0064173404f83f60064080804f01de09a406594d101e9013e07a801905ce0064080806101f6032c8de82508033034c00c836f082a0dd407782690e710066032820f013209441fb80c5020a08348c180ef0572083c06280d3003252ac11d88af04aa013c4dd92f10429019604c825107ee053c05a80648133034c067831301de09a406583990b4607b406281050142443443c8869269a084c06d820f01ba03ac04c823b003214e410e40eb81a6031408285a3019e0c4c077910d10fe1e3443d87cb058a0dac24e820d05960b5c1c2821e81bb034c2d180cf062603bc886887f0f1a0b14062810504aa1bdc0c582af29fa0b2c106838521f1036e43f878d10fa1ed41d081ed07d203ac10b82f705b207d2067c1ed018a041405080cf01960184174820e819f168c0f081ed01a6031408283e9058a443443c887b0f960da404c823b003204e405880ce818b036c0628867230e034c89681fa81b70fd406980f5019609a41eb80ef081e0b14189837507da036c0fd91f110f608343e5838b06d208ec0bc818103fe16a412a40db8142032c03083d708d6530410640c5818a0a9409c40c58e2a0fd407a87b9045203ba050c0d30286083c062810505e2094405080ef296a0c3c11d40a181a6050c10780c5020a0bc412883f500c2032c05080b128e903160628143041e018403280ca818b0b7c12880a10272050c1078061019602c4069827503f502d68c1820c8143050c107806101960f5405083f72956103c032832f04190286069801904760c3c128409b8142264204cc0d302fa0942038c19f27320fdc1a685a71ab9019e153823a80cb0b140fd80d301de1b1c2cf82da809f07ec3bd8104808f11bc9f54021829a3b8200dc5851316465a009c01301ae035414680470036169c038401b80360e5400d80470042095c7e0404780360e5400980d701aa006c26080230236011c02783f9021a042c032848725ae011416e88c10a76068a023c047009f013c00940478036019c00980d707f2042c2d384c103fe011c460853b210d011e08d92af01be057a009c01b0e52026405a801b04d6046c11e8013255e057c0578209018a0a3406f831d008d004e08d823d016a031400d826b0026026c0af401384d6121c06d804505f6008c00987f10a6e230205ac11b04120314146801b01ba026405a40dd81fe2a6a05ac01b04d63f040928f4b013711bc843401b8036003c02740998236006c11e838c80e30fe49a0820280cf0a841a182a1185e0dcc613404f89820d6c1af830c8043008461d80ed176500861838c4701da2eea00bc0670036005c1278e1f009e0084096800f02360454902929f248e4b441fa9181297e01c40298415081e075c1d681a50b4a11c423385c10aea53bc290868100d1005e08d800f002e019c0278099022a04441fa80b5073d026608d800f049e006c00b806725a202640278021025a01c4029841509d200fc08a929f248e0fd49d18175081e0eb42c2845b0b7a4a5c2ba86f7120e139c3f2828880e3006c007811b09820454a0183f5297e46044d8867d051e08ca033c021049e1d8c033801b0042013c0968127049e046c1bf8053098201c40718f7a80e3006c20a87370042049c127811b24b23e9404d931480cf11c4010824f0ec5005e010812d024e04bc00d811b00ce005c00a847b1e52130452d4067809e093c007811b00ce01bc0ed8387023201c400592ff14b60f5408a898701ba47cc12291c8809f029c027838b049e043c08c404f809e006c1c58d91004204b4093812f049e003c08d815102ba09bc0ed81dd1a0e01d40a28045256e069442b93b7044a05d20aec00f049e006c010812f024e04b41c5804f02a2364408d80a70b72) (ReplayFast.packedGroup 6 0xf2118c0ef03b607740878009042a057c26e804d00d2218449b8521046207ac0978169048a13bc12a897d01660cac7d28fa3023e27fc12083f528a109068ef89d084630134195843e836f4e8c0a7c1370d32053c00b9102829f043c92581150d32039c7f54137a2ee1a1c3448b46818f053c0b4810d055a031c1c391b708ce0a0c123924b11c9031e0878169029e031c8db82310e761b6c46640c785520aac14a86eb0dee043486f836f048204dc07180d51f423d840948a15027228240638a0c826f437c0b4810d029e0ab41548295055e1bdc36a8137036e1cec9e086db11ba13e421c844f08ca00a434c949d0c7104de0d2813728421b6c19f825e855f06441b042ad815a0b540eb42a9825e084c45e873a854f2c141028a0c854b0aac107824c81b7044406d42a3802e499a13cc2f304f10a8650b80c3171900261d68008853b043c4fe4299821e27fa03dc0ef00f505fe0c489fe82ab500c0aa417d82fe05f20fdc19f03f6068214bc1fd03fe0fe498b4289840a49bc55f8b02850b2d8c0ac8b9e850704bc0b184508467504492f8387046509e60f18a5122e109d69c289ab29ce018a137c2ad16b61b145b1426b84d609bc1ea810f07ea001c14693d504ea09e49c3941c84f30a341fa93a3270e272a13ac007021e0fd4137828d27aa18943228199065a4a7c8f091f51d8509be1ea826b021e48341469403057615744329263130d09ae087811484d3081458442578b3e495a10cc12d03ad05f6542817d16d9060610c818122d21a8c8874219a2c606060c0869f043106068b286a1221105de02c817682fb06040be8b0882ff06040bf8afe8007000c6c8838b051d081e17e8a2282770e9409d40c1840e0302119d1b72a1908b6050868701e906e605180a713fd06d64e0822c81430a4c5064039814e00e203cc0a10662095c0ec403981de116c23881b9227603bc233913701de014c23381c1223a064c05180ff2136405c11990e90c3200e403c90d301de1c0c3829143228a45043069323243e06d41b04039807217bc3cd924d0fde20ec9b7864109be1c0c8a09143228a4c8c97c913d0d3e44fa119c0ef00a644749bb867e837303bc22d8471227603bc119845b08ce03fc02981b9223a08b4269852f23de44fc1348c370e0a1a7c8a09323227909a61aa903e837303bc0dc40ff82be03bc26680ff0455099687a90e31861098e0af82b084b30a3c0c48f9a84af197c19d8b8081cf039c4fe4255a9e60a5a05ac0b51fcd094607787210cfa0c2c122c15f0489093e1f38c070f122ff2125c605243d091e266822a848b04bc167423f8546283211ec9ab014e4e1211dc52700d108060e7820103d103ee1298308803303ec00c423985920062119c37d0031025e04b801884630acc00c405580aa0062117d297003108b66b1801884574df400c405180a2006209bc1370031088e1118018844f089c00c401b80360062114c323003108963e08018843f0a0c00c421d84ca006210bc7bf003108561178018837f06fc00c4213a88a0062014c0290031007e00f8018841f1abc00c420d8b3200620e7c1cf0031082644f8018840710a400c41fb932600620fac9e9003107a643a801883c3465c00c41d3ab460062031c06300310746acc8018838f52fc00c41bd90b600620dbc843003106d64278018836342e400c418ba64e00620bdd3090031057e2d2801882bb16ec00c41518a6a00620a7c5430031051e2a08018828714ec00c412f8b0a0062096c5470031049e2d3801882231cdc00c410f898a0062086c4c1003103262e280188113170400c40838b7e0062030c5bd003101662c38018806b1ddc00c400980c21c4c3888009006a032422c85670ada3b2c294803b1dd500d600c870f0ace157c2e2873b098a130401a805900fa11cc041838b13fe005c6f78123025235e41768d4a810726dc31b405980321c3c2b3855f0b8a1cec26280591a42119c76d862101121c3c98a832b248605a497e405985aa0e2c68a803d802e27fa01ac0190ace157c2e2845b089e00f401a8d20807b076c22680891db500d600c870f0e76159c2b68387071605ec90c80350a5a070c46f829d1dcd00d601d810f1d723bfc44b8e551cfa136402c939a805f5004437400980c2002400c85670abe1e942e240098032159c2b6855f00c2171401784670012130426280350e1e0eec01e93f901060d4492182531dbe25e401b4083868213cc962403d870a1cea017c0611a42006403084c1004600246fc803d1b620c8444d81bb005e3a2c1a08ee70bf2043476d82310f2a1e6c92691b50ec220ec0418e4511221bfc775408380b2186427880830c820bfc734410d803215b426284c1006a1c4c1df87110abe1c3c0648465117213cc76f850305760a3a004c019078215b42b3855f00c2130401184c5006a0efc3878009007a36c4169817126ba0b0c3878110807b37e40da8d20801300640048061098200d41df812712f20aec00c870f0ada159c2af85c5098233c422d8023098a0efc1da9421064e00f42e39279025a241c75f810d00fe3b8a096c5eb0a55049e387867d022300dc76f40098032018426284c10abe15b408888df1b6213dc0044111806a0efc1e085670abe1c3c2b682d302e24d741618a391dbd043e3878681014a00ec78e40db85e6036a030c0190a8e14ec2378541098a)))) (q (q (ReplayFast.packedGroup 6 0x5fc1ea813b081d00ee01280c70006029c00180a300a610540888fa3277a1df415f806a804b009400b8f98804b001400180a300a610544838111004a4e9c11e80fa804b0a8411080b1004a154c0a981790431000e0878003007a1b9400286f713fe005c01d9106807b001437b808100ca083c0228003001200f40f381d3037a0fdc0c8818d00ea096c6b5826100520b840c2804d0786077420682cc80eb0e2c4e68182807b0204002803d071616e403a81da81030e1c0db403d80ca0014913810f054a043437b80810112021403a803d0fa501d603a8130810b01941078045000a07540458075282606942e58185029a0a2a040c00300ca083c0df868105990196002810f00c201941c3838b06de1bdc093803b0102005c88d4081942a284450c8a27144a0be4048406580c21052022c00308e6001491386e5008a044408786f700ca0fd402f828d021a038c33e808f01b50196002800308e6489c372810f007600f437b8699026e444a022c0050006043c23984150716043437b804507ea1a6409b803b22e5011600286f7038e104c1d483d500be038c33e86990302285420b8b8b002e030c7d0402d8bba390a001c0050006043c2b1820f049a00b41c586f704660434232814900ca135c27c804513fd01962e793aa805b04340ed80050006077414f810f0ac6083c126802d07aa478420786f707ee011404080e7016900b60ed80050006077414f810f0ac6083c33e8065005a021407c40658006043c00281dd0ac6083c12686f7008900ae05d802a8033045434c80190c0d000e0428005014a000c1c58645021e07740ed8d91120e051408686430332011406d89cd034a0224030801514b615d4a6c93a6808b005c37580331ec204a40918fa11fc600be02292d68007043404280a50112021405280650c8e175404d91810bae04440308233021e00240178002813700141d983b508160fdc0ee81db028a06940448061021a56ba032c085014a044411985cd0c02180c2fe810f00120224030810d09e60194205955f0135019627991810007000c2ba897d00c9000e1858002814b105408783870716119408680b90bfe180c2fe81d10136104c05283a90282097204dc063271200141fa876f013502e620a838b27124f3405283f5026e4562052c41507164e240868465000a043c1c381c7082608cc08083a907aa0744175809b81c609e4047c01704b1021600286f6803304dc41b4005803208540778005025e031c266845908ca00bc01a86b103d10016087801908e200141c3838b010a043413a87a1042a2124052806504d64b5c147808e810b0064002838b070e1e8423882151092500c032c0a5013627fa002c01908e2043410a80ef03ba00141198101010a189c032804501f24e9c01b4065803203bc0428627042a0434002810108e208cc032801901de11c40ee81db031e033a042c01908e203bc0ee81db031e021405c80cfa3c2053c0ba40b98032001432385cf01de11c410a810d020208cc37a8064810b006400280ef08e208540868101046607740b28045010a00dc052808f82fe3eb2042c101274d0016077801908e2076c0c7819503ba043410a80050cfa033c8f08175256e2982002c0ef003211c40ed818f03ba043410a80850032191408680ef08e2076c10a800506a6134c36f803701f1001610a801901de116401a864308e207740ed818f021a00240af86f5000a1774241800d02ea4edc0a74005806e00142ba8089082902160679417274d01ae071867d051e27fc0c48fa6803301ac02980ef00320a8c0dc401980d6014c10a808f00721104077808503ae006401f81b702e9021610a806b011e014c20a93150112364407780a3001221240af8195031e14842ba81b908f6491c00b80b3010a41e2047c039088203bc0af812f018e1334270822f0382234a042cfa5023e3e8a029c38b00a501ae047821500d60e1c04280170172046c7af868125f6113c104411b81de08540358387010a005c05c8155021a19b408d80090252113c0b0868101360bb47cf416182be04bc26681b1043a103420580d082ab41fc34092fb099a113c01a40b98d7e0434336806b070e021410a80b9081a102c137800901de057c0f0816109de070c9e489bc817306c41374085810a023e035838b05310216077810f010a01ac0478239042a11cc1c38201285621240aa809a811f01ac0778473070e0214100821504dd0216035838b01de0e1c10a81c3048e0a6400b8681014a021483f406b821a02e4077806b018e07741148473281a557c04787b0817303bc087806b0892076c293819503ba21240348347017227fc57b8b1d162e2c6c59280ed180101ae03580ef03b6077410a8681028a05d4026823b08e501ae086806a81734edc91d827e811f03bc0ee81db032a16741e98009011e0434118408f83d6057c239851f0a4e02240348339011d01ae07781db03ba08c4239852700d20ce428f8195021e002410a815f025e05a40d8825102ce05bc0c281eb04aa15d44be80b30482023c1ea80b929ae02ec03540b9836203bc0ed819502de08c4239852700d200240af812f03d6147c120810f04a209542ba897d24b202e44249341062227fa120c0ef03b606540b7815f001208c4239851f025e07ac2ba80b9016606c4087852700d209440ee8169074a54ec93382c12846) (q (ReplayFast.packedGroup 6 0x28140638367140e023c2bf837906d60da4249848f0c460c5c18a865b0521002e0878a07011e206a000c10f13fa004c087801f01be04b4086801105aa00040fe802f0159000608783fd003e037c008838f05aa04b4086942114b6038c0c980e50dee00040fb92d7010a02bc00b828d00be11cc21d826d05d6498c8fa836307ba1ceca00800b14a245d200bc013021e00040fb8dae8003064c37b805101ca007c06f801105aa069c0fa810f0d32078c7b9821b00010046087810d002e033c00880e50dee07d434c81e3225d007e087810d142a031c14e8029002e033c0bc8a11002207d40838b6b003e2922008c011027a02d2014c10f053a0e2408680e307b2031c1b782d50026043c1fe8a15013600a404588171a3a28ac0bc81df142100a602483e7115200a404a4049821e285442e918727c22832014c10d0182012401480d6812b043c09683e7021a282c50a80950c7611cc51382f9088228ac376847704ad02560878a1501962954376870c80a301440878a1513fa281c04a801f1a3a280a028c10f021a038c02880d3821e281c1bc83e5011e168c416824310f60e643e583692a1605e412489ff000a39fa028c10f140e043c028866b14090146087829907ce034c4fe80510129037e08782b681a7043c15b810f01a604345058a1508061f7409f8a1681bb043c06f810d00460ff406e89fd061e281a06fc10f01b7043450a8a0b01b60f9c0fa88991419036e0878a15140e007c50140d7821e2854526801f14ad0356a498a0c81a7043c4c640cf8326005a00ac151002900f608782f30079015614480228017002c02a40c382a20912060c059095102fe096951a8177051c0fc40b980b211e205bc00503a902d609681dc8167000c5ba40b182a2091a052c151045d005e0968016812f0fcc08783e7143901d62cf8687113a1deca208b0100ea2d0a038c6870cbe2004090948d072e49ca030cb770ea621f414391e480bb004c097802d09ce3c2a018c321000605c4340805d050a09bc018405d80ba2e14190826f079e2e7438f886d0ea216c45b5405d8d9a05641908681000605c4018d019018a407a009c10f014a018450a80310026000c093805d00e101860878031024e004c02d8003054e49bc343806080e31bac0ae809680c305740308071014b043c018815f0026016c0938269142101de072803c80e3057c375819c8063057403090ac8027043c01881270026057c09682ab161a2c143758687012d004e087815f0556004c0388e13140d01c608780710026045c0af82ab1c262da2038cb95021e004c0af88950555005e00281da8027043c09380a1045a004c10580ed07e64fcc0868b748027043c0af812701ea0aac00b8013047d005e08781ef02be00c40938a090556005c0638a050e92281a018c15d021e018409380c12159009e8568031035e3db200ac12f018e057c2668009014a02c40388575021a009c00a81f100ed009e0a29237004e02dc0de40718162029406381e71302506408782090656043496a807103d211cc9a38643268901c608780b300e20b4468f40b3821e02ca058c10f02be06c4266824703c202c408682fb01670e1433689fe816300241e9812f0aea125c17d840b066a0342052c16b0872091a03dc1cf045e18cc227934703d10146087815f0e1e04b40f381931a3a539403d82971cea0142051c3d3084d02760878a0f04222de204dc10f141d00f601e805b000605f201ec10f0006067c37b903300b6043404e904d0136285435286a3007a02fc829811119e1026e001819f0dee40cc086809b1e8a11bc824409b821e026a04ec47108da03aa04dc12502563eec4658f7e809b013457e4091a48e15d2047c10f26e9010e087812f099a010a045c0d7021e28541038358810b01243454081813e024c013407b821e057c02c870f0326029c113807b29ca0a5c40b838902ae53fc26d407581d207d2035c477096d0196093829680b7000c033403d821a00c6825812d0046409c2378f47037640ec22b904100b6118c81e80310352051c032904f021e05c42818321067a3e048148129255a00f2032c46d209501762858687054d014e268822a809b05645384017821e000c00b4007800e0cb47618d6a807b17c40d6403ba06206bc83c401781ea0d9c0ef80a080270cdc4fe4005821a00f40878003014e001406a8044800b004c01e810f0076029c04e847105aa075c430916f03960dfc002801700064cec15f40178d62034c00180df01661cec387805900c215d2009c03d0006043c01d80a708e20b540eb886109ba45bc00b800500fa03fc129810b13fe004c02282bf017a04d43bc87df05ca101a022c0e302fe3e1201ec003002e043c0538360807703140024017821e043400b812724fe205c0538d4f000611c416a818b027a03a44b981ff000a2c9401d82f506b100ee0968f9900ba00f401d835c807b04b4132403b8186042409b87212221005e00280030e75001600280170073049c40b4017821e005a012c3dd027100160878005002f029c09690ad00060d82002c12702f6029c0018103000a0aac041845b0dee000c07e81cd0fa60ffc1ac400581de00e410984410991000e09680030372043401280050006028c0298415120e508409e81bd0dee005c47287d308c2499a012c003013a000c0518053014e009406384710076) (ReplayFast.packedGroup 6 0x18c0d3803e8043000c000802100362c1c00e8063034e050c01a803f81b2013480c4035800200741e9814300c600cc765803f00820c6c37a91ef021a00d201fcecb0036069c0658ee10286024403682630c5a0434000801d00c600cc01ac9ab01550086001801b034e000400e806301b600fc07f80f900da01dc0a1852f021a098c07d81b51d9626ac03f80ab01c63faa00ec1a70092050c00e801300424c54024814300a1007600180350092050c01086b1003600040d3805300b21b74030801d02c60c6405d80bd023a19f40274061899a04bc049809f01ee020403081870332043a030c4490336029202cc02100a6487c024824b13721734a868693028602ac01940538006000401a83d30092050c010801b022202e4346807f22b100d60d380490286000401080350026133404f846704561b8c023405181ba0002027c0fd00e63e9a024c6f7004100d6a7380488043006c000807702860db400d8143034e008422d803480931a049f683d7022205da019c003161a006e00081d300660c840d3804f013e1b8c10b810d0062051c00d84670091013e0868001042e00cc0d381d301b60c84018801b018d00ce086800107ee00cc02791830002074c0d381470026031a027cb15006600040e981a7028e027c23386e3016201260298ebe806700cc00083f7013e460c0198001037a04f41fb803907aa103c5ad8b5304e200041ea938d03a60aec076819725ea03aa01cc001042e1a0433e88bf021209bc7d64033800206f409e81a703a603e41fb80b5019200cc46081430071010e0008217006d00e600082170cfa0262019c00d000206f458a855d0235006e058801b08aa0822016c02d12f900060198059021a010c0738001009200e42cd807516e100e6086804301ce00e40004043821a00cc0308147034e00040248383008601f4009809f009e01444a0811280a3030407484070fb61f1c8c383e700a22e545b486ed22ce1cbc5a38683111606ca028d3e1019a2dc2027c139009e023c20387df0ef201e4080835701c1010e0868001021a00cc030870f03ce04bc266806b028e069c0248051130a4f040ad84a5008501860018095160100e6024803880b31cec0814039805e1e5a019c10d0066012400040338066022c0a181c880670434019800196ea2dfc5bb8061000100ce04a8049021a027404581e70e1e01645b886ed006602bc08989410072003408340af819a2e5204ec383009200bc09187db230e5214073814320f10256001838300922c3409187db230e000c1b28b0c8117039c07286f70066012404e92f516c901460938f54800701440018095022a022c1f993dd00ce043405940518006045402880ae8007025408a808b03da2a24001810b0255025604a81150252022c095cedd16e104a604a80af0229049e0628f4c822b049c5408003022a2ddc5ca83e50b462da41bc86ed2996048a08ac1ed0229049e04a830f16d1047611a8276822f03d40354113822e00bc089410f890201aa03ac377295e1bc41cc8242800301d40004043823a0002009c01300850116087804480330004087801880cb043c0324125821e08b202ac0550001048e914800081c303840004121821e0b4a08cc1190001011e0098046823f043c1b0400f801e000208dc10f0445045e0f28000822b0a4c000411386520002068c01301a10236087808c82170cc40004109821e09ea083c01303e1040e00981be820305cc00040ff821e13f207ec281000103ee0098cc881f3043c9574057821e015a07ac66d000103ce08785ea81e3043ca1040ef821e39d2076c013128503ae087890681cf043c15540e38c3a000206fc10f0a050376009820e810f043c04340db821e13a206bc6ad00010356303800081a7043ca3940cb821e4fe2064c10f25cd031e08793de818304cc00040bd821e52c205ac0131e0d02be08b8000815b004c44940a9821e004c6d740a1821e004c6ae409b8026470a04bc10f25ad025610280008123043c054408f86020002045c0ed0001021608780e280f304d40004071821e044a035c0130ae9017e091800080a3082c00040498422000201ec305000100be183800080530bfc000401f8026032200bc10f002648140484011821e00040ec807901ea028444e8011049e2f9c5f68beb17ca004600086870b3e11dc0388806801700047ac81291f31000608780010016044450b810f000228342cf8017011e004407481bd01ce4edc4ff4017821e00040868a0d0b3e000c0118a0507021b1ca1b8a068017004c087810d0002000c0118017041e002c503837b003e00a4894915d070a1b1451940298026043c0df8a0e803f004c0878001002e083c0df8a070dda4c548af4017802606fc00b400b8026043c0df800b0001005e0878143021a00040018023007a074c10b817904e50046087810d14162854343863c8003043c0008a088017000c0e2400181ba043c06d810f142a0434505800101aa04e2000c10f07fa004400580970002281c0478017140a48241b04017821e28540868a0b13fa20b443d87cb103607bc9ee8a0c8023043c4fe8011140a19ac5034011821e034c4fe400b821e28540868a0b13fa280c14d8a0c8003043c1fe8051000222141f281ed021a02f450a8a0b014211dc2d0822d27c207cc43c887b10fa07bc07880f30ffe1f2c3a9806b0016))) (q (ReplayFast.packedGroup 5 0x347400140198022000c0678000802f004400094e30005005600880010326000a009c01100025394001401181ca1bdc0069107001f00040078002801b04b4000400783ce000e00180070dda2bfa000c00100cd001e0008003000e0034009810d0046042c58183e7005e0044582812529264f74a468025023e017c32c820d014e3d8497c8f5c8027001c0018b00801b000c0038b010006003400986871609004e0018b0c801b000c0068b0d00060c0c091400d87ce35a43ed400780b60006000800d03a6069c1fb80b5000e050c0d0814b029a4e640a3821703ce00240628083021a00c407880a101a251241e98038801b001c000814300ed001e000800d034e001c00981ab021a03cc0cf817901ba03d40048015002e035406986790659005e00180f50026069c02a8aff161e035c0b680c3160d00560018001001a069c00380130356043407980dd003a0232003c10d0002037400a8031000e0f4c1ea80850071001e004800101ba003400981ab002e001c00c801d0086429200cc001037a079c0d382c100ae0edc04340078002005c1fb8413011200240de81e701ba004c00681ab0346069c33e8765135633c4252809b000e021c1db827d06660c7a003c007130d005e004800107ee06f40f380dd002600340d18085015203c419680570eca26ac6788ec310ed005600081bd03ce0374009800d0356068c097801f0012103400a8017044a00b40354017825e00041fb81a70ad613340564015801204bc00083f7016a079c00981a7002a23040569399273e2432006c017001a004c0d380210286043400c80df023221cc00d40198286004c000801500f5005e0d381710042043400484cd025e045c01081a702e20024266812f046e00340008013021a048400b801907ea00aa010c001001a01da00dc03b00263d62006c001003604440d381e7037a074c0378145004205c4371810d001a002402e8071043e07ea010c00103a6069c0a281bd00de068400081d3037a01bc101801b0026069c00a810d2502003402580710aba0004088867d056a007633e8013006e035a00dc01b034e040c0b8401b8206006c00e8001034e2a9492d81d300ed007600083d3203a01dc00dc1030036069c552800107a64e3491b401b821a050c01380138026006c0248021013e069c9409559008d006e00180490286006c01080130126000400e81a7006a00cc0518385069e32241d7831b247208d42198267134601a401e802923de0bac5df4021803a000400d846703d201da009c0010036069c0108147002601da010c1a70196000400d802100ee3b840a1836c8043008402440358006000400d8b07003a) (q (ReplayFast.packedGroup 2 0x4086800f008a002400f8017000e0aea000c00300020e2400c4007800600040028015017d000e00e801b0006001c0ba40098006004c0868096800f006c0098009002a004400380030209005e1d88016803f0e9400b401d802a000400680b6800700540328002800b005400280008037004c07780110002) (ReplayFast.packedGroup 0 0x800d0012003c002800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36873 : (runProg 6 (evenMask 217) (s36873,get4 s36873 0) p36873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7191 u80 80),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R (R Z4753 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1628 u64 64),Z5296,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),(R Z6332 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3886,(R (R Z7432 u80 80) u88 88),(R Z163 u36 36)⟩,⟨(R Z1040 u88 88),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5499 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2786 u120 120),(R (R Z6492 u64 64) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z328,(R (R Z4164 u14 14) u78 78),(R (R Z7668 u44 44) u88 88),Z328⟩,⟨Z1215,(R (R Z5062 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2203,Z5954,Z2203,Z2203⟩,⟨(R u60 Z3056 60),(R Z6672 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z522,Z4346,Z522,Z522⟩,⟨(R u60 Z1429 60),(R (R Z5146 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2335 45),Z6134,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3434,(R Z6931 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R Z7296 u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4784 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5335 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6374 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z184,Z4008,(R (R Z7460 u64 64) u80 80),Z184⟩,⟨Z1107,(R (R Z4940 u20 20) u91 91),Z1107,Z1107⟩,⟨(R u104 Z1963 104),(R (R Z5562 u103 103) u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2844,Z6536,Z2844,Z2844⟩⟩,⟨⟨Z356,Z4196,(R Z7713 u44 44),Z356⟩,⟨Z1307,(R (R (R Z5082 u14 14) u20 20) u78 78),Z1307,Z1307⟩,⟨Z2231,(R Z6004 u44 44),Z2231,Z2231⟩,⟨Z3195,(R Z6708 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z562 u91 91),(R Z4438 u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1477 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),Z6184,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3500,(R Z6980 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R Z7369 u64 64),(R u65 Z64 65)⟩,⟨Z931,Z4811,Z931,Z931⟩,⟨Z1765,(R Z5385 u20 20),Z1765,Z1765⟩,⟨(R (R Z2651 u20 20) u36 36),Z6416,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z257,Z4062,(R Z7486 u80 80),Z257⟩,⟨(R Z1145 u88 88),Z4982,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5638,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u60 Z2949 60),(R Z6576 u44 44),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z406,(R Z4240 u120 120),(R Z7779 u44 44),Z406⟩,⟨Z1349,(R (R (R Z5103 u14 14) u78 78) u91 91),Z1349,Z1349⟩,⟨(R u100 Z2279 100),(R Z6042 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6768,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z593,(R Z4522 u103 103),Z593,Z593⟩,⟨(R u93 Z1498 93),Z5211,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 Z2475 104),(R Z6234 u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3550,(R Z7071 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R Z7408 u80 80),(R u1 Z102 1)⟩,⟨(R Z986 u91 91),(R Z4872 u120 120),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u100 Z1854 100),Z5434,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2749,(R Z6456 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z296,(R (R Z4138 u14 14) u78 78),(R Z7567 u88 88),Z296⟩,⟨Z1186,Z5024,Z1186,Z1186⟩,⟨(R Z2157 u44 44),(R Z5726 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2994 u124 124),(R Z6638 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z489,(R Z4292 u20 20),Z7835,Z489⟩,⟨Z1377,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1377,Z1377⟩,⟨(R u109 Z2317 109),Z6090,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z6827 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4636 u103 103) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5251 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,(R Z7115 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R (R Z7201 u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z784,(R (R Z4757 u14 14) u78 78),Z784,Z784⟩,⟨(R Z1632 u64 64),(R Z5313 u20 20),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2555 113),(R Z6340 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z3980 u14 14) u78 78),(R Z7438 u80 80),(R (R Z167 u20 20) u36 36)⟩,⟨(R u29 Z1050 29),(R (R (R Z4917 u14 14) u78 78) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1942,(R (R Z5524 u91 91) u103 103),Z1942,Z1942⟩,⟨(R u63 Z2796 63),Z6500,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z334,(R (R Z4170 u14 14) u78 78),(R (R Z7677 u64 64) u88 88),Z334⟩,⟨(R Z1222 u20 20),(R (R Z5067 u14 14) u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2210 u44 44),Z5962,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6680,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨Z1453,(R (R Z5160 u14 14) u78 78),Z1453,Z1453⟩,⟨(R u109 Z2360 109),Z6148,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R (R Z6939 u44 44) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7319 u64 64),Z35⟩,⟨Z883,(R Z4788 u20 20),Z883,Z883⟩,⟨Z1712,(R Z5345 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6384,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z188,Z4028,(R (R Z7471 u44 44) u80 80),Z188⟩,⟨Z1117,Z4952,Z1117,Z1117⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨(R (R Z2864 u40 40) u64 64),Z6548,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z364,(R Z4208 u91 91),(R (R Z7717 u44 44) u64 64),Z364⟩,⟨Z1323,(R (R Z5088 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨Z3208,Z6713,Z3208,Z3208⟩⟩,⟨⟨Z566,Z4450,Z566,Z566⟩,⟨(R u93 Z1486 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),Z6196,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,(R Z7019 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R Z7381 u44 44),(R u65 Z68 65)⟩,⟨Z936,Z4819,Z936,Z936⟩,⟨(R u100 Z1799 100),(R Z5398 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u14 14),Z4099,(R Z7509 u88 88),(R Z269 u14 14)⟩,⟨Z1149,(R Z4993 u91 91),Z1149,Z1149⟩,⟨Z2083,(R (R Z5655 u91 91) u103 103),Z2083,Z2083⟩,⟨(R u60 Z2961 60),Z6584,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4254 u20 20),(R Z7818 u44 44),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5108 u14 14) u78 78),Z1354,Z1354⟩,⟨(R Z2291 u124 124),(R Z6054 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3319,(R (R Z6781 u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z600,(R Z4538 u120 120),Z600,Z600⟩,⟨(R u29 Z1502 29),Z5220,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6244,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R Z7076 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R Z7412 u80 80),(R u65 Z116 65)⟩,⟨Z1019,(R Z4881 u103 103),Z1019,Z1019⟩,⟨(R u100 Z1858 100),Z5441,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2768,(R (R Z6468 u44 44) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z300,(R (R (R Z4144 u14 14) u78 78) u91 91),(R Z7598 u44 44),Z300⟩,⟨(R Z1195 u88 88),(R Z5031 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2176,(R Z5739 u120 120),Z2176,Z2176⟩,⟨Z2999,(R Z6646 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z501,(R Z4306 u20 20),(R Z7845 u64 64),Z501⟩,⟨Z1383,(R (R (R (R Z5130 u14 14) u78 78) u91 91) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2321 109),(R Z6098 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3368,(R Z6866 u44 44),Z3368,Z3368⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4716 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5263,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z6298 u80 80),Z2522,Z2522⟩,⟨Z3633,(R Z7152 u44 44),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R (R Z7237 u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z794,(R (R Z4762 u14 14) u78 78),Z794,Z794⟩,⟨(R Z1655 u80 80),(R (R Z5319 u20 20) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R (R Z6348 u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u100 Z176 100),Z3992,(R Z7442 u80 80),(R u100 Z176 100)⟩,⟨(R u93 Z1077 93),Z4923,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u40 40),(R Z5534 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2810,Z6516,Z2810,Z2810⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4175 u14 14) u78 78) u120 120),(R Z7682 u88 88),(R Z348 u103 103)⟩,⟨Z1254,(R (R (R Z5073 u14 14) u20 20) u78 78),Z1254,Z1254⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6692,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z543,(R Z4390 u103 103),Z543,Z543⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5166 u14 14) u78 78) u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2383 45),Z6158,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3469,(R Z6944 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R (R Z7336 u44 44) u88 88),(R u1 Z39 1)⟩,⟨(R Z907 u20 20),(R (R Z4795 u20 20) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1735 u36 36),(R (R Z5354 u20 20) u91 91),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4042,(R Z7477 u80 80),(R u65 Z226 65)⟩,⟨Z1127,Z4960,Z1127,Z1127⟩,⟨Z1994,(R Z5600 u103 103),Z1994,Z1994⟩,⟨(R u113 Z2921 113),Z6556,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z377 u40 40),Z4220,(R Z7729 u64 64),(R Z377 u40 40)⟩,⟨Z1330,(R (R Z5093 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6727,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z571,(R Z4490 u91 91),Z571,Z571⟩,⟨(R u93 Z1490 93),(R (R Z5196 u20 20) u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6208 u44 44),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3536,(R Z7033 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z7390,Z87⟩,⟨(R Z959 u20 20),Z4831,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1846 100),(R (R Z5404 u20 20) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,(R (R Z4123 u14 14) u78 78),Z7520,Z277⟩,⟨Z1160,Z5003,Z1160,Z1160⟩,⟨(R u109 Z2116 109),(R Z5675 u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z6592,Z2978,Z2978⟩⟩,⟨⟨Z455,(R Z4262 u20 20),(R (R Z7822 u44 44) u64 64),Z455⟩,⟨Z1358,(R (R Z5113 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u45 Z2301 45),Z6064,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,(R Z6790 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z611,Z4548,Z611,Z611⟩,⟨(R u29 Z1509 29),Z5230,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z6254,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z7080 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R Z7421 u80 80),(R u65 Z126 65)⟩,⟨Z1029,(R (R Z4904 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5449 u91 91),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2778,(R Z6476 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z315,(R (R Z4154 u14 14) u78 78),Z7630,Z315⟩,⟨(R Z1199 u88 88),Z5045,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,Z5809,Z2182,Z2182⟩,⟨(R u63 Z3018 63),Z6654,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z508 u78 78),Z4319,Z7849,(R Z508 u78 78)⟩,⟨Z1414,(R (R (R (R Z5134 u14 14) u78 78) u91 91) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z6114,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,(R Z6877 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z747,Z4738,Z747,Z747⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5280,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2526 49),(R Z6310 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,Z7165,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7275 u44 44),(R u65 Z26 65)⟩,⟨(R Z798 u14 14),(R Z4768 u20 20),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5325 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6358,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u100 Z180 100),Z4000,(R (R Z7452 u64 64) u80 80),(R u100 Z180 100)⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨(R u104 Z1953 104),Z5552,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6525,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4184 u14 14) u78 78),(R (R Z7686 u64 64) u88 88),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5077 u14 14) u20 20) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6698 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z556,(R Z4408 u120 120),Z556,Z556⟩,⟨(R u29 Z1469 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2393 45),Z6170,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3491,(R (R Z6975 u44 44) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,Z7351,(R u1 Z44 1)⟩,⟨Z922,Z4804,Z922,Z922⟩,⟨(R u100 Z1753 100),(R Z5364 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2626,(R Z6404 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4052 u14 14) u78 78),(R Z7481 u80 80),(R u65 Z239 65)⟩,⟨Z1140,Z4973,Z1140,Z1140⟩,⟨(R Z1999 u40 40),Z5620,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2934 113),Z6564,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4228,Z7761,(R u104 Z383 104)⟩,⟨Z1343,(R (R Z5097 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2272,(R Z6028 u64 64),Z2272,Z2272⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6745,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z579,(R (R Z4500 u91 91) u120 120),Z579,Z579⟩,⟨(R u93 Z1494 93),(R Z5203 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6218,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3543,(R Z7056 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R (R Z7399 u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z972,Z4854,Z972,Z972⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5422,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2734,(R Z6448 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z289,(R (R Z4130 u14 14) u78 78),Z7559,Z289⟩,⟨Z1169,(R Z5008 u120 120),Z1169,Z1169⟩,⟨Z2136,(R Z5693 u91 91),Z2136,Z2136⟩,⟨Z2990,(R Z6630 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z475,(R (R Z4268 u20 20) u91 91),(R (R Z7829 u44 44) u64 64),Z475⟩,⟨Z1370,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1370,Z1370⟩,⟨(R (R u45 Z2312 45) u61 61),Z6078,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3341,(R (R Z6822 u44 44) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z615,Z4614,Z615,Z615⟩,⟨(R u93 Z1531 93),Z5240,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R Z6268 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R Z7107 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R (R (R Z7427 u44 44) u80 80) u88 88),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),(R (R Z4908 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5483 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2782 u120 120),(R Z6484 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z321,(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7641 u88 88),Z321⟩,⟨Z1205,(R (R Z5058 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2186,(R Z5830 u103 103),Z2186,Z2186⟩,⟨(R (R Z3049 u91 91) u124 124),Z6662,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z512,Z4336,Z512,Z512⟩,⟨(R u60 Z1420 60),(R (R Z5141 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),(R Z6124 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R Z6886 u80 80),Z3395,Z3395⟩⟩,⟨⟨Z768,(R Z4743 u103 103),Z768,Z768⟩,⟨(R u93 Z1593 93),(R Z5287 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z6324 u44 44) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,Z7177,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R (R Z7195 u44 44) u80 80),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4754 u14 14) u78 78),Z776,Z776⟩,⟨(R Z1629 u64 64),(R Z5303 u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2552 113),(R Z6334 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3974,(R (R (R Z7433 u64 64) u80 80) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1041 u88 88),(R (R Z4914 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1920 u103 103),Z5501,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z6494,Z2787,Z2787⟩⟩,⟨⟨Z329,(R (R Z4166 u14 14) u78 78),(R (R Z7669 u44 44) u88 88),Z329⟩,⟨Z1216,(R (R Z5064 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2204,Z5956,Z2204,Z2204⟩,⟨(R u60 Z3061 60),Z6674,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z524,Z4350,Z524,Z524⟩,⟨(R u60 Z1432 60),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2337 45),Z6136,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3437,(R Z6932 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7300 u44 44) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4785 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5336 u20 20) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6376 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 Z185 100),Z4016,(R (R Z7468 u44 44) u80 80),(R u100 Z185 100)⟩,⟨Z1108,(R Z4941 u20 20),Z1108,Z1108⟩,⟨(R u104 Z1964 104),Z5572,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2847,(R Z6542 u44 44),Z2847,Z2847⟩⟩,⟨⟨Z358,Z4198,(R Z7714 u44 44),Z358⟩,⟨Z1316,(R (R (R Z5083 u14 14) u20 20) u78 78),Z1316,Z1316⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨Z3197,(R Z6709 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z563 u91 91),Z4444,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5179 u14 14) u78 78) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6186 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3501,(R Z6985 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R Z7377 u44 44),(R u65 Z65 65)⟩,⟨Z932,Z4815,Z932,Z932⟩,⟨(R Z1786 u36 36),(R Z5388 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2664 100),(R Z6422 u44 44),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z263,Z4070,(R (R Z7487 u64 64) u80 80),Z263⟩,⟨Z1146,(R Z4983 u103 103),Z1146,Z1146⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5643 u120 120),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u60 Z2950 60),Z6578,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4246,(R Z7780 u44 44),(R u1 Z408 1)⟩,⟨Z1350,(R (R Z5104 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2281,Z6046,Z2281,Z2281⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6772 u44 44),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z594,(R Z4523 u103 103),Z594,Z594⟩,⟨(R u93 Z1499 93),Z5213,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u104 Z2478 104),(R Z6236 u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3564,(R Z7072 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R Z7409 u80 80),(R u1 Z103 1)⟩,⟨(R Z988 u91 91),Z4874,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5437,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2750,(R Z6458 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4140 u14 14) u78 78),(R (R Z7571 u44 44) u88 88),(R Z297 u78 78)⟩,⟨Z1187,(R Z5025 u120 120),Z1187,Z1187⟩,⟨(R Z2159 u44 44),(R Z5727 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2995 u124 124),(R Z6640 u44 44),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z495,(R Z4293 u20 20),(R Z7836 u64 64),Z495⟩,⟨Z1378,(R (R Z5125 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u109 Z2318 109),Z6092,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R Z6828 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4644 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5253 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,(R Z7116 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7210,(R u65 Z19 65)⟩,⟨Z785,(R (R Z4759 u14 14) u78 78),Z785,Z785⟩,⟨Z1639,(R Z5314 u20 20),Z1639,Z1639⟩,⟨(R u113 Z2556 113),(R Z6341 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z173,Z3984,(R Z7439 u80 80),Z173⟩,⟨(R u29 Z1056 29),(R (R Z4919 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,(R Z5526 u91 91),Z1943,Z1943⟩,⟨Z2797,(R Z6508 u44 44),Z2797,Z2797⟩⟩,⟨⟨Z340,(R (R Z4171 u14 14) u78 78),(R Z7679 u88 88),Z340⟩,⟨(R Z1223 u20 20),(R (R Z5068 u14 14) u78 78),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2211 u44 44),Z5966,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6681,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z531,Z4370,Z531,Z531⟩,⟨Z1456,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1456,Z1456⟩,⟨(R u109 Z2361 109),Z6150,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3464,(R Z6941 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7320 u88 88),(R u1 Z36 1)⟩,⟨Z900,(R (R Z4791 u20 20) u103 103),Z900,Z900⟩,⟨Z1729,(R Z5347 u20 20),Z1729,Z1729⟩,⟨(R u113 Z2605 113),Z6386,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4034 u120 120),(R (R Z7472 u44 44) u80 80),(R u1 Z195 1)⟩,⟨Z1118,Z4955,Z1118,Z1118⟩,⟨Z1975,(R Z5587 u91 91),Z1975,Z1975⟩,⟨(R (R Z2865 u40 40) u64 64),Z6550,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z365,Z4210,Z7724,Z365⟩,⟨Z1327,(R (R Z5089 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨Z3209,(R Z6716 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z567,(R Z4454 u120 120),Z567,Z567⟩,⟨(R u93 Z1487 93),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6198,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3527,(R (R Z7021 u44 44) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R (R Z7382 u44 44) u64 64),(R u65 Z69 65)⟩,⟨Z953,(R Z4822 u120 120),Z953,Z953⟩,⟨(R u100 Z1800 100),(R (R Z5399 u20 20) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2705 u61 61),Z6430,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z270,Z4100,(R Z7510 u88 88),Z270⟩,⟨Z1154,(R (R Z4994 u91 91) u103 103),Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R Z5657 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),Z6586,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u20 20),(R Z7819 u44 44),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z5109 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u45 Z2297 45),(R Z6056 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,(R Z6782 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z601,(R Z4539 u120 120),Z601,Z601⟩,⟨(R u29 Z1504 29),(R Z5223 u91 91),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R Z6246 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R Z7077 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R (R Z7416 u44 44) u80 80),(R u65 Z117 65)⟩,⟨Z1023,Z4887,Z1023,Z1023⟩,⟨(R u100 Z1859 100),(R Z5443 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2769,(R Z6470 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z308,(R (R Z4146 u14 14) u78 78),Z7599,Z308⟩,⟨(R Z1196 u88 88),(R (R Z5032 u103 103) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,(R Z5743 u120 120),Z2177,Z2177⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6648 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z505,Z4314,Z7846,Z505⟩,⟨Z1384,(R (R (R Z5131 u14 14) u78 78) u91 91),Z1384,Z1384⟩,⟨(R u109 Z2322 109),Z6102,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,(R Z6867 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4733 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5264 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R Z6300 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,(R Z7154 u44 44),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7241 u44 44),(R u65 Z23 65)⟩,⟨Z795,(R (R Z4763 u14 14) u78 78),Z795,Z795⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5321 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3994,(R (R Z7443 u64 64) u80 80),(R u100 Z177 100)⟩,⟨(R u93 Z1082 93),Z4926,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),Z5536,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6518,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4176 u14 14) u78 78) u120 120),(R Z7683 u88 88),(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5074 u14 14) u20 20) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2221,(R Z5982 u88 88),Z2221,Z2221⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6693,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z545,(R Z4392 u103 103),Z545,Z545⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z5167 u14 14) u78 78) u103 103),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2384 45),Z6162,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3471,(R (R Z6945 u64 64) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7341 u88 88),(R u1 Z41 1)⟩,⟨Z908,(R Z4797 u20 20),Z908,Z908⟩,⟨(R Z1736 u36 36),(R (R Z5357 u20 20) u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2615 113),(R Z6398 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4044,(R (R Z7478 u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z1128,Z4968,Z1128,Z1128⟩,⟨Z1995,Z5603,Z1995,Z1995⟩,⟨(R u113 Z2927 113),Z6558,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4222 u103 103),Z7730,(R Z378 u40 40)⟩,⟨Z1335,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1335,Z1335⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6733 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,(R Z4492 u91 91),Z573,Z573⟩,⟨(R u93 Z1491 93),(R Z5197 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6210,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3538,(R Z7035 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7393,Z88⟩,⟨(R Z960 u20 20),Z4836,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1847 100),(R (R Z5408 u20 20) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2719 113),Z6442,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,(R (R Z4124 u14 14) u78 78),(R Z7532 u44 44),Z283⟩,⟨Z1161,(R Z5004 u103 103),Z1161,Z1161⟩,⟨(R u109 Z2121 109),(R (R Z5680 u91 91) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6594,Z2979,Z2979⟩⟩,⟨⟨Z459,(R Z4264 u20 20),(R Z7823 u44 44),Z459⟩,⟨Z1359,(R (R (R Z5115 u14 14) u78 78) u91 91),Z1359,Z1359⟩,⟨(R u45 Z2303 45),Z6066,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R Z6791 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),(R Z4592 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5231 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R (R Z7081 u64 64) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R (R Z7422 u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z1030,(R (R (R Z4905 u14 14) u20 20) u78 78),Z1030,Z1030⟩,⟨(R u100 Z1868 100),Z5459,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2779,(R Z6477 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z318,(R (R Z4155 u14 14) u78 78),(R Z7631 u64 64),Z318⟩,⟨Z1200,(R Z5047 u120 120),Z1200,Z1200⟩,⟨Z2183,(R Z5823 u103 103),Z2183,Z2183⟩,⟨(R (R Z3046 u124 124) u127 127),Z6656,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z509,(R Z4322 u91 91),(R Z7851 u64 64),Z509⟩,⟨Z1416,(R (R (R Z5136 u14 14) u78 78) u91 91),Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,Z6879,Z3382,Z3382⟩⟩,⟨⟨Z748,(R Z4739 u91 91),Z748,Z748⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5281 u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2528 49),(R Z6314 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3642,Z7168,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,Z7284,(R u65 Z27 65)⟩,⟨(R Z799 u14 14),Z4770,(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5329 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6362,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z181,(R Z4002 u91 91),(R (R Z7454 u44 44) u80 80),Z181⟩,⟨Z1096,Z4932,Z1096,Z1096⟩,⟨(R u104 Z1954 104),Z5554,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6528,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z353,(R Z4190 u20 20),(R (R Z7687 u64 64) u88 88),Z353⟩,⟨(R u93 Z1287 93),(R (R (R Z5079 u14 14) u20 20) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z5994,Z2225,Z2225⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6700 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4414,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1470 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6172,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3495,(R Z6977 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R Z7352 u64 64),(R u1 Z45 1)⟩,⟨Z923,(R Z4805 u103 103),Z923,Z923⟩,⟨(R u100 Z1754 100),(R (R Z5365 u20 20) u103 103),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2628,Z6408,Z2628,Z2628⟩⟩,⟨⟨Z244,Z4056,(R (R Z7482 u64 64) u80 80),Z244⟩,⟨(R Z1142 u88 88),(R Z4975 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2000 u40 40),(R Z5621 u120 120),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2939 113),(R Z6566 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4232,(R Z7776 u44 44),(R u104 Z386 104)⟩,⟨Z1344,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1344,Z1344⟩,⟨(R u100 Z2273 100),Z6030,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6753,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z582,(R Z4506 u91 91),Z582,Z582⟩,⟨(R u93 Z1495 93),(R (R Z5204 u20 20) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2466 104),Z6228,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3545,Z7066,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R Z7405 u80 80),(R u1 Z92 1)⟩,⟨(R Z983 u91 91),(R Z4855 u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5426,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2737,(R Z6450 u88 88),Z2737,Z2737⟩⟩,⟨⟨Z292,(R (R Z4132 u14 14) u78 78),(R Z7563 u64 64),Z292⟩,⟨Z1170,Z5010,Z1170,Z1170⟩,⟨Z2145,(R (R Z5694 u91 91) u120 120),Z2145,Z2145⟩,⟨Z2991,(R Z6632 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R Z480 u14 14),(R Z4272 u20 20),(R Z7830 u44 44),(R Z480 u14 14)⟩,⟨Z1374,(R (R Z5120 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u109 Z2313 109),Z6080,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R Z6824 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z616 u80 80),Z4616,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1533 93),Z5242,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R (R Z7111 u44 44) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3883,(R (R Z7429 u80 80) u88 88),Z139⟩,⟨(R Z1037 u88 88),(R (R (R Z4909 u14 14) u78 78) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1886 45),Z5489,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2783 u120 120),(R Z6486 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z323,(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R Z7642 u64 64) u88 88),Z323⟩,⟨Z1209,(R (R Z5059 u14 14) u78 78),Z1209,Z1209⟩,⟨Z2187,(R Z5848 u120 120),Z2187,Z2187⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6664,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z515,(R Z4338 u103 103),Z515,Z515⟩,⟨(R u60 Z1423 60),(R (R Z5142 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),Z6126,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3397,(R Z6894 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R Z771 u80 80),(R Z4747 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5288 u103 103) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2532 49),(R Z6326 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z7181 u44 44),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z7199 u80 80),(R u1 Z8 1)⟩,⟨Z782,(R (R Z4755 u14 14) u78 78),Z782,Z782⟩,⟨(R Z1630 u64 64),Z5305,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2553 113),(R Z6336 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z3977 u14 14) u78 78),(R Z7435 u80 80),(R (R Z165 u20 20) u36 36)⟩,⟨Z1042,(R (R Z4915 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨(R u63 Z2792 63),Z6496,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z331,(R (R Z4167 u14 14) u78 78),(R (R Z7670 u44 44) u88 88),Z331⟩,⟨Z1217,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1217,Z1217⟩,⟨Z2207,Z5958,Z2207,Z2207⟩,⟨(R u60 Z3067 60),Z6676,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z525,(R Z4354 u120 120),Z525,Z525⟩,⟨Z1450,(R (R Z5158 u14 14) u78 78),Z1450,Z1450⟩,⟨(R u109 Z2356 109),(R Z6142 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R (R Z6934 u80 80) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z7305 u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4786 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5340 u20 20) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4019 u103 103),(R (R Z7469 u44 44) u80 80),(R u100 Z186 100)⟩,⟨Z1111,(R (R Z4944 u20 20) u103 103),Z1111,Z1111⟩,⟨(R u104 Z1965 104),(R Z5573 u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2853,(R Z6544 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z359,Z4200,(R Z7715 u44 44),Z359⟩,⟨Z1321,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u120 120),Z1321,Z1321⟩,⟨Z2234,Z6008,Z2234,Z2234⟩,⟨Z3198,(R Z6710 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z564 u91 91),Z4446,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1484 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z6188 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,(R Z7016 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R Z7379 u44 44),(R u65 Z66 65)⟩,⟨Z933,Z4817,Z933,Z933⟩,⟨(R Z1788 u36 36),(R (R Z5392 u20 20) u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2670 100),(R Z6424 u44 44),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z266,(R Z4074 u91 91),(R (R Z7488 u64 64) u80 80),Z266⟩,⟨(R Z1147 u88 88),Z4986,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5648 u120 120),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u60 Z2958 60),Z6580,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R (R Z7781 u44 44) u64 64),(R u65 Z434 65)⟩,⟨Z1351,(R (R Z5106 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u100 Z2283 100),Z6050,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3317,Z6777,Z3317,Z3317⟩⟩,⟨⟨Z595,(R Z4524 u103 103),Z595,Z595⟩,⟨Z1500,Z5217,Z1500,Z1500⟩,⟨(R Z2484 u80 80),Z6238,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3566,(R Z7073 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R (R Z7410 u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z1017,(R Z4878 u103 103),Z1017,Z1017⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5438,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2754,(R Z6460 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4142 u14 14) u78 78) u91 91),(R Z7576 u88 88),(R Z298 u78 78)⟩,⟨Z1190,Z5027,Z1190,Z1190⟩,⟨Z2171,(R (R Z5728 u103 103) u120 120),Z2171,Z2171⟩,⟨(R Z2996 u124 124),(R Z6642 u44 44),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z499,(R (R Z4298 u20 20) u120 120),(R Z7839 u64 64),Z499⟩,⟨Z1380,(R (R (R Z5127 u14 14) u78 78) u91 91),Z1380,Z1380⟩,⟨(R u109 Z2319 109),Z6094,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3363,(R Z6832 u44 44),Z3363,Z3363⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4694 u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),Z5259,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R (R Z7117 u64 64) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7214 u64 64),(R u65 Z20 65)⟩,⟨Z786,(R (R (R Z4760 u14 14) u78 78) u103 103),Z786,Z786⟩,⟨Z1645,(R Z5316 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2557 113),(R (R Z6345 u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z174 100),(R Z3988 u20 20),(R Z7440 u80 80),(R u100 Z174 100)⟩,⟨(R u93 Z1070 93),(R Z4921 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),(R Z5527 u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2805 63),Z6510,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,(R (R Z4172 u14 14) u78 78),(R Z7680 u88 88),Z343⟩,⟨(R Z1224 u20 20),(R (R (R Z5069 u14 14) u78 78) u120 120),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5970 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6686 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z539,(R Z4374 u91 91),Z539,Z539⟩,⟨(R Z1460 u91 91),(R (R Z5163 u14 14) u78 78),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2363 109),Z6154,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3465,(R Z6942 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7330,(R u1 Z37 1)⟩,⟨Z901,(R Z4793 u20 20),Z901,Z901⟩,⟨Z1730,(R Z5350 u20 20),Z1730,Z1730⟩,⟨(R u113 Z2612 113),Z6390,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z218,(R Z4035 u120 120),(R (R (R Z7473 u44 44) u64 64) u80 80),Z218⟩,⟨Z1119,Z4957,Z1119,Z1119⟩,⟨Z1989,(R Z5593 u91 91),Z1989,Z1989⟩,⟨(R (R Z2866 u40 40) u64 64),Z6552,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z367,Z4212,Z7725,Z367⟩,⟨Z1328,(R (R (R Z5090 u14 14) u78 78) u91 91),Z1328,Z1328⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6724 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4462,Z568,Z568⟩,⟨(R u93 Z1488 93),(R Z5193 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z6200,Z2435,Z2435⟩,⟨Z3528,Z7028,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7386,(R u65 Z70 65)⟩,⟨Z954,Z4824,Z954,Z954⟩,⟨(R Z1817 u103 103),(R Z5401 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4114,(R (R Z7511 u64 64) u88 88),(R Z273 u14 14)⟩,⟨Z1155,(R Z4997 u91 91),Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R Z5658 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4258 u20 20),(R Z7820 u44 44),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z5110 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u45 Z2298 45),Z6058,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R (R Z6786 u44 44) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z605,(R Z4540 u120 120),Z605,Z605⟩,⟨(R u29 Z1505 29),(R Z5227 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R Z6248 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3578,(R Z7078 u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R Z7418 u80 80),(R u65 Z118 65)⟩,⟨Z1024,(R Z4894 u120 120),Z1024,Z1024⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5445 u91 91),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2770,(R Z6472 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z309,(R (R Z4147 u14 14) u78 78),Z7625,Z309⟩,⟨(R Z1197 u88 88),(R Z5034 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,(R (R Z5792 u103 103) u120 120),Z2178,Z2178⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6650 u44 44) u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4316,(R Z7847 u64 64),(R Z506 u78 78)⟩,⟨Z1385,(R (R (R Z5132 u14 14) u78 78) u91 91),Z1385,Z1385⟩,⟨(R u109 Z2323 109),Z6106,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R (R Z6868 u44 44) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z724,(R Z4735 u20 20),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5266,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6302 u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3637,(R Z7155 u44 44),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7243,(R u65 Z24 65)⟩,⟨Z796,(R (R (R Z4764 u14 14) u78 78) u120 120),Z796,Z796⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5322 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6354 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z178,Z3996,(R Z7449 u80 80),Z178⟩,⟨(R u93 Z1083 93),Z4928,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u40 40),Z5537,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6520,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4182 u14 14) u78 78),(R (R Z7684 u64 64) u88 88),(R Z350 u103 103)⟩,⟨(R u29 Z1266 29),(R (R (R Z5075 u14 14) u20 20) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2222,(R Z5984 u88 88),Z2222,Z2222⟩,⟨Z3158,Z6694,Z3158,Z3158⟩⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6164,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3488,(R Z6952 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R Z7342 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z920,Z4799,Z920,Z920⟩,⟨Z1737,(R (R Z5358 u20 20) u91 91),Z1737,Z1737⟩,⟨(R u113 Z2616 113),(R Z6400 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4049 u14 14) u78 78),(R Z7479 u80 80),(R u65 Z232 65)⟩,⟨Z1138,Z4970,Z1138,Z1138⟩,⟨Z1996,Z5606,Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z6560,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4223 u103 103),(R Z7732 u64 64),(R Z379 u40 40)⟩,⟨Z1337,(R (R Z5095 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2269,Z6024,Z2269,Z2269⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6741 u44 44),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z576,(R Z4494 u91 91),Z576,Z576⟩,⟨(R u93 Z1492 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6212,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3540,(R Z7036 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R Z7394 u64 64),(R u1 Z89 1)⟩,⟨Z968,(R (R Z4841 u91 91) u103 103),Z968,Z968⟩,⟨(R u100 Z1848 100),(R (R Z5413 u20 20) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2726 113),Z6444,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,(R (R (R Z4126 u14 14) u20 20) u78 78),(R Z7547 u44 44),Z285⟩,⟨Z1165,Z5006,Z1165,Z1165⟩,⟨(R u109 Z2122 109),(R (R Z5682 u91 91) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,Z6596,Z2982,Z2982⟩⟩,⟨⟨Z462,(R (R Z4265 u20 20) u91 91),(R Z7824 u44 44),Z462⟩,⟨Z1368,(R (R Z5116 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z6068,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,(R (R Z6792 u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z613 u80 80),(R Z4606 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5235 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6258,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,(R Z7095 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R (R Z7423 u80 80) u88 88),(R u65 Z128 65)⟩,⟨Z1031,(R (R Z4906 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨Z2780,(R Z6478 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z319,(R (R Z4156 u14 14) u78 78),(R (R Z7636 u44 44) u88 88),Z319⟩,⟨Z1203,(R Z5052 u120 120),Z1203,Z1203⟩,⟨Z2184,(R (R Z5824 u103 103) u120 120),Z2184,Z2184⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6658,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4326,(R Z7852 u64 64),(R Z510 u78 78)⟩,⟨(R u60 Z1417 60),(R (R Z5139 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3384,(R Z6880 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z750,Z4740,Z750,Z750⟩,⟨(R u93 Z1581 93),Z5283,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z6316 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3644,(R Z7169 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7285,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4773,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5331 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4004 u91 91),(R Z7457 u80 80),(R u100 Z182 100)⟩,⟨Z1101,(R Z4933 u120 120),Z1101,Z1101⟩,⟨Z1960,(R Z5560 u103 103),Z1960,Z1960⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6532 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z354,(R Z4192 u20 20),(R Z7698 u44 44),Z354⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R (R Z3182 u61 61) u64 64),Z6704,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z560,Z4416,Z560,Z560⟩,⟨(R u29 Z1473 29),(R (R (R Z5174 u14 14) u78 78) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R Z6174 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,(R Z6978 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R Z7361 u64 64),(R u65 Z62 65)⟩,⟨Z926,Z4808,Z926,Z926⟩,⟨Z1756,(R Z5368 u20 20),Z1756,Z1756⟩,⟨(R u60 Z2633 60),Z6410,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z247,(R Z4058 u20 20),(R Z7484 u80 80),Z247⟩,⟨(R Z1143 u88 88),(R Z4979 u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2001 u40 40),Z5623,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2942,(R Z6568 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u104 Z392 104),Z4234,(R Z7777 u44 44),(R u104 Z392 104)⟩,⟨Z1347,(R (R Z5100 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2275,Z6034,Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6757 u44 44),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4519,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1496 93),(R Z5206 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u104 Z2469 104),(R Z6230 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3546,(R Z7069 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R Z7406 u80 80),(R u1 Z100 1)⟩,⟨(R Z984 u91 91),(R Z4868 u103 103),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1852 100),(R Z5427 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2747,(R Z6452 u88 88),Z2747,Z2747⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4134 u14 14) u78 78),(R Z7565 u64 64),(R Z294 u78 78)⟩,⟨Z1172,(R Z5021 u103 103),Z1172,Z1172⟩,⟨Z2154,(R (R Z5698 u91 91) u120 120),Z2154,Z2154⟩,⟨Z2992,(R Z6634 u44 44),Z2992,Z2992⟩⟩,⟨⟨Z483,(R Z4280 u20 20),(R (R Z7831 u44 44) u64 64),Z483⟩,⟨Z1375,(R (R Z5121 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u109 Z2314 109),Z6082,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z6825 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z617 u80 80),(R Z4628 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5243 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R Z7112 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R (R Z7430 u80 80) u88 88),Z141⟩,⟨(R Z1038 u88 88),(R (R Z4910 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),Z5494,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u120 120),(R Z6488 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z324,(R (R Z4162 u14 14) u78 78),(R (R Z7653 u44 44) u88 88),Z324⟩,⟨Z1210,(R (R Z5060 u14 14) u78 78),Z1210,Z1210⟩,⟨Z2188,(R Z5853 u120 120),Z2188,Z2188⟩,⟨(R (R Z3051 u91 91) u127 127),Z6666,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z518,(R Z4340 u103 103),Z518,Z518⟩,⟨Z1425,(R (R Z5143 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u45 Z2332 45),Z6130,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,Z6897,Z3413,Z3413⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4751 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R Z5290 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z6328 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,(R Z7187 u64 64),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R Z7200 u80 80),(R u1 Z11 1)⟩,⟨Z783,(R (R (R Z4756 u14 14) u78 78) u91 91),Z783,Z783⟩,⟨(R Z1631 u64 64),(R Z5308 u120 120),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2554 113),(R Z6338 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z3978 u14 14) u78 78),(R (R Z7437 u44 44) u80 80),(R (R Z166 u20 20) u36 36)⟩,⟨(R u29 Z1044 29),(R (R Z4916 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R Z5521 u91 91),Z1931,Z1931⟩,⟨(R u63 Z2795 63),Z6498,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z332,(R (R Z4168 u14 14) u78 78),(R (R Z7671 u44 44) u88 88),Z332⟩,⟨Z1221,(R (R Z5066 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6678,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z528,(R Z4356 u120 120),Z528,Z528⟩,⟨Z1451,(R (R Z5159 u14 14) u78 78),Z1451,Z1451⟩,⟨(R u109 Z2358 109),Z6146,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3462,(R Z6935 u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7306 u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4787 u20 20) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5341 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4020 u103 103),(R (R Z7470 u44 44) u80 80),(R u100 Z187 100)⟩,⟨Z1114,(R Z4947 u20 20),Z1114,Z1114⟩,⟨(R u104 Z1966 104),(R Z5577 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6546,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z361,(R Z4206 u91 91),(R Z7716 u44 44),Z361⟩,⟨Z1322,(R (R (R Z5086 u14 14) u20 20) u78 78),Z1322,Z1322⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨Z3207,(R Z6712 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z565,Z4448,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z6194,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,(R Z7017 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R Z7380 u44 44),(R u65 Z67 65)⟩,⟨Z934,(R Z4818 u103 103),Z934,Z934⟩,⟨(R Z1789 u36 36),(R (R (R Z5393 u20 20) u103 103) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6426,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4076 u91 91),(R (R Z7505 u44 44) u88 88),(R Z268 u14 14)⟩,⟨Z1148,(R Z4991 u91 91),Z1148,Z1148⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5654 u91 91),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u60 Z2959 60),Z6582,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4248,Z7789,(R u65 Z440 65)⟩,⟨Z1353,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1353,Z1353⟩,⟨(R u100 Z2286 100),Z6052,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3318,(R Z6778 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z599,Z4534,Z599,Z599⟩,⟨(R u29 Z1501 29),(R Z5218 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6242,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3572,(R (R Z7075 u44 44) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R (R Z7411 u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z1018,(R (R Z4879 u103 103) u120 120),Z1018,Z1018⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5439 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2757,(R (R Z6466 u44 44) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4143 u14 14) u78 78) u91 91),(R (R Z7577 u64 64) u88 88),(R Z299 u78 78)⟩,⟨Z1193,(R Z5030 u103 103),Z1193,Z1193⟩,⟨Z2172,Z5738,Z2172,Z2172⟩,⟨(R Z2998 u124 124),(R Z6644 u44 44),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z500,(R (R Z4300 u20 20) u120 120),Z7844,Z500⟩,⟨Z1382,(R (R (R Z5129 u14 14) u78 78) u91 91),Z1382,Z1382⟩,⟨(R u109 Z2320 109),Z6096,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3366,Z6835,Z3366,Z3366⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4714 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5260 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),(R Z6294 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z7121 u44 44),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R (R Z7231 u44 44) u88 88),(R u65 Z21 65)⟩,⟨Z787,(R (R Z4761 u14 14) u78 78),Z787,Z787⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5318 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z175,Z3990,(R Z7441 u80 80),Z175⟩,⟨(R u93 Z1076 93),Z4922,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),(R (R Z5528 u91 91) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2807 63),Z6512,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z347,(R (R (R Z4174 u14 14) u78 78) u120 120),(R (R Z7681 u64 64) u88 88),Z347⟩,⟨(R Z1226 u20 20),(R (R Z5071 u14 14) u78 78),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2214 u44 44),Z5974,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6690,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z5165 u14 14) u78 78) u103 103),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨Z3467,(R Z6943 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7332 u88 88),(R u1 Z38 1)⟩,⟨(R Z906 u20 20),(R Z4794 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1734 u36 36),(R (R Z5352 u20 20) u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2613 113),Z6394,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4036 u120 120),(R Z7475 u80 80),(R u65 Z221 65)⟩,⟨Z1121,(R Z4958 u103 103),Z1121,Z1121⟩,⟨Z1990,Z5599,Z1990,Z1990⟩,⟨Z2893,Z6554,Z2893,Z2893⟩⟩,⟨⟨Z370,Z4219,Z7728,Z370⟩,⟨Z1329,(R (R Z5091 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6726,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z570,(R (R Z4482 u91 91) u103 103),Z570,Z570⟩,⟨(R u93 Z1489 93),(R Z5194 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6206 u44 44),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3531,Z7029,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R Z7387 u64 64),(R u65 Z71 65)⟩,⟨(R Z957 u20 20),(R Z4830 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5403 u20 20),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R (R Z4122 u14 14) u78 78),Z7517,Z276⟩,⟨Z1158,(R Z5000 u91 91),Z1158,Z1158⟩,⟨(R u109 Z2115 109),(R Z5674 u91 91),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2971,Z6590,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z452 65),(R Z4260 u20 20),(R Z7821 u44 44),(R u65 Z452 65)⟩,⟨Z1357,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1357,Z1357⟩,⟨(R u45 Z2299 45),Z6062,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R Z6789 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z607,Z4547,Z607,Z607⟩,⟨(R u29 Z1507 29),Z5228,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6252,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,(R Z7079 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R Z7419 u80 80),(R u65 Z125 65)⟩,⟨Z1025,(R Z4899 u120 120),Z1025,Z1025⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5446 u91 91) u103 103),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2777,(R Z6474 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z310,(R (R Z4148 u14 14) u78 78),(R Z7629 u64 64),Z310⟩,⟨(R Z1198 u88 88),Z5042,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,(R Z5807 u120 120),Z2180,Z2180⟩,⟨(R u60 Z3009 60),(R (R Z6652 u44 44) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4318,(R Z7848 u64 64),(R Z507 u78 78)⟩,⟨Z1413,(R (R (R Z5133 u14 14) u78 78) u91 91),Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z6110 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z6876,Z3375,Z3375⟩⟩,⟨⟨Z729,Z4736,Z729,Z729⟩,⟨(R u29 Z1567 29),Z5278,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R (R Z6304 u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,(R Z7156 u44 44),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7258 u44 44),(R u65 Z25 65)⟩,⟨Z797,(R (R Z4766 u14 14) u78 78),Z797,Z797⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5323 u20 20) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z6356 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z179,Z3998,(R Z7451 u80 80),Z179⟩,⟨(R u93 Z1088 93),(R Z4929 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1951 104),(R Z5538 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6524,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4183 u14 14) u78 78),(R Z7685 u88 88),(R Z351 u103 103)⟩,⟨(R u29 Z1267 29),(R (R (R (R Z5076 u14 14) u20 20) u78 78) u91 91),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R (R Z3179 u61 61) u64 64),Z6696,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z551,(R Z4406 u120 120),Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),(R Z6166 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3489,Z6956,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7346 u44 44),(R u1 Z43 1)⟩,⟨Z921,Z4802,Z921,Z921⟩,⟨(R u100 Z1749 100),(R (R (R Z5359 u20 20) u91 91) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2617 113),(R Z6402 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4050 u14 14) u78 78),(R Z7480 u80 80),(R u65 Z233 65)⟩,⟨Z1139,(R Z4971 u103 103),Z1139,Z1139⟩,⟨(R Z1998 u40 40),Z5619,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2933 113),Z6562,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,(R Z4224 u103 103),(R Z7734 u44 44),Z380⟩,⟨Z1342,(R (R Z5096 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u100 Z2270 100),(R Z6026 u64 64),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3306,Z6744,Z3306,Z3306⟩⟩,⟨⟨Z577,(R (R Z4498 u91 91) u120 120),Z577,Z577⟩,⟨(R u93 Z1493 93),(R Z5201 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z6214,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3542,(R Z7053 u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3831,Z7395,(R u1 Z90 1)⟩,⟨Z969,(R Z4847 u91 91),Z969,Z969⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5418,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2731,(R Z6446 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z286,(R (R (R Z4128 u14 14) u20 20) u78 78),Z7558,Z286⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨Z2133,(R (R (R Z5683 u91 91) u103 103) u120 120),Z2133,Z2133⟩,⟨Z2989,(R Z6600 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z469,(R (R Z4266 u20 20) u91 91),(R Z7825 u44 44),Z469⟩,⟨Z1369,(R (R Z5118 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u45 Z2310 45),(R Z6074 u44 44),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R Z6805 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z614 u80 80),(R Z4608 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5239 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R Z7106 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R (R Z7425 u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z1035,(R (R Z4907 u14 14) u78 78),Z1035,Z1035⟩,⟨(R u45 Z1873 45),(R Z5477 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2781 u120 120),(R Z6482 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z320,(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z7639 u88 88),Z320⟩,⟨Z1204,(R (R (R Z5057 u14 14) u20 20) u78 78),Z1204,Z1204⟩,⟨Z2185,(R (R Z5828 u103 103) u120 120),Z2185,Z2185⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6660,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),Z4334,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1419,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1419,Z1419⟩,⟨Z2329,(R Z6122 u88 88),Z2329,Z2329⟩,⟨Z3385,(R Z6883 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z767,Z4742,Z767,Z767⟩,⟨(R u93 Z1582 93),(R Z5285 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R (R Z6322 u44 44) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,(R Z7172 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R Z7291 u64 64),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5332 u20 20) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6368,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 Z183 100),Z4006,(R Z7459 u80 80),(R u100 Z183 100)⟩,⟨Z1106,(R Z4939 u20 20),Z1106,Z1106⟩,⟨(R u104 Z1962 104),(R Z5561 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2841,Z6534,Z2841,Z2841⟩⟩,⟨⟨Z355,Z4194,(R Z7712 u44 44),Z355⟩,⟨(R Z1304 u91 91),(R (R (R Z5081 u14 14) u20 20) u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2230,(R Z6002 u44 44),Z2230,Z2230⟩,⟨(R Z3183 u61 61),(R Z6706 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4422 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1475 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6178,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3498,(R Z6979 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R Z7363 u44 44),(R u65 Z63 65)⟩,⟨Z930,(R Z4809 u120 120),Z930,Z930⟩,⟨Z1763,(R (R Z5369 u20 20) u120 120),Z1763,Z1763⟩,⟨(R u60 Z2639 60),Z6414,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z251,(R Z4060 u20 20),(R (R Z7485 u64 64) u80 80),Z251⟩,⟨(R Z1144 u88 88),Z4980,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2002 u40 40),(R Z5627 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2946,(R Z6574 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4239 u120 120),(R Z7778 u44 44),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,(R (R Z5102 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u100 Z2277 100),Z6038,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6763 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4520,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1497 93),Z5208,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2472 104),(R Z6232 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3547,(R (R Z7070 u80 80) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R Z7407 u80 80),(R u1 Z101 1)⟩,⟨Z985,Z4871,Z985,Z985⟩,⟨(R u100 Z1853 100),Z5432,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2748,(R Z6454 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4136 u14 14) u78 78),(R Z7566 u64 64),(R Z295 u78 78)⟩,⟨Z1174,Z5023,Z1174,Z1174⟩,⟨Z2156,Z5719,Z2156,Z2156⟩,⟨(R Z2993 u124 124),(R Z6636 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z488,(R (R Z4284 u20 20) u103 103),(R (R Z7832 u44 44) u64 64),Z488⟩,⟨Z1376,(R (R Z5122 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u109 Z2316 109),Z6086,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R Z6826 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z618,(R (R Z4634 u103 103) u120 120),Z618,Z618⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z6274,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,(R Z7114 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,(R (R Z7431 u80 80) u88 88),(R Z162 u20 20)⟩,⟨Z1039,(R (R Z4912 u14 14) u78 78),Z1039,Z1039⟩,⟨(R u109 Z1906 109),(R Z5495 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R (R Z6490 u64 64) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z325,(R (R Z4163 u14 14) u78 78),(R (R Z7667 u44 44) u88 88),Z325⟩,⟨Z1211,(R (R (R Z5061 u14 14) u78 78) u91 91),Z1211,Z1211⟩,⟨Z2189,(R Z5864 u120 120),Z2189,Z2189⟩,⟨(R u60 Z3054 60),Z6668,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨(R u60 Z1426 60),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2334 45),Z6132,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3417,Z6930,Z3417,Z3417⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4752 u14 14) u20 20) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1623,(R Z5294 u120 120),Z1623,Z1623⟩,⟨(R u113 Z2550 113),(R Z6330 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,(R (R Z7190 u80 80) u88 88),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36873 ok36873)
